module

public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler

/-!
# Tail Invariance of the Mittag-Leffler Condition

The Mittag-Leffler condition on a sequential inverse system is invariant under deleting any
finite initial segment when commutative squares induce maps on images, in particular in an
abelian category. Preservation by a tail only requires images.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory.SequentialInverseSystem

variable {A : Type u} [Category.{v} A] [HasImages A]

namespace IsMittagLeffler

set_option backward.isDefEq.respectTransparency false in
/-- A tail of a Mittag-Leffler sequential inverse system is Mittag-Leffler. -/
theorem shift {F : SequentialInverseSystem A}
    (hF : F.IsMittagLeffler) (n : ℕ) :
    (F.shift n).IsMittagLeffler := by
  intro i
  obtain ⟨c, hic, hc⟩ := hF (n + i)
  refine ⟨c, by omega, ?_⟩
  intro k hck
  simpa only [shift_transitionMap] using
    (hc (show c ≤ n + k by omega)).trans (hc (show c ≤ n + c by omega)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Image maps allow the image of a composite to be computed from the image of its first map. -/
private theorem imageSubobject_postcomp [HasImageMaps A] {X Y Z : A}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    imageSubobject (f ≫ g) = imageSubobject ((imageSubobject f).arrow ≫ g) := by
  apply le_antisymm
  · simpa only [← Category.assoc, imageSubobject_arrow_comp] using
      imageSubobject_comp_le (factorThruImageSubobject f) ((imageSubobject f).arrow ≫ g)
  · exact imageSubobject_le _
      (imageSubobjectMap (Arrow.homMk (𝟙 _) g (by simp) :
        Arrow.mk f ⟶ Arrow.mk (f ≫ g))) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Deleting a finite initial segment preserves and reflects the Mittag-Leffler condition
when image maps exist. This applies, in particular, to abelian categories. -/
theorem shift_iff [HasImageMaps A] (F : SequentialInverseSystem A) (n : ℕ) :
    F.IsMittagLeffler ↔ (F.shift n).IsMittagLeffler := by
  refine ⟨fun hF ↦ hF.shift n, ?_⟩
  intro hF i
  obtain ⟨c, hic, hc⟩ := hF i
  refine ⟨n + c, by omega, ?_⟩
  intro k hck
  have hn : n ≤ k := by omega
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
  have heq : imageSubobject (F.transitionMap (show n + i ≤ n + l by omega)) =
      imageSubobject (F.transitionMap (Nat.add_le_add_left hic n)) := by
    exact hc (k := l) (by omega)
  have hpost :
      imageSubobject (F.transitionMap (show n + i ≤ n + l by omega) ≫
        F.transitionMap (show i ≤ n + i by omega)) =
      imageSubobject (F.transitionMap (Nat.add_le_add_left hic n) ≫
        F.transitionMap (show i ≤ n + i by omega)) := by
    rw [imageSubobject_postcomp (F.transitionMap (show n + i ≤ n + l by omega)),
      imageSubobject_postcomp (F.transitionMap (Nat.add_le_add_left hic n)), heq]
  simpa only [transitionMap, ← F.map_comp, ← op_comp, homOfLE_comp] using hpost

end IsMittagLeffler

end CategoryTheory.SequentialInverseSystem
