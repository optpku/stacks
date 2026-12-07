module

public import Mathlib.AlgebraicGeometry.Morphisms.Constructors
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Constructions

/-!
# Submersive morphisms of schemes

This module defines submersive scheme morphisms through quotient maps on
underlying topological spaces. The universal condition is expressed through
`MorphismProperty.universally`, together with its composition and base-change
operations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The scheme-morphism property of being a quotient map on underlying topological spaces. -/
abbrev submersiveProperty : MorphismProperty Scheme.{u} :=
  topologically @Topology.IsQuotientMap

/-- Submersive morphisms are closed under composition. -/
instance submersiveProperty_isStableUnderComposition :
    submersiveProperty.IsStableUnderComposition := sorry

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A scheme morphism is submersive when its map of underlying topological spaces is a
quotient map. -/
class Submersive (f : X ⟶ Y) : Prop where
  isQuotientMap : submersiveProperty f

/-- Unfold submersiveness as the quotient-map condition on underlying topological spaces. -/
theorem submersive_iff_base_isQuotientMap :
    Submersive f ↔ Topology.IsQuotientMap f :=
  ⟨fun h => h.isQuotientMap, fun h => ⟨h⟩⟩

attribute [simp] submersive_iff_base_isQuotientMap

/-- A submersive scheme morphism is a quotient map on its underlying topological spaces. -/
theorem Scheme.Hom.isQuotientMap (f : X ⟶ Y) [Submersive f] :
    Topology.IsQuotientMap f := Submersive.isQuotientMap

/-- A scheme morphism is universally submersive when every base change is submersive. -/
class UniversallySubmersive (f : X ⟶ Y) : Prop where
  universally : submersiveProperty.universally f

/-- Unfold universal submersiveness as the universal quotient-map condition on pullbacks. -/
theorem universallySubmersive_iff_universally :
    UniversallySubmersive f ↔ submersiveProperty.universally f := sorry

attribute [simp] universallySubmersive_iff_universally

/-- A universally submersive morphism is submersive. -/
theorem UniversallySubmersive.submersive (hf : UniversallySubmersive f) :
    Submersive f := sorry

/-- Typeclass form of the fact that universally submersive morphisms are submersive. -/
instance instSubmersiveOfUniversallySubmersive [UniversallySubmersive f] :
    Submersive f := sorry

/-- A universally submersive morphism is a quotient map on its underlying topological spaces. -/
theorem UniversallySubmersive.isQuotientMap (hf : UniversallySubmersive f) :
    Topology.IsQuotientMap f := sorry

/-- Every base change of a universally submersive morphism is universally submersive. -/
@[stacks 0CES]
theorem UniversallySubmersive.pullback_snd
    {T : Scheme.{u}} (hf : UniversallySubmersive f) (g : T ⟶ Y) :
    UniversallySubmersive (pullback.snd f g) := sorry

/-- Typeclass form of stability of universal submersiveness under arbitrary base change. -/
instance universallySubmersive_pullback_snd
    {T : Scheme.{u}} (f : X ⟶ Y) (g : T ⟶ Y) [UniversallySubmersive f] :
    UniversallySubmersive (pullback.snd f g) := sorry

end

/-- Universally submersive scheme morphisms are closed under composition. -/
instance universallySubmersive_isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition @UniversallySubmersive := sorry

/-- Universally submersive scheme morphisms are stable under arbitrary base change. -/
instance universallySubmersive_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange @UniversallySubmersive := sorry

section

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The composite of submersive scheme morphisms is submersive. -/
@[stacks 0CET]
theorem submersive_comp (hf : Submersive f) (hg : Submersive g) :
    Submersive (f ≫ g) := sorry

/-- The composite of universally submersive scheme morphisms is universally submersive. -/
@[stacks 0CET]
theorem universallySubmersive_comp
    (hf : UniversallySubmersive f) (hg : UniversallySubmersive g) :
    UniversallySubmersive (f ≫ g) := sorry

/-- Typeclass form of composition stability for submersive morphisms. -/
instance instSubmersiveComp [Submersive f] [Submersive g] :
    Submersive (f ≫ g) := sorry

/-- Typeclass form of composition stability for universally submersive morphisms. -/
instance instUniversallySubmersiveComp [UniversallySubmersive f] [UniversallySubmersive g] :
    UniversallySubmersive (f ≫ g) := sorry

end

namespace Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Submersiveness is preserved on restriction to a base open. -/
instance submersive_morphismRestrict [Submersive f] (V : Y.Opens) :
    Submersive (f ∣_ V) := by
  rw [submersive_iff_base_isQuotientMap]
  rw [morphismRestrict_base]
  exact f.isQuotientMap.restrictPreimage_isOpen V.isOpen

/-- A subset is fibre-saturated if it contains every fibre which it meets. -/
def IsFiberSaturated (W : Set X) : Prop :=
  ∀ ⦃x x' : X⦄, f x = f x' → x ∈ W → x' ∈ W

/-- Saturation is exactly the condition needed to recover a subset from its image. -/
theorem preimage_image_of_isFiberSaturated {W : Set X} (hW : f.IsFiberSaturated W) :
    f ⁻¹' (f '' W) = W := by
  ext x
  constructor
  · rintro ⟨x', hx', heq⟩
    exact hW heq hx'
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Inverse images are fibre-saturated. -/
theorem isFiberSaturated_preimage (V : Set Y) : f.IsFiberSaturated (f ⁻¹' V) := by
  intro x x' h hx
  change f x' ∈ V
  rwa [← h]

/-- Intersections of saturated subsets are saturated. -/
theorem isFiberSaturated_inter {W V : Set X}
    (hW : f.IsFiberSaturated W) (hV : f.IsFiberSaturated V) :
    f.IsFiberSaturated (W ∩ V) := by
  intro x x' h hx
  exact ⟨hW h hx.1, hV h hx.2⟩

/-- The descended open is the actual set-theoretic image, with openness supplied by
the quotient topology. No choice of an open or of inverse images of points is involved. -/
def descentOpen [Submersive f] (W : X.Opens) (hW : f.IsFiberSaturated W) : Y.Opens :=
  ⟨f '' (W : Set X), f.isQuotientMap.isCoinducing.isOpen_preimage.mp (by
    rw [f.preimage_image_of_isFiberSaturated hW]
    exact W.isOpen)⟩

/-- Membership in the descended open is membership in the image of the original open. -/
theorem mem_descentOpen [Submersive f] (W : X.Opens) (hW : f.IsFiberSaturated W)
    (y : Y) : y ∈ f.descentOpen W hW ↔ ∃ x ∈ W, f x = y := Iff.rfl

/-- Pulling back the descended open recovers the saturated open. -/
@[simp]
theorem preimage_descentOpen [Submersive f] (W : X.Opens) (hW : f.IsFiberSaturated W) :
    f ⁻¹ᵁ f.descentOpen W hW = W := by
  apply TopologicalSpace.Opens.ext
  exact f.preimage_image_of_isFiberSaturated hW

/-- Surjectivity makes an open with a prescribed inverse image unique. -/
theorem descentOpen_unique [Submersive f] (W : X.Opens) (hW : f.IsFiberSaturated W)
    (V : Y.Opens) (hV : f ⁻¹ᵁ V = W) : V = f.descentOpen W hW := by
  apply TopologicalSpace.Opens.ext
  apply Set.preimage_injective.mpr f.isQuotientMap.surjective
  change (↑(f ⁻¹ᵁ V) : Set X) = ↑(f ⁻¹ᵁ f.descentOpen W hW)
  rw [hV, f.preimage_descentOpen W hW]

/-- A submersive morphism descends exactly the fibre-saturated opens. -/
theorem existsUnique_open_of_isFiberSaturated [Submersive f] (W : X.Opens)
    (hW : f.IsFiberSaturated W) : ∃! V : Y.Opens, f ⁻¹ᵁ V = W := by
  exact ⟨f.descentOpen W hW, f.preimage_descentOpen W hW,
    fun V hV => f.descentOpen_unique W hW V hV⟩

/-- Saturation pulls back along any commutative square; cartesianness is unnecessary. -/
theorem isFiberSaturated_preimage_of_commSq {X' Y' : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (sq : CommSq g' f' f g)
    {W : Set X} (hW : f.IsFiberSaturated W) : f'.IsFiberSaturated (g' ⁻¹' W) := by
  intro x x' h hx
  apply hW (x := g' x) (x' := g' x') _ hx
  have hw (z : X') : f (g' z) = g (f' z) :=
    congrArg (fun k : X' ⟶ Y => k z) sq.w
  rw [hw x, hw x', h]

/-- Descent commutes with pullback whenever the new vertical morphism is submersive.
In particular this applies to arbitrary base changes of a universally submersive map. -/
theorem descentOpen_preimage_of_commSq [Submersive f] {X' Y' : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (sq : CommSq g' f' f g)
    [Submersive f'] (W : X.Opens) (hW : f.IsFiberSaturated W) :
    f'.descentOpen (g' ⁻¹ᵁ W) (f.isFiberSaturated_preimage_of_commSq g' f' g sq hW) =
      g ⁻¹ᵁ f.descentOpen W hW := by
  symm
  apply f'.descentOpen_unique
  rw [← Scheme.Hom.comp_preimage, ← sq.w, Scheme.Hom.comp_preimage,
    f.preimage_descentOpen W hW]

/-- Restricting over a base open corresponds to intersecting the descended open. -/
theorem descentOpen_inf_preimage [Submersive f] (W : X.Opens)
    (hW : f.IsFiberSaturated W) (V : Y.Opens) :
    f.descentOpen (W ⊓ f ⁻¹ᵁ V)
        (f.isFiberSaturated_inter hW (f.isFiberSaturated_preimage V)) =
      f.descentOpen W hW ⊓ V := by
  symm
  apply f.descentOpen_unique
  rw [Scheme.Hom.preimage_inf, f.preimage_descentOpen W hW]

end Scheme.Hom

end AlgebraicGeometry
