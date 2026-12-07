module

public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.LE

/-!
# Functorial upper truncation of filtered complexes

The universal lift makes good upper truncation functorial.  This leaf owns the map, functor,
inclusion natural transformation, and uniqueness API independently of the degreewise construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.TruncLE

variable {A : Type u} [Category.{v} A] [Abelian A]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Maps into upper truncation are determined by their composites with its inclusion. -/
private theorem inclusion_cancel {L K : FilteredComplex A} (b : ℤ)
    {f g : L ⟶ truncLE K b}
    (h : f ≫ ιTruncLE K b = g ≫ ιTruncLE K b) : f = g := by
  apply HomologicalComplex.hom_ext
  intro n
  have hn := congrArg (fun φ => φ.f n) h
  change f.f n ≫ ιComponent K b n = g.f n ≫ ιComponent K b n at hn
  by_cases hnb : n < b
  · simp only [ιComponent, dif_pos hnb] at hn
    exact (cancel_mono _).1 hn
  · by_cases hnb' : n = b
    · subst n
      simp only [ιComponent, lt_self_iff_false, ↓reduceDIte, eqToHom_refl,
        Category.comp_id] at hn
      apply (cancel_mono (eqToHom (obj_eq_kernel K b b rfl))).1
      apply DecreasingFilteredObject.Hom.kernel_hom_ext (K.d b (b + 1))
      simpa only [Category.assoc] using hn
    · have hz : Limits.IsZero ((truncLE K b).X n) := by
        change Limits.IsZero (obj K b n)
        rw [obj_eq_zero K b n (by omega)]
        exact Limits.isZero_zero _
      exact hz.eq_of_tgt _ _

/-- The map on good upper truncations induced by a filtered cochain map. -/
@[stacks 05S5 "functorial filtered upper truncation"]
noncomputable def map {K L : FilteredComplex A} (f : K ⟶ L) (b : ℤ) :
    truncLE K b ⟶ truncLE L b :=
  lift b (ιTruncLE K b ≫ f) (isStrictlyLE K b)

/-- A component of the induced upper-truncation map is the corresponding lift component. -/
@[simp, stacks 05S5]
theorem map_f {K L : FilteredComplex A} (f : K ⟶ L) (b n : ℤ) :
    (map f b).f n =
      liftComponent b (ιTruncLE K b ≫ f) (isStrictlyLE K b) n := rfl

/-- The canonical upper-truncation inclusions are natural. -/
@[reassoc, stacks 05S5]
theorem ι_naturality {K L : FilteredComplex A} (f : K ⟶ L) (b : ℤ) :
    map f b ≫ ιTruncLE L b = ιTruncLE K b ≫ f := by
  exact lift_ι b (ιTruncLE K b ≫ f) (isStrictlyLE K b)

/-- Upper truncation maps preserve identities. -/
@[simp]
theorem map_id (K : FilteredComplex A) (b : ℤ) :
    map (𝟙 K) b = 𝟙 (truncLE K b) := by
  apply inclusion_cancel b
  rw [ι_naturality, Category.comp_id, Category.id_comp]

/-- Upper truncation maps preserve composition. -/
@[simp]
theorem map_comp {K L M : FilteredComplex A} (f : K ⟶ L) (g : L ⟶ M) (b : ℤ) :
    map (f ≫ g) b = map f b ≫ map g b := by
  apply inclusion_cancel b
  rw [ι_naturality, Category.assoc, ι_naturality, ι_naturality_assoc]

/-- Good upper truncation at a fixed cutoff is functorial. -/
@[stacks 05S5 "functorial filtered upper truncation"]
noncomputable def functor (b : ℤ) : FilteredComplex A ⥤ FilteredComplex A where
  obj K := truncLE K b
  map f := map f b
  map_id K := map_id K b
  map_comp f g := map_comp f g b

/-- Evaluating the upper-truncation functor gives good upper truncation. -/
@[simp, stacks 05S5]
theorem functor_obj (K : FilteredComplex A) (b : ℤ) :
    (functor (A := A) b).obj K = truncLE K b := rfl

/-- The upper-truncation functor acts on a morphism by the canonical lift. -/
@[simp, stacks 05S5]
theorem functor_map {K L : FilteredComplex A} (f : K ⟶ L) (b : ℤ) :
    (functor (A := A) b).map f = map f b := rfl

namespace Inclusion

/-- Naturality of upper-truncation inclusions in the shape required by a natural
transformation. -/
@[stacks 05S5]
theorem naturality {K L : FilteredComplex A} (f : K ⟶ L) (b : ℤ) :
    (functor (A := A) b).map f ≫ ιTruncLE L b =
      ιTruncLE K b ≫ (𝟭 (FilteredComplex A)).map f := by
  exact ι_naturality f b

/-- The canonical inclusions form a natural transformation from good upper truncation. -/
@[stacks 05S5 "inclusion from functorial filtered upper truncation"]
noncomputable def natTrans (b : ℤ) :
    functor (A := A) b ⟶ 𝟭 (FilteredComplex A) where
  app K := ιTruncLE K b
  naturality := fun {K L} f ↦ naturality (A := A) (K := K) (L := L) f b

/-- A component of the inclusion natural transformation is the canonical truncation map. -/
@[simp, stacks 05S5]
theorem natTrans_app (K : FilteredComplex A) (b : ℤ) :
    (natTrans (A := A) b).app K = ιTruncLE K b := rfl

end Inclusion

/-- A lift through upper truncation is uniquely determined by its composite with the canonical
inclusion. -/
@[stacks 05S5]
theorem lift_unique {L K : FilteredComplex A} (b : ℤ) (f : L ⟶ K)
    (hL : L.underlying.IsStrictlyLE b) (g : L ⟶ truncLE K b)
    (hg : g ≫ ιTruncLE K b = f) : g = lift b f hL := by
  apply inclusion_cancel b
  rw [hg, lift_ι]

/-- Two maps from an upper-bounded complex into an upper truncation agree when their composites
with the canonical inclusion agree. -/
@[ext, stacks 05S5]
theorem hom_ext {L K : FilteredComplex A} (b : ℤ) (hL : L.underlying.IsStrictlyLE b)
    {f g : L ⟶ truncLE K b} (h : f ≫ ιTruncLE K b = g ≫ ιTruncLE K b) :
    f = g := by
  exact inclusion_cancel b h

/-- A map into upper truncation is the canonical lift exactly when it has the prescribed
composite with the inclusion. -/
@[stacks 05S5]
theorem lift_eq_iff {L K : FilteredComplex A} (b : ℤ) (f : L ⟶ K)
    (hL : L.underlying.IsStrictlyLE b) (g : L ⟶ truncLE K b) :
    lift b f hL = g ↔ g ≫ ιTruncLE K b = f := by
  constructor
  · intro h
    rw [← h, lift_ι]
  · intro h
    exact (lift_unique b f hL g h).symm

end CategoryTheory.FilteredComplex.TruncLE
