module

public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.GE

/-!
# Functorial lower truncation of filtered complexes

The universal descent map makes good lower truncation functorial.  This leaf keeps the map,
functor, projection natural transformation, and uniqueness API separate from the explicit
degreewise construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.TruncGE

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The map on good lower truncations induced by a filtered cochain map. -/
@[stacks 05S5 "functorial filtered lower truncation"]
noncomputable def map {K L : FilteredComplex A} (f : K ⟶ L) (a : ℤ) :
    truncGE K a ⟶ truncGE L a :=
  desc a (f ≫ πTruncGE L a) (isStrictlyGE L a)

/-- A component of the induced lower-truncation map is the corresponding descent component. -/
@[simp, stacks 05S5]
theorem map_f {K L : FilteredComplex A} (f : K ⟶ L) (a n : ℤ) :
    (map f a).f n =
      descComponent a (f ≫ πTruncGE L a) (isStrictlyGE L a) n := rfl

/-- The canonical lower-truncation projections are natural. -/
@[reassoc, stacks 05S5]
theorem π_naturality {K L : FilteredComplex A} (f : K ⟶ L) (a : ℤ) :
    πTruncGE K a ≫ map f a = f ≫ πTruncGE L a := by
  apply π_desc

/-- Descent through lower truncation is uniquely determined by its composite with the canonical
projection. -/
@[stacks 05S5]
theorem desc_unique {K L : FilteredComplex A} (a : ℤ) (f : K ⟶ L)
    (hL : L.underlying.IsStrictlyGE a) (g : truncGE K a ⟶ L)
    (hg : πTruncGE K a ≫ g = f) : g = desc a f hL := by
  have h := hg.trans (π_desc a f hL).symm
  apply HomologicalComplex.hom_ext
  intro n
  have hn := congrArg (fun k : K ⟶ L ↦ k.f n) h
  change πComponent K a n ≫ g.f n =
    πComponent K a n ≫ (desc a f hL).f n at hn
  rcases lt_trichotomy n a with hna | heq | han
  · have hz : Limits.IsZero (obj K a n) := by
      rw [obj_eq_zero K a n hna]
      exact Limits.isZero_zero _
    exact hz.eq_of_src _ _
  · subst n
    apply (cancel_epi (eqToHom (obj_eq_cokernel K a a rfl).symm)).1
    apply DecreasingFilteredObject.Hom.cokernel_hom_ext (K.d (a - 1) a)
    simpa only [πComponent, lt_self_iff_false, ↓reduceDIte, eqToHom_refl,
      Category.id_comp, Category.assoc] using hn
  · apply (cancel_epi (eqToHom (obj_eq_self K a n han).symm)).1
    simpa only [πComponent, dif_neg (not_lt_of_gt han), dif_neg (ne_of_gt han),
      dif_pos han] using hn

/-- Lower truncation maps preserve identities. -/
@[simp]
theorem map_id (K : FilteredComplex A) (a : ℤ) :
    map (𝟙 K) a = 𝟙 (truncGE K a) := by
  change desc a (𝟙 K ≫ πTruncGE K a) (isStrictlyGE K a) = 𝟙 _
  symm
  apply desc_unique (A := A) a (𝟙 K ≫ πTruncGE K a) (isStrictlyGE K a)
  simp

/-- Lower truncation maps preserve composition. -/
@[simp]
theorem map_comp {K L M : FilteredComplex A} (f : K ⟶ L) (g : L ⟶ M) (a : ℤ) :
    map (f ≫ g) a = map f a ≫ map g a := by
  change desc a ((f ≫ g) ≫ πTruncGE M a) (isStrictlyGE M a) = _
  symm
  apply desc_unique (A := A) a ((f ≫ g) ≫ πTruncGE M a) (isStrictlyGE M a)
  calc
    πTruncGE K a ≫ (map f a ≫ map g a) =
        (πTruncGE K a ≫ map f a) ≫ map g a := by simp [Category.assoc]
    _ = (f ≫ πTruncGE L a) ≫ map g a := by rw [π_naturality]
    _ = f ≫ (πTruncGE L a ≫ map g a) := by simp [Category.assoc]
    _ = f ≫ (g ≫ πTruncGE M a) := by rw [π_naturality]
    _ = (f ≫ g) ≫ πTruncGE M a := by simp [Category.assoc]

/-- Good lower truncation at a fixed cutoff is functorial. -/
@[stacks 05S5 "functorial filtered lower truncation"]
noncomputable def functor (a : ℤ) : FilteredComplex A ⥤ FilteredComplex A where
  obj K := truncGE K a
  map f := map f a
  map_id K := map_id K a
  map_comp f g := map_comp f g a

/-- Evaluating the lower-truncation functor gives good lower truncation. -/
@[simp, stacks 05S5]
theorem functor_obj (K : FilteredComplex A) (a : ℤ) :
    (functor (A := A) a).obj K = truncGE K a := rfl

/-- The lower-truncation functor acts on a morphism by the canonical descent map. -/
@[simp, stacks 05S5]
theorem functor_map {K L : FilteredComplex A} (f : K ⟶ L) (a : ℤ) :
    (functor (A := A) a).map f = map f a := rfl

namespace Projection

/-- Naturality of lower-truncation projections in the shape required by a natural
transformation. -/
@[stacks 05S5]
theorem naturality {K L : FilteredComplex A} (f : K ⟶ L) (a : ℤ) :
    (𝟭 (FilteredComplex A)).map f ≫ πTruncGE L a =
      πTruncGE K a ≫ (functor (A := A) a).map f := by
  simpa using (π_naturality (A := A) f a).symm

/-- The canonical projections form a natural transformation to good lower truncation. -/
@[stacks 05S5 "projection to functorial filtered lower truncation"]
noncomputable def natTrans (a : ℤ) :
    𝟭 (FilteredComplex A) ⟶ functor (A := A) a where
  app K := πTruncGE K a
  naturality := fun {K L} f ↦ naturality (A := A) (K := K) (L := L) f a

/-- A component of the projection natural transformation is the canonical truncation map. -/
@[simp, stacks 05S5]
theorem natTrans_app (K : FilteredComplex A) (a : ℤ) :
    (natTrans (A := A) a).app K = πTruncGE K a := rfl

end Projection

/-- Two maps out of a lower truncation into a lower-bounded complex agree when their composites
with the canonical projection agree. -/
@[ext, stacks 05S5]
theorem hom_ext {K L : FilteredComplex A} (a : ℤ) (hL : L.underlying.IsStrictlyGE a)
    {f g : truncGE K a ⟶ L} (h : πTruncGE K a ≫ f = πTruncGE K a ≫ g) :
    f = g := by
  calc
    f = desc a (πTruncGE K a ≫ f) hL :=
      desc_unique (A := A) a (πTruncGE K a ≫ f) hL f rfl
    _ = desc a (πTruncGE K a ≫ g) hL := by rw [h]
    _ = g := (desc_unique (A := A) a (πTruncGE K a ≫ g) hL g rfl).symm

/-- A map out of lower truncation is the canonical descent exactly when it has the prescribed
composite with the projection. -/
@[stacks 05S5]
theorem desc_eq_iff {K L : FilteredComplex A} (a : ℤ) (f : K ⟶ L)
    (hL : L.underlying.IsStrictlyGE a) (g : truncGE K a ⟶ L) :
    desc a f hL = g ↔ πTruncGE K a ≫ g = f := by
  constructor
  · intro h
    rw [← h]
    exact π_desc a f hL
  · intro h
    exact (desc_unique (A := A) a f hL g h).symm

end CategoryTheory.FilteredComplex.TruncGE
