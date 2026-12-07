module

public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Filtered colimits of derived Hom-sets

@stack 0DHX

The derived-category computations used in filtered base-change arguments produce a concrete
cocone of stage Hom-sets.  This leaf uses mathlib's `Cocone` and `IsColimit` data, with a thin
fixed-apex alias for the existing comparison interface.  The factorization and equality lemmas
delegate to mathlib's `Types` colimit API.  A caller supplies the actual stage diagram, its maps
to the target Hom-set, and the `IsColimit` certificate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.DerivedCategory.FilteredColimit

variable {I : Type v} [Category.{w} I]

/-- Naturality of the explicit stage maps used by `mkCocone`. -/
@[stacks 0DHX "filtered Hom cocone naturality"]
theorem mkCocone_naturality (F : I ⥤ Type u) (T : Type u)
    (ι : ∀ i : I, F.obj i → T)
    (hι : ∀ ⦃i j : I⦄ (f : i ⟶ j) (x : F.obj i),
      ι j (F.map f x) = ι i x)
    {i j : I} (f : i ⟶ j) :
    F.map f ≫ TypeCat.ofHom (ι j) =
      TypeCat.ofHom (ι i) ≫ ((Functor.const I).obj T).map f := by
  ext x
  exact hι f x

/-- Build a `Type`-valued cocone from its stage maps and the elementwise naturality law. -/
@[stacks 0DHX "filtered Hom cocone constructor"]
def mkCocone (F : I ⥤ Type u) (T : Type u)
    (ι : ∀ i : I, F.obj i → T)
    (hι : ∀ ⦃i j : I⦄ (f : i ⟶ j) (x : F.obj i),
      ι j (F.map f x) = ι i x) : Cocone F where
  pt := T
  ι :=
    { app := fun i => TypeCat.ofHom (ι i)
      naturality := fun {_ _} f => mkCocone_naturality F T ι hι f }

/-- A colimit cocone with apex fixed to `T`, using the standard natural transformation and
`IsColimit` data.  This is a thin alias, rather than a separate comparison structure. -/
@[stacks 0DHX "filtered Hom comparison data"]
abbrev HomComparison (F : I ⥤ Type u) (T : Type u) : Type (max (u + 1) v) :=
  (η : F ⟶ (Functor.const I).obj T) ×
    IsColimit ({ pt := T, ι := η } : Cocone F)

namespace HomComparison

variable {F : I ⥤ Type u} {T : Type u}

/-- The stage maps of the fixed-apex cocone. -/
def ι (self : HomComparison F T) (i : I) : F.obj i → T := self.1.app i

/-- Naturality of the standard cocone maps, in elementwise form. -/
theorem natural (self : HomComparison F T) ⦃i j : I⦄ (f : i ⟶ j) (x : F.obj i) :
    self.ι j (F.map f x) = self.ι i x :=
  ConcreteCategory.congr_hom (self.1.naturality f) x

/-- The universal property is the supplied standard `IsColimit` data. -/
def isColimit (self : HomComparison F T) :
    IsColimit (mkCocone F T self.ι self.natural) := self.2

/-- The existing constructor interface for standard fixed-apex colimit data. -/
def mk (ι : ∀ i : I, F.obj i → T)
    (natural : ∀ ⦃i j : I⦄ (f : i ⟶ j) (x : F.obj i),
      ι j (F.map f x) = ι i x)
    (isColimit : IsColimit (mkCocone F T ι natural)) : HomComparison F T :=
  ⟨(mkCocone F T ι natural).ι, isColimit⟩

variable (h : HomComparison F T)

/-- The cocone underlying a concrete Hom comparison. -/
@[stacks 0DHX "the concrete filtered Hom cocone"]
abbrev cocone : Cocone F := mkCocone F T h.ι h.natural

section

variable [IsFilteredOrEmpty I]

/-- Every target morphism is represented at one stage. -/
@[stacks 0DHX "filtered Hom factorization"]
theorem factor (x : T) :
    ∃ (i : I) (y : F.obj i), x = h.ι i y := by
  obtain ⟨i, y, hy⟩ := Types.jointly_surjective_of_isColimit h.isColimit x
  exact ⟨i, y, hy.symm⟩

/-- Two representatives from one stage that have the same target image agree eventually. -/
@[stacks 0DHX "eventual equality of stage Hom representatives"]
theorem eventually_eq {i : I} (x y : F.obj i)
    (hx : h.ι i x = h.ι i y) :
    ∃ (j : I) (f : i ⟶ j), F.map f x = F.map f y :=
  (Types.FilteredColimit.isColimit_eq_iff' h.isColimit x y).mp hx

/-- Representatives from arbitrary stages are equal exactly when they agree at a common stage. -/
@[stacks 0DHX "filtered Hom representative equality criterion"]
theorem eq_iff {i j : I} (x : F.obj i) (y : F.obj j) :
    h.ι i x = h.ι j y ↔
      ∃ (k : I) (f : i ⟶ k) (g : j ⟶ k), F.map f x = F.map g y :=
  Types.FilteredColimit.isColimit_eq_iff F h.isColimit

end

/-- Naturality of the stage-to-target maps, exposed in elementwise form. -/
@[simp, stacks 0DHX "naturality of the concrete filtered Hom cocone"]
theorem ι_map {i j : I} (f : i ⟶ j) (x : F.obj i) :
    h.ι j (F.map f x) = h.ι i x := h.natural f x

end HomComparison

end CategoryTheory.DerivedCategory.FilteredColimit
