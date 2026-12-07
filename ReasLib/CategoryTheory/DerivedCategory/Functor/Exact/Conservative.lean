module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology

/-!
# Conservativity of exact functors on derived categories

An exact conservative functor detects isomorphisms on unbounded derived categories:
apply its natural homology comparison in each integer degree, reflect each homology
isomorphism, and use the homology detection criterion in the source derived category.
-/

@[expose] public section

open CategoryTheory Limits

universe u₁ u₂ v₁ v₂ w₁ w₂

namespace CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
variable (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Conservativity passes from an exact functor to its unbounded derived functor,
by detection on every homology object. -/
instance mapDerivedCategory_reflectsIsomorphisms [F.ReflectsIsomorphisms] :
    F.mapDerivedCategory.ReflectsIsomorphisms where
  reflects {K L} f hf := by
    letI := hf
    apply (DerivedCategory.isIso_iff A f).2
    intro n
    haveI : IsIso (F.map ((DerivedCategory.homologyFunctor A n).map f)) :=
      (NatIso.isIso_map_iff (MapDerivedCategory.homologyFunctorIso F n) f).1 (by
        change IsIso ((DerivedCategory.homologyFunctor B n).map
          (F.mapDerivedCategory.map f))
        infer_instance)
    exact isIso_of_reflects_iso _ F

end CategoryTheory.Functor
