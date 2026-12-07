module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.Depth

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ENat

universe u

/- Lemma 47.20.1 -/
@[stacks 0AWR] #check
  (CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex.depth_eq_least_nonzero_cohomology :
    ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
      (C : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := A))
      (ω : DerivedCategory (ModuleCat.{u} A))
      (hω : ω.IsCanonicalNormalizedDualizingComplex C),
      ∃ δ : ℕ, moduleDepth A A = (δ : ℕ∞) ∧
        IsLeast
          {d : ℕ | ¬ IsZero
            ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-(d : ℤ))).obj ω)}
          δ)
