module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.DualizingModule

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

/- The dualizing module datum is provided by the normalized dualizing-complex library owner. -/
#check (CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex.dualizingModule :
  ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (C : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := A))
    (ω : DerivedCategory (ModuleCat.{u} A))
    (hω : ω.IsCanonicalNormalizedDualizingComplex C), ModuleCat.{u} A)

/- The dimension-specialized computation for the dualizing module is provided by the
normalized dualizing-complex library owner. -/
#check (CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex.dualizingModule_eq_of_krullDim :
  ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (C : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := A))
    (ω : DerivedCategory (ModuleCat.{u} A))
    (hω : ω.IsCanonicalNormalizedDualizingComplex C)
    (d : ℕ) (hd : ringKrullDim A = d),
    dualizingModule C ω hω =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-(d : ℤ))).obj ω)

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

end
