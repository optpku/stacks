module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.CohenMacaulayRing
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

/- Lemma 47.20.2 - the normalized dualizing-complex Cohen--Macaulay equivalence. -/
@[stacks 0AWS] #check (CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex.cohenMacaulay_tfae :
    ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
      (C : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := A))
      (ω : DerivedCategory (ModuleCat.{u} A))
      (hω : ω.IsCanonicalNormalizedDualizingComplex C),
      let d := ((ringKrullDim A).unbotD 0).toNat
      List.TFAE
        [ Module.CohenMacaulay A A
        , ∃ i : ℤ, DerivedCategory.concentrated (ModuleCat.{u} A) i ω
        , Nonempty
            (ω ≅ ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
              (dualizingModule C ω hω))⟦(d : ℤ)⟧)
        ])

/- The maximal Cohen--Macaulay consequence for the promoted dualizing module. -/
#check
  (CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex.dualizingModuleMaximalCohenMacaulay :
    ∀ {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
      (C : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := A))
      (ω : DerivedCategory (ModuleCat.{u} A))
      (hω : ω.IsCanonicalNormalizedDualizingComplex C)
      [Module.CohenMacaulay A A],
      Module.MaximalCohenMacaulay A (dualizingModule C ω hω))

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

end
