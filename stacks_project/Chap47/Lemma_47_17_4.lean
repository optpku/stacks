module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.RingDimension
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

/- Lemma 47.17.4 (1): a Noetherian commutative ring admitting a dualizing complex is
universally catenary. -/
@[stacks 0A80] #check
  (CategoryTheory.DerivedCategory.IsDualizingComplex.universallyCatenaryRing :
    ∀ {A : Type u} [CommRing A] [IsNoetherianRing A]
      [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
      (C : CanonicalClosedPresentation (A := A))
      {ω : DerivedCategory (ModuleCat.{u} A)}, ω.IsCanonicalDualizingComplex C →
        UniversallyCatenaryRing.{u} A)

/- Lemma 47.17.4 (2): a Noetherian commutative ring admitting a dualizing complex has
finite Krull dimension. -/
@[stacks 0A80] #check
  (CategoryTheory.DerivedCategory.IsDualizingComplex.finiteRingKrullDim :
    ∀ {A : Type u} [CommRing A] [IsNoetherianRing A]
      [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
      (C : CanonicalClosedPresentation (A := A))
      {ω : DerivedCategory (ModuleCat.{u} A)}, ω.IsCanonicalDualizingComplex C →
        FiniteRingKrullDim A)

end CategoryTheory.DerivedCategory.IsDualizingComplex
