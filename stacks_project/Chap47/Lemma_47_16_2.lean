module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.FiniteLocal
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

/- Lemma 47.16.2: derived coextension `RHom_A(B, ω)` along a surjective homomorphism
of Noetherian local commutative rings sends a normalized dualizing complex over `A` to one over
`B`. -/
@[stacks 0A7N]
#check
  (CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex.coextensionOfSurjective :
    ∀ {A B : Type u} [CommRing A] [CommRing B]
      [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
      [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
      [MonoidalCategory (DerivedCategory (ModuleCat.{u} B))]
      (f : A →+* B) (hf : Function.Surjective f)
      (CA : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := A))
      (CB : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := B))
      (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsCanonicalNormalizedDualizingComplex CA),
      ((ModuleCat.derivedCoextensionOfScalars f).obj ω).IsCanonicalNormalizedDualizingComplex CB)

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex
