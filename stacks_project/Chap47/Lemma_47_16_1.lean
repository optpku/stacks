module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.FiniteLocal
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

/- Lemma 47.16.1: derived coextension along a finite local homomorphism of Noetherian local
commutative rings sends a normalized dualizing complex to a normalized dualizing complex. -/
@[stacks 0AX1] #check
  (CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex.coextensionOfFiniteLocal :
    ∀ {A B : Type u} [CommRing A] [CommRing B]
      [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
      [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
      [MonoidalCategory (DerivedCategory (ModuleCat.{u} B))]
      (f : A →+* B) [IsLocalHom f] (hfinite : f.Finite)
      (CA : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := A))
      (CB : CategoryTheory.DerivedCategory.CanonicalClosedPresentation (A := B))
      (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsCanonicalNormalizedDualizingComplex CA),
      ((ModuleCat.derivedCoextensionOfScalars f).obj ω).IsCanonicalNormalizedDualizingComplex CB)

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex
