module

public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.Intrinsic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension
public import ReasLib.Algebra.Homology.DerivedCategory.Linear
public import ReasLib.RingTheory.Ideal.Principal
public import ReasLib.RingTheory.LocalRing.Quotient

@[expose] public section

open CategoryTheory
open CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

/-- For a regular element in the maximal ideal of a Noetherian local ring, derived
coextension to the principal quotient is normalized dualizing and forms the
distinguished triangle determined by the quotient counit and multiplication.
Normalization uses canonical derived coextension to the residue field, independently
of any selected monoidal or closed presentation (Stacks, Tag `0A7T`). -/
theorem regularQuotientTriangle
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (f : IsLocalRing.maximalIdeal A) (hf : IsRegular (f : A))
    (ωA : DerivedCategory (ModuleCat.{u} A))
    (hωA : ωA.IsNormalizedDualizing) :
    let q := Ideal.Quotient.mk (principalIdeal (f : A))
    let ωB := (ModuleCat.derivedCoextensionOfScalars q).obj ωA
    ∃ δ : ωA ⟶ ((ModuleCat.derivedRestrictionOfScalars q).obj ωB)⟦(1 : ℤ)⟧,
      ωB.IsNormalizedDualizing ∧
        Triangle.mk ((ModuleCat.derivedRestrictionCoextensionAdjunction q).counit.app ωA)
          ((f : A) • 𝟙 ωA) δ ∈ distTriang (DerivedCategory (ModuleCat.{u} A)) := sorry

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex
