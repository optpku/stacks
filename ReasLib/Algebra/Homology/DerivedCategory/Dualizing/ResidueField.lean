module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.FiniteCoextension
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Uniqueness
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

/-- For a canonical dualizing complex over a Noetherian commutative ring, derived coextension
to the quotient by a maximal ideal is a shift of the quotient ring in the derived
category of quotient-ring modules. The canonical closed presentation identifies the
selected internal Hom and unit with the standard module `RHom` and regular module. -/
theorem coextensionToResidueField
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (C : CanonicalClosedPresentation (A := A))
    (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsCanonicalDualizingComplex C)
    (m : Ideal A) (hm : m.IsMaximal) :
    ∃ n : ℤ, Nonempty
      ((ModuleCat.derivedCoextensionOfScalars (Ideal.Quotient.mk m)).obj ω ≅
        (shiftFunctor (DerivedCategory (ModuleCat.{u} (A ⧸ m))) n).obj
          (ModuleCat.single0 (ModuleCat.of (A ⧸ m) (A ⧸ m)))) := sorry

end CategoryTheory.DerivedCategory.IsDualizingComplex
