module

public import Mathlib.RingTheory.Polynomial.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

/-- Derived scalar extension along `Polynomial.C : A →+* Polynomial A` sends a canonical dualizing
complex over a Noetherian commutative ring `A` to a canonical dualizing complex over `Polynomial A`.

The canonical closed presentations make the internal-hom used in the dualizing condition explicit;
arbitrary unrelated `MonoidalClosed` structures do not support this statement. -/
theorem polynomialExtension
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} (Polynomial A)))]
    (CA : CanonicalClosedPresentation (A := A))
    (CB : CanonicalClosedPresentation (A := Polynomial A))
    (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsCanonicalDualizingComplex CA) :
    ((ModuleCat.derivedExtensionOfScalars Polynomial.C).obj ω).IsCanonicalDualizingComplex CB := sorry

end CategoryTheory.DerivedCategory.IsDualizingComplex
