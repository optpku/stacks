module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.FiniteCoextension
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Polynomial
public import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

/-- An essentially finite type algebra over a Noetherian commutative ring with a dualizing
complex itself admits a dualizing complex.  Both closed presentations are identified with
canonical module `RHom` by a two-variable natural comparison and with the regular degree-zero
unit, so the hypothesis and conclusion use the canonical dualizing-complex property. -/
theorem exists_of_essFiniteType
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [Algebra.EssFiniteType A B]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} B))]
    (CA : CanonicalClosedPresentation (A := A))
    (CB : CanonicalClosedPresentation (A := B))
    (hA : ∃ ω : DerivedCategory (ModuleCat.{u} A), ω.IsCanonicalDualizingComplex CA) :
    -- Local instance justification (search instability): `A` is underdetermined by the target.
    letI : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing A B
    ∃ η : DerivedCategory (ModuleCat.{u} B), η.IsCanonicalDualizingComplex CB := sorry

end CategoryTheory.DerivedCategory.IsDualizingComplex
