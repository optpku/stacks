module

public import ReasLib.RingTheory.FormalFiber.PRing
public import ReasLib.RingTheory.Gorenstein.Ring
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.FiniteCoextension
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.FlatExtension

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

/-- A dualizing complex over a Noetherian local commutative ring forces all formal fibers of
the ring to be Gorenstein. The closed presentation identifies the unit with `A[0]` and the
internal Hom with canonical module `RHom`. -/
theorem formalFibersGorenstein
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (C : CanonicalClosedPresentation (A := A))
    (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsCanonicalDualizingComplex C) :
    FieldAlgebraProperty.HoldsOnFormalFibers
      (fun _ R ↦ IsGorensteinRing R) A := sorry

end CategoryTheory.DerivedCategory.IsDualizingComplex
