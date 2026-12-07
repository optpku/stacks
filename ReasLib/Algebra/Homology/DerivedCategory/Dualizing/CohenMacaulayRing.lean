module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.CohenMacaulayRing
public import ReasLib.RingTheory.CohenMacaulay.Ring

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

/-- A finite module concentrated in degree zero that is dualizing forces its
commutative Noetherian ring to be Cohen--Macaulay. The dualizing property is
anchored to canonical module `RHom` through the explicit closed presentation. -/
theorem cohenMacaulayRingOfSingle
    (A : Type u) [CommRing A] [IsNoetherianRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (C : CanonicalClosedPresentation (A := A))
    (ω : ModuleCat.{u} A) [Module.Finite A ω]
    (hω : (ModuleCat.single0 ω).IsCanonicalDualizingComplex C) :
    CohenMacaulayRing A := sorry

end CategoryTheory.DerivedCategory.IsDualizingComplex

end
