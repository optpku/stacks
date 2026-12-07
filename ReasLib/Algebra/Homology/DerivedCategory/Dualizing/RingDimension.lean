module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.DimensionFunction
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.EssentiallyFiniteType
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.MinimalPrime
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.ResidueField
public import ReasLib.RingTheory.Catenary.Universally
public import ReasLib.RingTheory.KrullDimension.Finite
public import ReasLib.Topology.Specialization.Dimension.Catenary

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

/-- A Noetherian commutative ring admitting a canonical dualizing complex is universally catenary.

The explicit `CanonicalClosedPresentation` anchors the dualizing-complex condition to the
canonical module `RHom` and its regular degree-zero unit. -/
theorem universallyCatenaryRing
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (C : CanonicalClosedPresentation (A := A))
    {ω : DerivedCategory (ModuleCat.{u} A)}
    (hω : ω.IsCanonicalDualizingComplex C) :
    UniversallyCatenaryRing.{u} A := sorry

/-- A Noetherian commutative ring admitting a canonical dualizing complex has finite Krull dimension.

The same canonical presentation is used for the dualizing-complex witness as for
`universallyCatenaryRing`. -/
theorem finiteRingKrullDim
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (C : CanonicalClosedPresentation (A := A))
    {ω : DerivedCategory (ModuleCat.{u} A)}
    (hω : ω.IsCanonicalDualizingComplex C) :
    FiniteRingKrullDim A := sorry

end CategoryTheory.DerivedCategory.IsDualizingComplex
