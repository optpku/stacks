module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.SmallSites
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.SiteComparison
import StacksCheckRecall

/-!
# Derived quasi-coherent site comparisons

The comparison results are provided by the mathematical owners imported above.
-/

@[expose] public section

open ComplexShape
open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/-- Derived module lower shriek from the flat-fppf site to the large fppf site. -/
abbrev derivedFlatFppfLowerShriek {S : Scheme.{u}} (X : GroupoidsOver S)
    [AlgebraicStack X]
    [(AlgebraicGeometry.AlgebraicStack.flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) : ModuleDerivedFlatFppf X ⥤ ModuleDerived X :=
  flatFppfModuleLowerShriek.derived X hL

/- Lemma 104.5.3: inverse image and lower shriek compare the large-site
parasitic derived quotients with the small-site quasi-coherent categories. -/
@[stacks 07B9]
#check (AlgebraicGeometry.AlgebraicStack.lisseEtaleInverseImageDerived_maps_qcoh :
    ∀ {S : Scheme.{u}} (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}],
    DerivedCategory.cohomologyIn (lqcohFbc X) ≤
      (DerivedCategory.cohomologyIn (SheafOfModules.isQuasicoherent (lisseEtaleStructureSheaf X))).inverseImage
        (lisseEtaleModuleInverseImage.derived X))

#check (AlgebraicGeometry.AlgebraicStack.lisseEtaleInverseImageDerived_isZero_iff_derivedParasitic :
    ∀ {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] (F : DerivedLQCohFbcEtale X),
    IsZero ((lisseEtaleModuleInverseImage.derived X).obj
        ((DerivedLQCohFbcEtale.inclusion X).obj F)) ↔
      derivedParasiticEtale X F)

#check (AlgebraicGeometry.AlgebraicStack.lisseEtaleLowerShriekDerived_maps_lqcohFbc :
    ∀ {S : Scheme.{u}} (X : GroupoidsOver S)
    [AlgebraicStack X]
    [(AlgebraicGeometry.AlgebraicStack.lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))),
    DerivedCategory.cohomologyIn (SheafOfModules.isQuasicoherent (lisseEtaleStructureSheaf X)) ≤
      (DerivedCategory.cohomologyIn (lqcohFbc X)).inverseImage
        (lisseEtaleModuleLowerShriek.derived X hL))

#check (AlgebraicGeometry.AlgebraicStack.lisseEtaleDerivedQCohInverseImage.instIsEquivalence :
    ∀ {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]
    [(AlgebraicGeometry.AlgebraicStack.lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [hL : Functor.HasLeftDerivedFunctor (lisseEtaleModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))],
    (lisseEtaleDerivedQCohInverseImage X).IsEquivalence)

#check (AlgebraicGeometry.AlgebraicStack.flatFppfInverseImageDerived_maps_qcoh :
    ∀ {S : Scheme.{u}} (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}],
    DerivedCategory.cohomologyIn (FppfModules.lqcohFbc X) ≤
      (DerivedCategory.cohomologyIn (SheafOfModules.isQuasicoherent (flatFppfStructureSheaf X))).inverseImage
        (flatFppfModuleInverseImage.derived X))

#check (AlgebraicGeometry.AlgebraicStack.flatFppfInverseImageDerived_isZero_iff_derivedParasitic :
    ∀ {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] (F : DerivedLQCohFbc X),
    IsZero ((flatFppfModuleInverseImage.derived X).obj
        ((DerivedLQCohFbc.inclusion X).obj F)) ↔
      derivedParasitic X F)

#check (AlgebraicGeometry.AlgebraicStack.flatFppfLowerShriekDerived_maps_lqcohFbc :
    ∀ {S : Scheme.{u}} (X : GroupoidsOver S)
    [AlgebraicStack X]
    [(AlgebraicGeometry.AlgebraicStack.flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))),
    DerivedCategory.cohomologyIn (SheafOfModules.isQuasicoherent (flatFppfStructureSheaf X)) ≤
      (DerivedCategory.cohomologyIn (FppfModules.lqcohFbc X)).inverseImage
        (flatFppfModuleLowerShriek.derived X hL))

#check (AlgebraicGeometry.AlgebraicStack.flatFppfDerivedQCohInverseImage.instIsEquivalence :
    ∀ {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]
    [(AlgebraicGeometry.AlgebraicStack.flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))],
    (flatFppfDerivedQCohInverseImage X).IsEquivalence)

variable {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

#check (CategoryTheory.ObjectProperty.VerdierQuotient.Exact.factor.fac
    (derivedParasiticEtale X) (lisseEtaleInverseImageDerivedLQCohFbc X)
    (lisseEtaleInverseImageDerivedLQCohFbc_inverts X) :
    (derivedParasiticEtale X).trW.Q ⋙ lisseEtaleDerivedQCohEtaleInverseImage X =
      lisseEtaleInverseImageDerivedLQCohFbc X)

#check (CategoryTheory.ObjectProperty.VerdierQuotient.Exact.factor.fac
    (derivedParasitic X) (flatFppfInverseImageDerivedLQCohFbc X)
    (flatFppfInverseImageDerivedLQCohFbc_inverts X) :
    (derivedParasitic X).trW.Q ⋙ flatFppfDerivedQCohInverseImage X =
      flatFppfInverseImageDerivedLQCohFbc X)

end AlgebraicGeometry.AlgebraicStack
