module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Adjunction.Additive
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.ModuleAbelian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.ModuleLowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent

/-!
# Derived module lower shriek on algebraic-stack sites

The lisse-étale and flat-fppf inclusions induce total left-derived lower-shriek
functors, with degree-zero inputs and integer-degree cohomology objects.

The modules here have coefficient universe `u`, whereas the underlying sites
have object universe `u + 1`. The generic ringed-site derived lower-shriek
construction uses section-universe bounds on the site categories; it therefore
does not directly specialize to this smaller-coefficient convention. These
functors use the standard derived categories of the smaller module categories
and the total left-derived construction on their homotopy categories.
At this section universe, the small-site abelian structures require the explicit
sheafification and locally bijective hypotheses below.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.GroupoidsOver CategoryTheory
open ComplexShape RingedSite.Cocontinuous

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

/-- The standard derived-category structure on lisse-étale `𝒪`-modules. -/
instance lisseEtaleModules_hasDerivedCategory (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    HasDerivedCategory (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) :=
  HasDerivedCategory.standard (SheafOfModules.{u} (lisseEtaleStructureSheaf X))

/-- The standard derived-category structure on flat-fppf `𝒪`-modules. -/
instance flatFppfModules_hasDerivedCategory (X : GroupoidsOver S)
    [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    HasDerivedCategory (SheafOfModules.{u} (flatFppfStructureSheaf X)) :=
  HasDerivedCategory.standard (SheafOfModules.{u} (flatFppfStructureSheaf X))

/-- Lisse-étale module lower shriek is additive. -/
instance lisseEtaleModuleLowerShriek.instAdditive (X : GroupoidsOver S)
    [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint] :
    (lisseEtaleModuleLowerShriek X).Additive :=
  letI := h
  (lisseEtaleModuleLowerShriek.adjunction X).left_adjoint_additive

/-- Flat-fppf module lower shriek is additive. -/
instance flatFppfModuleLowerShriek.instAdditive (X : GroupoidsOver S)
    [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint] :
    (flatFppfModuleLowerShriek X).Additive :=
  letI := h
  (flatFppfModuleLowerShriek.adjunction X).left_adjoint_additive

namespace lisseEtaleModuleLowerShriek

/-- Homotopy-to-derived presentation of lisse-étale module lower shriek. -/
abbrev toDerived (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint] :
    HomotopyCategory (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ) ⥤
      ModuleDerivedEtale X :=
  letI := h
  (lisseEtaleModuleLowerShriek X).mapHomotopyCategory (up ℤ) ⋙
    DerivedCategory.Qh

/-- The homotopy-to-derived lisse-étale module lower shriek has a total left
derived functor. -/
theorem toDerived.hasLeftDerived (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    Functor.HasLeftDerivedFunctor (toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ)) :=
  by
    letI := h
    exact sorry

/-- Derived module lower shriek from the lisse-étale site to
`D(X_étale, 𝒪_X)`. -/
abbrev derived (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))) :
    DerivedCategory (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) ⥤
      ModuleDerivedEtale X :=
  letI := h
  letI := hL
  Functor.totalLeftDerived (toDerived X) DerivedCategory.Qh
    (HomotopyCategory.quasiIso
      (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ))

/-- `Lg_!` of a lisse-étale module, viewed as an object of `D(X_étale, 𝒪_X)`. -/
abbrev singleDerived (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ)))
    (H : SheafOfModules.{u} (lisseEtaleStructureSheaf X)) :
    ModuleDerivedEtale X :=
  letI := h
  letI := hL
  (derived X hL).obj
    ((DerivedCategory.singleFunctor
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (0 : ℤ)).obj H)

/-- Degree-`p` cohomology of `Lg_! H` on the associated étale site. -/
abbrev homology (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (up ℤ)))
    (H : SheafOfModules.{u} (lisseEtaleStructureSheaf X)) (p : ℤ) :
    etaleModules X :=
  letI := h
  letI := hL
  (DerivedCategory.homologyFunctor (etaleModules X) p).obj (singleDerived X hL H)

end lisseEtaleModuleLowerShriek

namespace flatFppfModuleLowerShriek

/-- Homotopy-to-derived presentation of flat-fppf module lower shriek. -/
abbrev toDerived (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint] :
    HomotopyCategory (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ) ⥤
      ModuleDerived X :=
  letI := h
  (flatFppfModuleLowerShriek X).mapHomotopyCategory (up ℤ) ⋙
    DerivedCategory.Qh

/-- The homotopy-to-derived flat-fppf module lower shriek has a total left
derived functor. -/
theorem toDerived.hasLeftDerived (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    Functor.HasLeftDerivedFunctor (toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ)) :=
  by
    letI := h
    exact sorry

/-- Derived module lower shriek from the flat-fppf site to `D(𝒪_X)`. -/
abbrev derived (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    DerivedCategory (SheafOfModules.{u} (flatFppfStructureSheaf X)) ⥤
      ModuleDerived X :=
  letI := h
  letI := hL
  Functor.totalLeftDerived (toDerived X) DerivedCategory.Qh
    (HomotopyCategory.quasiIso
      (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))

/-- `Lg_!` of a flat-fppf module, viewed as an object of `D(𝒪_X)`. -/
abbrev singleDerived (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ)))
    (H : SheafOfModules.{u} (flatFppfStructureSheaf X)) :
    ModuleDerived X :=
  letI := h
  letI := hL
  (derived X hL).obj
    ((DerivedCategory.singleFunctor
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (0 : ℤ)).obj H)

/-- Degree-`p` cohomology of `Lg_! H` on the fppf site of `X`. -/
abbrev homology (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ)))
    (H : SheafOfModules.{u} (flatFppfStructureSheaf X)) (p : ℤ) :
    fppfModules X :=
  letI := h
  letI := hL
  (DerivedCategory.homologyFunctor (fppfModules X) p).obj (singleDerived X hL H)

end flatFppfModuleLowerShriek

end AlgebraicGeometry.AlgebraicStack
