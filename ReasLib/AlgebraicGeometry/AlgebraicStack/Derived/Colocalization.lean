module

public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent.SiteComparison

/-!
# Colocalization of `D_{LQCoh^{fbc}}(𝒪_X)` along the flat-fppf morphism

For an algebraic stack `X`, the restricted flat-fppf adjunction `Lg_! ⊣ g^*`
supplies the canonical functor `E ↦ Lg_! g^* E` on
`D_{LQCoh^{fbc}}(𝒪_X)`. Completing the counit to a distinguished triangle
yields a parasitic cone, and `Lg_! g^* E` is left-orthogonal to
`D_{Parasitic ∩ LQCoh^{fbc}}(𝒪_X)`.

The underlying principle is that a fully faithful left adjoint in an exact
adjunction identifies the counit source with the part left-orthogonal to the
kernel of the right adjoint; the counit cone lies in that kernel. Here this
principle is expressed for the derived flat-fppf comparison of algebraic stacks.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.ObjectProperty CategoryTheory.Pretriangulated
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.DerivedLQCohFbc

variable {S : Scheme.{u}}

/-- The canonical colocalization functor `E ↦ Lg_! g^* E` on
`D_{LQCoh^{fbc}}(𝒪_X)`, along the flat-fppf morphism of ringed topoi. -/
abbrev colocalize (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    DerivedLQCohFbc X ⥤ DerivedLQCohFbc X :=
  flatFppfInverseImageDerivedLQCohFbc X ⋙ flatFppfLowerShriekDerivedQCoh X hL

/-- `colocalize` is the composite of restricted derived `g^*` with restricted
derived `Lg_!`. -/
theorem colocalize_eq (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    colocalize X hL =
      flatFppfInverseImageDerivedLQCohFbc X ⋙ flatFppfLowerShriekDerivedQCoh X hL :=
  rfl

/-- The adjunction counit `Lg_! g^* E ⟶ E` of the restricted flat-fppf
adjunction on `D_{LQCoh^{fbc}}(𝒪_X)`. -/
abbrev colocalizeCounit (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    colocalize X hL ⟶ 𝟭 (DerivedLQCohFbc X) :=
  (flatFppfLowerShriekDerivedQCoh.adjunction X hL).counit

/-- `colocalizeCounit` is the counit of `flatFppfLowerShriekDerivedQCoh.adjunction`. -/
theorem colocalizeCounit_eq (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ))) :
    colocalizeCounit X hL = (flatFppfLowerShriekDerivedQCoh.adjunction X hL).counit :=
  rfl

/-- The counit `Lg_! g^* E ⟶ E` completes to a distinguished triangle in
`D_{LQCoh^{fbc}}(𝒪_X)` whose third vertex has parasitic cohomology. -/
theorem exists_colocalizationTriangle (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ)))
    (E : DerivedLQCohFbc X) :
    ∃ (P : DerivedLQCohFbc X) (f : E ⟶ P)
      (δ : P ⟶ ((colocalize X hL).obj E)⟦(1 : ℤ)⟧),
      Triangle.mk ((colocalizeCounit X hL).app E) f δ ∈ distTriang (DerivedLQCohFbc X) ∧
        derivedParasitic X P :=
  sorry

/-- `Lg_! g^* E` is left-orthogonal in `D(𝒪_X)` to objects with cohomology in
`Parasitic ∩ LQCoh^{fbc}`. -/
theorem colocalize_hom_eq_zero (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ)))
    (E : DerivedLQCohFbc X) :
    (DerivedCategory.cohomologyIn (FppfModules.parasiticLQCohFbc X)).leftOrthogonal
      ((inclusion X).obj ((colocalize X hL).obj E)) :=
  sorry

/-- `Lg_! g^* E` is left-orthogonal to `derivedParasitic` in
`D_{LQCoh^{fbc}}(𝒪_X)`. -/
theorem colocalize_leftOrthogonal (X : GroupoidsOver S) [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ)))
    (E : DerivedLQCohFbc X) :
    (derivedParasitic X).leftOrthogonal ((colocalize X hL).obj E) :=
  sorry

/-- Distinguished parasitic completions of the colocalization counit are unique
up to a unique isomorphism of triangles inducing the identity on `E`. -/
theorem colocalizationTriangle_unique {X : GroupoidsOver S} [AlgebraicStack X]
    [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hL : Functor.HasLeftDerivedFunctor (flatFppfModuleLowerShriek.toDerived X)
      (HomotopyCategory.quasiIso
        (SheafOfModules.{u} (flatFppfStructureSheaf X)) (up ℤ)))
    {E P P' : DerivedLQCohFbc X}
    {f : E ⟶ P} {δ : P ⟶ ((colocalize X hL).obj E)⟦(1 : ℤ)⟧}
    {f' : E ⟶ P'} {δ' : P' ⟶ ((colocalize X hL).obj E)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((colocalizeCounit X hL).app E) f δ ∈
      distTriang (DerivedLQCohFbc X))
    (hT' : Triangle.mk ((colocalizeCounit X hL).app E) f' δ' ∈
      distTriang (DerivedLQCohFbc X))
    (hP : derivedParasitic X P) (hP' : derivedParasitic X P') :
    ∃! e : Triangle.mk ((colocalizeCounit X hL).app E) f δ ≅
        Triangle.mk ((colocalizeCounit X hL).app E) f' δ',
      e.hom.hom₂ = 𝟙 E :=
  sorry

end AlgebraicGeometry.AlgebraicStack.DerivedLQCohFbc
