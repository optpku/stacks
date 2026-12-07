module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DifferentialGradedAlgebra
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.CellModel
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open RingedSite.Hom
-- Local instance justification (defeq pin): all tensor expressions use the canonical derived category of the coefficient sheaf presentation.
attribute [local instance] SheafOfModules.RingedSite.moduleCategoryHasDerivedCategory
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.DeRham.CanonicalTensor
variable {X S : Scheme.{u}} (p : X ⟶ S)

/-- The ordinary tensor bifunctor of coefficient-module complexes admits a total
left derived functor, computed by resolving both entries by K-flat module complexes. -/
theorem hasCoefficientDerivedTensor :
    DerivedCategory.DerivedTensor.Bifunctor.Has
      (C := RingedSpace.DeRham.Modules p.toLRSHom.toShHom) := by
  exact RingedSite.NativeDerived.CellTensor.hasCanonicalBifunctor
    (RingedSpace.DeRham.coefficients p.toLRSHom.toShHom)

-- Local instance justification (defeq pin): use the fixed total-left-derived tensor of this coefficient category, constructed from the augmented cell model above.
attribute [local instance] hasCoefficientDerivedTensor

/-- The coefficient-sheaf derived tensor is the total left derived functor of
ordinary totalized tensor, with its canonical derivation counit. -/
abbrev tensor :
    (ModuleDerived.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom) ×
      ModuleDerived.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)) ⥤
      ModuleDerived.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom) :=
  DerivedCategory.DerivedTensor.Bifunctor.functor

set_option backward.isDefEq.respectTransparency false in
/-- The cell-model unit computation applies to the specified coefficient tensor counit.
Only the unit is used here; the second complex need not be K-flat. -/
theorem unitCounit_isIso
    (L : CochainComplex (RingedSpace.DeRham.Modules p.toLRSHom.toShHom) ℤ) :
    IsIso (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfComplex
      (𝟙_ (CochainComplex (RingedSpace.DeRham.Modules p.toLRSHom.toShHom) ℤ)) L) := by
  have h := RingedSite.NativeDerived.CellTensor.canonicalUnitCounit_isIso
    (RingedSpace.DeRham.coefficients p.toLRSHom.toShHom) L
  let K := 𝟙_ (CochainComplex (RingedSpace.DeRham.Modules p.toLRSHom.toShHom) ℤ)
  let e := DerivedCategory.quotientCompQhIso
    (RingedSpace.DeRham.Modules p.toLRSHom.toShHom)
  letI : IsIso (Prod.mkHom (e.inv.app K) (e.inv.app L)) :=
    (isIso_prod_iff _ _).mpr ⟨inferInstance, inferInstance⟩
  change IsIso ((tensor p).map (Prod.mkHom (e.inv.app K) (e.inv.app L)) ≫
    DerivedCategory.DerivedTensor.Bifunctor.counitAppOfComplex K L) at h
  exact (isIso_comp_left_iff _ _).mp h

/-- Derived de Rham multiplication is the derived-to-ordinary tensor counit,
followed by localization of the extended wedge multiplication. -/
def multiplication :
    (tensor p).obj (DerivedPushforward.derivedComplex p, DerivedPushforward.derivedComplex p) ⟶
      DerivedPushforward.derivedComplex p :=
  DerivedCategory.DerivedTensor.Bifunctor.counitAppOfComplex
      (extendedDeRhamComplex p) (extendedDeRhamComplex p) ≫
    DerivedCategory.Q.map (extendedWedge p) ≫
    (DerivedCategory.quotientCompQhIso
      (RingedSpace.DeRham.Modules p.toLRSHom.toShHom)).inv.app (extendedDeRhamComplex p)

/-- Fixed-factor coefficient tensor has pointwise left-derived values computed by K-flat resolutions. -/
theorem hasFixedRightDerivedTensor :
    DerivedCategory.DerivedTensor.Right.Has
      (C := RingedSpace.DeRham.Modules p.toLRSHom.toShHom) := sorry

/-- Fixing one argument of the two-variable tensor retains the specified one-variable
derived universal property and its counit. -/
theorem fixedRightCompatible
    (E : ModuleDerived.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)) :
    DerivedCategory.DerivedTensor.Bifunctor.Right.Compatible E := sorry

-- Local instance justification (defeq pin): compare the two canonical derivations using their specified counits, rather than choosing an unrelated tensor isomorphism.
attribute [local instance] hasFixedRightDerivedTensor fixedRightCompatible

/-- Shift of the first factor in derived tensor, constructed by comparison with the
canonical fixed-right total-derived functor and its derived shift structure. -/
def shiftFirst
    (K E : ModuleDerived.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)) (n : ℤ) :
    (tensor p).obj (K⟦n⟧, E) ≅ ((tensor p).obj (K, E))⟦n⟧ :=
  ((DerivedCategory.DerivedTensor.Bifunctor.Right.iso E).app (K⟦n⟧)).symm ≪≫
    ((DerivedCategory.DerivedTensor.Right.functor E).commShiftIso n).app K ≪≫
    (shiftFunctor _ n).mapIso ((DerivedCategory.DerivedTensor.Bifunctor.Right.iso E).app K)

end AlgebraicGeometry.Scheme.DeRham.CanonicalTensor
