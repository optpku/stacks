module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Composition
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.BaseChangeHomology
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Pushout.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.AffinePullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tensor

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Functor.LeftDerived.Homotopy.Composition
open CategoryTheory.ModuleCat.Pushout.DerivedExtension
open AlgebraicGeometry.Scheme.Modules.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived
open scoped AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- The tensor-product coefficient ring attached to two maps of commutative rings with
common source. -/
noncomputable def baseChangeRing (R A R' : CommRingCat.{u})
    (toA : R ⟶ A) (toR' : R ⟶ R') : CommRingCat.{u} :=
  -- Local instance justification (noncanonical choice): these explicit ring maps determine
  -- the two scalar structures used only to form their tensor product.
  let _ : Algebra R A := toA.hom.toAlgebra
  -- Local instance justification (noncanonical choice): this is the second explicit scalar
  -- structure belonging to the same tensor-product construction.
  let _ : Algebra R R' := toR'.hom.toAlgebra
  CommRingCat.of (A ⊗[R] R')

/-- The underlying type of `baseChangeRing` is the expected tensor product. -/
theorem baseChangeRing_coe (R A R' : CommRingCat.{u})
    (toA : R ⟶ A) (toR' : R ⟶ R') :
    baseChangeRing R A R' toA toR' = CommRingCat.of (let _ := toA.hom.toAlgebra
      let _ := toR'.hom.toAlgebra
      A ⊗[R] R') := sorry

/-- The right tensor-factor map into the pointwise tensor-product coefficient ring. -/
noncomputable def baseChangeRingRightMap
    (R A R' : CommRingCat.{u}) (toA : R ⟶ A) (toR' : R ⟶ R') :
    R' ⟶ baseChangeRing R A R' toA toR' :=
  -- Local instance justification (noncanonical choice): the two displayed ring maps determine
  -- the tensor-product coefficient ring and its right-factor inclusion.
  let _ : Algebra R A := toA.hom.toAlgebra
  -- Local instance justification (noncanonical choice): the second displayed ring map fixes the
  -- right tensor-factor scalar structure.
  let _ : Algebra R R' := toR'.hom.toAlgebra
  CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : R' →ₐ[R] A ⊗[R] R').toRingHom

/-- The left tensor-factor map into the pointwise tensor-product coefficient ring. -/
noncomputable def baseChangeRingLeftMap
    (R A R' : CommRingCat.{u}) (toA : R ⟶ A) (toR' : R ⟶ R') :
    A ⟶ baseChangeRing R A R' toA toR' :=
  -- Local instance justification (noncanonical choice): the two displayed ring maps determine
  -- the tensor-product coefficient ring and its left-factor inclusion.
  let _ : Algebra R A := toA.hom.toAlgebra
  -- Local instance justification (noncanonical choice): the second displayed ring map fixes the
  -- right tensor-factor scalar structure.
  let _ : Algebra R R' := toR'.hom.toAlgebra
  CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] R').toRingHom

/-- The two left-hand scalar structures on the tensor-product coefficient ring form the
canonical tower. -/
theorem baseChangeRing_leftScalarTower
    (R A R' : CommRingCat.{u}) (toA : R ⟶ A) (toR' : R ⟶ R') :
    let _ : Algebra R A := toA.hom.toAlgebra
    let _ : Algebra R R' := toR'.hom.toAlgebra
    let _ : Algebra A (baseChangeRing R A R' toA toR') :=
      (baseChangeRingLeftMap R A R' toA toR').hom.toAlgebra
    let _ : Algebra R (baseChangeRing R A R' toA toR') :=
      (toA ≫ baseChangeRingLeftMap R A R' toA toR').hom.toAlgebra
    IsScalarTower R A (baseChangeRing R A R' toA toR') := sorry

/-- The two right-hand scalar structures on the tensor-product coefficient ring form the
canonical tower. -/
theorem baseChangeRing_rightScalarTower
    (R A R' : CommRingCat.{u}) (toA : R ⟶ A) (toR' : R ⟶ R') :
    let _ : Algebra R A := toA.hom.toAlgebra
    let _ : Algebra R R' := toR'.hom.toAlgebra
    let _ : Algebra R' (baseChangeRing R A R' toA toR') :=
      (baseChangeRingRightMap R A R' toA toR').hom.toAlgebra
    let _ : Algebra R (baseChangeRing R A R' toA toR') :=
      (toA ≫ baseChangeRingLeftMap R A R' toA toR').hom.toAlgebra
    IsScalarTower R R' (baseChangeRing R A R' toA toR') := sorry

/-- The tensor-product coefficient ring is the pushout of its two factor maps. -/
theorem baseChangeRing_isPushout
    (R A R' : CommRingCat.{u}) (toA : R ⟶ A) (toR' : R ⟶ R') :
    let _ : Algebra R A := toA.hom.toAlgebra
    let _ : Algebra R R' := toR'.hom.toAlgebra
    let _ : Algebra A (baseChangeRing R A R' toA toR') :=
      (baseChangeRingLeftMap R A R' toA toR').hom.toAlgebra
    let _ : Algebra R' (baseChangeRing R A R' toA toR') :=
      (baseChangeRingRightMap R A R' toA toR').hom.toAlgebra
    let _ : Algebra R (baseChangeRing R A R' toA toR') :=
      (toA ≫ baseChangeRingLeftMap R A R' toA toR').hom.toAlgebra
    let _ : IsScalarTower R A (baseChangeRing R A R' toA toR') :=
      baseChangeRing_leftScalarTower R A R' toA toR'
    let _ : IsScalarTower R R' (baseChangeRing R A R' toA toR') :=
      baseChangeRing_rightScalarTower R A R' toA toR'
    Algebra.IsPushout R R' A (baseChangeRing R A R' toA toR') := sorry

/-- The canonical underlying `R'`-linear derived base change `K ⊗ᴸ_R R'` of an
`A`-complex, obtained by restriction to `R` followed by derived extension to `R'`. -/
noncomputable def derivedBaseChangeUnderlying
    (R A R' : CommRingCat.{u}) (toA : R ⟶ A) (toR' : R ⟶ R') :
    CategoryTheory.Functor (DerivedCategory (ModuleCat.{u} A))
      (DerivedCategory (ModuleCat.{u} R')) :=
  -- Local instance justification (noncanonical choice): the displayed structural map fixes the
  -- restriction-of-scalars route from `A` to `R`.
  let _ : Algebra R A := toA.hom.toAlgebra
  -- Local instance justification (noncanonical choice): the displayed base-change map fixes the
  -- derived extension route from `R` to `R'`.
  let _ : Algebra R R' := toR'.hom.toAlgebra
  baseDerived (R := R) (A := A) (R' := R')

/-- The canonical `R'`-linear point model. A strict tensor-ring lift is not required:
the tensor-ring action needed by the point criterion lives on cohomology, as provided by
`ModuleCat.DerivedBaseChange.homologyModule`. -/
noncomputable def DerivedBaseChangeModel
    (R A R' : CommRingCat.{u}) (toA : R ⟶ A) (toR' : R ⟶ R') :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} R') :=
  derivedBaseChangeUnderlying R A R' toA toR'

/-- The first object in the affine comparison, namely derived sections over `A` restricted
to `R` and then derived-base-changed to `R'`. -/
noncomputable def affineBaseChangedSections
    (R A R' : CommRingCat.{u}) (toA : R ⟶ A) (toR' : R ⟶ R')
    (K : DerivedCategory (ModuleCat.{u} A)) : DerivedCategory (ModuleCat.{u} R') :=
  (ModuleCat.derivedExtensionOfScalars toR'.hom).obj
    ((ModuleCat.derivedRestrictionOfScalars toA.hom).obj K)

/-- `affineBaseChangedSections` is restriction to the base followed by derived extension
to the changed base. -/
theorem affineBaseChangedSections_def
    (R A R' : CommRingCat.{u}) (toA : R ⟶ A) (toR' : R ⟶ R')
    (K : DerivedCategory (ModuleCat.{u} A)) :
    affineBaseChangedSections R A R' toA toR' K =
      (ModuleCat.derivedExtensionOfScalars toR'.hom).obj
        ((ModuleCat.derivedRestrictionOfScalars toA.hom).obj K) := sorry

/-- The middle object in the affine comparison, namely derived extension from `A` to
`A'`, viewed over the changed base ring `R'`. -/
noncomputable def affinePullbackSections
    (A R' A' : CommRingCat.{u}) (toA' : A ⟶ A') (toTarget : R' ⟶ A')
    (K : DerivedCategory (ModuleCat.{u} A)) : DerivedCategory (ModuleCat.{u} R') :=
  (ModuleCat.derivedRestrictionOfScalars toTarget.hom).obj
    ((ModuleCat.derivedExtensionOfScalars toA'.hom).obj K)

/-- `affinePullbackSections` is derived extension to `A'` followed by restriction to
`R'`. -/
theorem affinePullbackSections_def
    (A R' A' : CommRingCat.{u}) (toA' : A ⟶ A') (toTarget : R' ⟶ A')
    (K : DerivedCategory (ModuleCat.{u} A)) :
    affinePullbackSections A R' A' toA' toTarget K =
      (ModuleCat.derivedRestrictionOfScalars toTarget.hom).obj
        ((ModuleCat.derivedExtensionOfScalars toA'.hom).obj K) := sorry

/-- Derived target sections over `A'`, viewed over the changed base ring `R'`. -/
noncomputable def affineTargetSections
    (R' A' : CommRingCat.{u}) (toTarget : R' ⟶ A')
    (K' : DerivedCategory (ModuleCat.{u} A')) : DerivedCategory (ModuleCat.{u} R') :=
  (ModuleCat.derivedRestrictionOfScalars toTarget.hom).obj K'

/-- `affineTargetSections` is restriction of scalars from `A'` to `R'`. -/
theorem affineTargetSections_def
    (R' A' : CommRingCat.{u}) (toTarget : R' ⟶ A')
    (K' : DerivedCategory (ModuleCat.{u} A')) :
    affineTargetSections R' A' toTarget K' =
      (ModuleCat.derivedRestrictionOfScalars toTarget.hom).obj K' := sorry

/-- The two displayed derived morphisms on a compatible affine chart. The fixed source and
target complexes are the actual derived section objects, and the comparison is formed in
`D(R')` from the four section-ring maps. -/
structure AffineBaseChangeComparison.{v}
    (R A R' A' : CommRingCat.{v}) (toA : R ⟶ A) (toR' : R ⟶ R')
    (toA' : A ⟶ A') (toTarget : R' ⟶ A')
    (K : DerivedCategory (ModuleCat.{v} A))
    (K' : DerivedCategory (ModuleCat.{v} A')) where
  toPullbackSections :
    affineBaseChangedSections R A R' toA toR' K ⟶
      affinePullbackSections A R' A' toA' toTarget K
  toTargetSections :
    affinePullbackSections A R' A' toA' toTarget K ⟶
      affineTargetSections R' A' toTarget K'

namespace AffineBaseChangeComparison

/-- Construct an affine comparison from the two displayed arrows. -/
noncomputable def of
    (R A R' A' : CommRingCat.{u}) (toA : R ⟶ A) (toR' : R ⟶ R')
    (toA' : A ⟶ A') (toTarget : R' ⟶ A')
    (K : DerivedCategory (ModuleCat.{u} A))
    (K' : DerivedCategory (ModuleCat.{u} A'))
    (first : affineBaseChangedSections R A R' toA toR' K ⟶
      affinePullbackSections A R' A' toA' toTarget K)
    (second : affinePullbackSections A R' A' toA' toTarget K ⟶
      affineTargetSections R' A' toTarget K') :
    AffineBaseChangeComparison R A R' A' toA toR' toA' toTarget K K' where
  toPullbackSections := first
  toTargetSections := second

/-- The displayed affine base-change composite. -/
noncomputable def map
    {R A R' A' : CommRingCat.{u}} {toA : R ⟶ A} {toR' : R ⟶ R'}
    {toA' : A ⟶ A'} {toTarget : R' ⟶ A'}
    {K : DerivedCategory (ModuleCat.{u} A)}
    {K' : DerivedCategory (ModuleCat.{u} A')}
    (D : AffineBaseChangeComparison R A R' A' toA toR' toA' toTarget K K') :
    affineBaseChangedSections R A R' toA toR' K ⟶
      affineTargetSections R' A' toTarget K' :=
  D.toPullbackSections ≫ D.toTargetSections

/-- The affine comparison map is the composite of its two displayed arrows. -/
theorem map_eq
    {R A R' A' : CommRingCat.{u}} {toA : R ⟶ A} {toR' : R ⟶ R'}
    {toA' : A ⟶ A'} {toTarget : R' ⟶ A'}
    {K : DerivedCategory (ModuleCat.{u} A)}
    {K' : DerivedCategory (ModuleCat.{u} A')}
    (D : AffineBaseChangeComparison R A R' A' toA toR' toA' toTarget K K') :
    D.map = D.toPullbackSections ≫ D.toTargetSections := rfl

end AffineBaseChangeComparison

/-- Derived extension of affine sections from the source affine ring to the target affine
section ring. This retains the `A'`-module structure needed to localize at points of the
target affine open. -/
noncomputable def affineTargetLinearSource
    (A A' : CommRingCat.{u}) (toA' : A ⟶ A')
    (K : DerivedCategory (ModuleCat.{u} A)) : DerivedCategory (ModuleCat.{u} A') :=
  (ModuleCat.derivedExtensionOfScalars toA'.hom).obj K

/-- `affineTargetLinearSource` is derived extension along the target affine-ring map. -/
theorem affineTargetLinearSource_def
    (A A' : CommRingCat.{u}) (toA' : A ⟶ A')
    (K : DerivedCategory (ModuleCat.{u} A)) :
    affineTargetLinearSource A A' toA' K =
      (ModuleCat.derivedExtensionOfScalars toA'.hom).obj K := rfl

/-- An `A'`-linear lift of the displayed affine base-change composite, given its first
arrow. Composing that arrow with the restriction of `map` recovers the two-arrow affine
composite by `restriction_eq`; no invertibility of the first arrow is required. -/
structure AffineTargetLinearComparison.{v}
    (R A R' A' : CommRingCat.{v}) (toA : R ⟶ A) (toR' : R ⟶ R')
    (toA' : A ⟶ A') (toTarget : R' ⟶ A')
    (K : DerivedCategory (ModuleCat.{v} A))
    (K' : DerivedCategory (ModuleCat.{v} A'))
    (displayed : AffineBaseChangeComparison R A R' A' toA toR' toA' toTarget K K') where
  map : affineTargetLinearSource A A' toA' K ⟶ K'
  restriction_eq :
    displayed.toPullbackSections ≫
        (ModuleCat.derivedRestrictionOfScalars toTarget.hom).map map = displayed.map

namespace AffineTargetLinearComparison

/-- Construct a target-section-ring-linear comparison from its map and its restriction
identification with the displayed affine composite. -/
noncomputable def of
    (R A R' A' : CommRingCat.{u}) (toA : R ⟶ A) (toR' : R ⟶ R')
    (toA' : A ⟶ A') (toTarget : R' ⟶ A')
    (K : DerivedCategory (ModuleCat.{u} A))
    (K' : DerivedCategory (ModuleCat.{u} A'))
    (displayed : AffineBaseChangeComparison R A R' A' toA toR' toA' toTarget K K')
    (map : affineTargetLinearSource A A' toA' K ⟶ K')
    (restriction_eq : displayed.toPullbackSections ≫
      (ModuleCat.derivedRestrictionOfScalars toTarget.hom).map map = displayed.map) :
    AffineTargetLinearComparison R A R' A' toA toR' toA' toTarget K K' displayed where
  map := map
  restriction_eq := restriction_eq

/-- Restricting a target-linear comparison to `R'` recovers the displayed affine composite. -/
theorem map_restrict
    {R A R' A' : CommRingCat.{u}} {toA : R ⟶ A} {toR' : R ⟶ R'}
    {toA' : A ⟶ A'} {toTarget : R' ⟶ A'}
    {K : DerivedCategory (ModuleCat.{u} A)}
    {K' : DerivedCategory (ModuleCat.{u} A')}
    {displayed : AffineBaseChangeComparison R A R' A' toA toR' toA' toTarget K K'}
    (D : AffineTargetLinearComparison R A R' A' toA toR' toA' toTarget K K' displayed) :
    displayed.toPullbackSections ≫
        (ModuleCat.derivedRestrictionOfScalars toTarget.hom).map D.map = displayed.map :=
  D.restriction_eq

end AffineTargetLinearComparison


end AlgebraicGeometry.Scheme.DerivedQCoh

end

