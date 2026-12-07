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
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Comparison.Affine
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

/-- The map `𝒪_{S,f(g'(x'))} ⟶ 𝒪_{S',f'(x')}` induced by `g`, with its source transported
along the pointwise equality supplied by the cartesian square. -/
noncomputable def baseChangeStalkMap
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (x' : X') :
    S.presheaf.stalk (f (g' x')) ⟶ S'.presheaf.stalk (f' x') :=
  (S.presheaf.stalkCongr (.of_eq
    (congrArg (fun k : X' ⟶ S ↦ k x') sq.w))).hom ≫ g.stalkMap (f' x')

/-- `baseChangeStalkMap` is the stalk map of `g` transported along the equality of the two
composites in the cartesian square. -/
theorem baseChangeStalkMap_def
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (x' : X') :
    baseChangeStalkMap g' f' f g sq x' =
      (S.presheaf.stalkCongr (.of_eq
        (congrArg (fun k : X' ⟶ S ↦ k x') sq.w))).hom ≫
          g.stalkMap (f' x') := sorry

/-- The four canonical stalk-ring maps induced by the cartesian square commute. -/
theorem baseChangeStalkMap_comm
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (x' : X') :
    f.stalkMap (g' x') ≫ g'.stalkMap x' =
      baseChangeStalkMap g' f' f g sq x' ≫ f'.stalkMap x' := sorry

/-- The compatibility equation needed to view the right-hand map of a commuting ring square
as a morphism of algebras over its upper-left corner. -/
theorem baseChangeRingMap_right_commutes
    (R A R' A' : CommRingCat.{u})
    (toA : R ⟶ A) (toR' : R ⟶ R') (toA' : A ⟶ A') (toTarget : R' ⟶ A')
    (comm : toA ≫ toA' = toR' ≫ toTarget) (r : R) :
    toTarget.hom (toR'.hom r) = toA'.hom (toA.hom r) := sorry

/-- The upper-right map of a commuting ring square respects the scalar structure induced by
the upper route. -/
theorem baseChangeRingMap_left_commutes
    (R A A' : CommRingCat.{u}) (toA : R ⟶ A) (toA' : A ⟶ A') (r : R) :
    toA'.hom (toA.hom r) = (toA ≫ toA').hom r := sorry

/-- The two factor maps of a commuting square have commuting images in its target
commutative ring. -/
theorem baseChangeRingMap_commute
    (A R' A' : CommRingCat.{u}) (toA' : A ⟶ A') (toTarget : R' ⟶ A')
    (a : A) (r' : R') :
    Commute (toA'.hom a) (toTarget.hom r') := sorry

/-- The canonical map from a tensor-product base-change ring induced by a commuting square of
commutative rings. -/
noncomputable def baseChangeRingMap
    (R A R' A' : CommRingCat.{u})
    (toA : R ⟶ A) (toR' : R ⟶ R') (toA' : A ⟶ A') (toTarget : R' ⟶ A')
    (comm : toA ≫ toA' = toR' ≫ toTarget) :
    baseChangeRing R A R' toA toR' ⟶ A' :=
  -- Local instance justification (noncanonical choice): the explicit upper ring map fixes the
  -- scalar structure used to form this tensor product.
  let _ : Algebra R A := toA.hom.toAlgebra
  -- Local instance justification (noncanonical choice): the explicit lower ring map fixes the
  -- second scalar structure used to form this tensor product.
  let _ : Algebra R R' := toR'.hom.toAlgebra
  -- Local instance justification (noncanonical choice): the composite along the upper and
  -- right edges fixes the target scalar structure.
  let _ : Algebra R A' := (toA ≫ toA').hom.toAlgebra
  let left : A →ₐ[R] A' :=
    { toRingHom := toA'.hom
      commutes' := baseChangeRingMap_left_commutes R A A' toA toA' }
  let right : R' →ₐ[R] A' :=
    { toRingHom := toTarget.hom
      commutes' := baseChangeRingMap_right_commutes R A R' A'
        toA toR' toA' toTarget comm }
  CommRingCat.ofHom
    (Algebra.TensorProduct.lift left right
      (baseChangeRingMap_commute A R' A' toA' toTarget)).toRingHom

/-- The tensor-product map induced by a commuting square restricts to its upper-right map on
the left tensor factor. -/
theorem baseChangeRingMap_includeLeft
    (R A R' A' : CommRingCat.{u})
    (toA : R ⟶ A) (toR' : R ⟶ R') (toA' : A ⟶ A') (toTarget : R' ⟶ A')
    (comm : toA ≫ toA' = toR' ≫ toTarget) :
    (baseChangeRingMap R A R' A' toA toR' toA' toTarget comm).hom.comp
        (-- Local instance justification (noncanonical choice): `toA` fixes the left tensor
         -- factor in this readout of `baseChangeRingMap`.
         let _ : Algebra R A := toA.hom.toAlgebra
         -- Local instance justification (noncanonical choice): `toR'` fixes the right tensor
         -- factor in this readout of `baseChangeRingMap`.
         let _ : Algebra R R' := toR'.hom.toAlgebra
         Algebra.TensorProduct.includeLeftRingHom) = toA'.hom := sorry

/-- The tensor-product stalk-ring map induced by a cartesian square at `x'`. -/
noncomputable def pointTensorMap
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (x' : X') :
    baseChangeRing (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x'))
        (S'.presheaf.stalk (f' x')) (f.stalkMap (g' x'))
        (baseChangeStalkMap g' f' f g sq x') ⟶
      X'.presheaf.stalk x' :=
  baseChangeRingMap (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x'))
    (S'.presheaf.stalk (f' x')) (X'.presheaf.stalk x')
    (f.stalkMap (g' x')) (baseChangeStalkMap g' f' f g sq x')
    (g'.stalkMap x') (f'.stalkMap x') (baseChangeStalkMap_comm g' f' f g sq x')

/-- The pointwise tensor-product map restricts to the stalk map of `g'` on the source-stalk
factor. -/
theorem pointTensorMap_includeLeft
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (x' : X') :
    (pointTensorMap g' f' f g sq x').hom.comp
        (-- Local instance justification (noncanonical choice): the stalk map of `f` fixes the
         -- left tensor-factor scalar structure at `x'`.
         let _ : Algebra (S.presheaf.stalk (f (g' x')))
            (X.presheaf.stalk (g' x')) := (f.stalkMap (g' x')).hom.toAlgebra
         -- Local instance justification (noncanonical choice): the transported stalk map of
         -- `g` fixes the right tensor-factor scalar structure at `x'`.
         let _ : Algebra (S.presheaf.stalk (f (g' x')))
            (S'.presheaf.stalk (f' x')) :=
           (baseChangeStalkMap g' f' f g sq x').hom.toAlgebra
         Algebra.TensorProduct.includeLeftRingHom) = (g'.stalkMap x').hom := sorry

/-- The map from the scalar-extended stalk of `K` to the stalk of `K'`, obtained from the
derived pullback-stalk comparison and `α`. -/
noncomputable def pointPullbackStalkMap
    {X' X : Scheme.{u}} (g' : X' ⟶ X) (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (x' : X') :
    (ModuleCat.derivedExtensionOfScalars (g'.stalkMap x').hom).obj
        (Stalk.obj ((ModuleDerived.Quasicoherent.inclusion X).obj K) (g' x')) ⟶
      Stalk.obj ((ModuleDerived.Quasicoherent.inclusion X').obj K') x' :=
  (AlgebraicGeometry.RingedSpace.modulePullbackDerived.Stalk.iso
    g'.toLRSHom.toShHom x').hom.app
      ((ModuleDerived.Quasicoherent.inclusion X).obj K) ≫
    (Stalk.functor x').map ((pullback.inclusionIso g').inv.app K) ≫
    (Stalk.functor x').map ((ModuleDerived.Quasicoherent.inclusion X').map α)

/-- `pointPullbackStalkMap` is the pullback-stalk comparison followed by the stalk of `α`. -/
theorem pointPullbackStalkMap_eq
    {X' X : Scheme.{u}} (g' : X' ⟶ X) (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (x' : X') :
    pointPullbackStalkMap g' K K' α x' =
      (AlgebraicGeometry.RingedSpace.modulePullbackDerived.Stalk.iso
        g'.toLRSHom.toShHom x').hom.app
          ((ModuleDerived.Quasicoherent.inclusion X).obj K) ≫
        (Stalk.functor x').map ((pullback.inclusionIso g').inv.app K) ≫
        (Stalk.functor x').map ((ModuleDerived.Quasicoherent.inclusion X').map α) := sorry

/-- The point-target comparison specializes the general cell-descended comparison.
Its naturality is inherited from that natural transformation. -/
noncomputable def pointBaseChangeTargetComparison
    {R A R' A' : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
    [Algebra R A] [Algebra R R']
    (σ : (A ⊗[R] R') →+* A') (ρ : A →+* A')
    (hleft : σ.comp Algebra.TensorProduct.includeLeftRingHom = ρ) :
    baseDerived (R := R) (A := A) (R' := R') ⟶
      ModuleCat.derivedExtensionOfScalars ρ ⋙
        ModuleCat.derivedRestrictionOfScalars
          (σ.comp Algebra.TensorProduct.includeRight.toRingHom) :=
  ModuleCat.DerivedBaseChange.comparisonNatTrans σ ρ hleft

/-- The canonical point-target morphism of 08HY. It is the cell descent of the ordinary scalar-extension comparison,
so its naturality is part of the explicit construction.
No Tor independence or invertibility is assumed. -/
noncomputable def canonicalPointTargetComparison
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (x' : X') :=
  let _ : Algebra (S.presheaf.stalk (f (g' x')))
      (X.presheaf.stalk (g' x')) := (f.stalkMap (g' x')).hom.toAlgebra
  let _ : Algebra (S.presheaf.stalk (f (g' x')))
      (S'.presheaf.stalk (f' x')) :=
    (baseChangeStalkMap g' f' f g sq x').hom.toAlgebra
  pointBaseChangeTargetComparison (pointTensorMap g' f' f g sq x').hom
    (g'.stalkMap x').hom (pointTensorMap_includeLeft g' f' f g sq x')

/-- The component of the canonical point-target morphism at a stalk complex. -/
noncomputable def canonicalPointTargetComparisonApp
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (x' : X')
    (M : DerivedCategory (ModuleCat (X.presheaf.stalk (g' x')))) :=
  (canonicalPointTargetComparison g' f' f g sq x').app M

/-- The point-target comparison is natural in the source stalk complex. -/
theorem canonicalPointTargetComparisonApp_naturality
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (x' : X')
    {M N : DerivedCategory (ModuleCat (X.presheaf.stalk (g' x')))} (φ : M ⟶ N) :
    (DerivedBaseChangeModel _ _ _ (f.stalkMap (g' x'))
      (baseChangeStalkMap g' f' f g sq x')).map φ ≫
        canonicalPointTargetComparisonApp g' f' f g sq x' N =
      canonicalPointTargetComparisonApp g' f' f g sq x' M ≫
        (ModuleCat.derivedExtensionOfScalars (g'.stalkMap x').hom ⋙
          ModuleCat.derivedRestrictionOfScalars
            ((pointTensorMap g' f' f g sq x').hom.comp
              (baseChangeRingRightMap _ _ _ (f.stalkMap (g' x'))
                (baseChangeStalkMap g' f' f g sq x')).hom)).map φ :=
  (canonicalPointTargetComparison g' f' f g sq x').naturality φ

/-- The canonical derived point comparison, followed by the restriction of the stalk map
induced by `α`. This is a morphism over `𝒪_{S',s'}`, not an isomorphism. -/
noncomputable def canonicalPointComparisonMap
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (x' : X') :=
  canonicalPointTargetComparisonApp g' f' f g sq x'
      (Stalk.obj ((ModuleDerived.Quasicoherent.inclusion X).obj K) (g' x')) ≫
    (ModuleCat.derivedRestrictionOfScalars
      ((pointTensorMap g' f' f g sq x').hom.comp
        (baseChangeRingRightMap _ _ _ (f.stalkMap (g' x'))
          (baseChangeStalkMap g' f' f g sq x')).hom)).map
      (pointPullbackStalkMap g' K K' α x')

/-- The point map of (36.26.0.1). The canonical tensor-ring action is constructed on
cohomology of the `R'`-linear derived base change, before ordinary extension to the target
stalk ring. It does not replace base change by derived extension from the source stalk. -/
noncomputable def canonicalPointCohomologyMap
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (x' : X') (i : ℤ) :=
  let _ : Algebra (S.presheaf.stalk (f (g' x')))
      (X.presheaf.stalk (g' x')) := (f.stalkMap (g' x')).hom.toAlgebra
  let _ : Algebra (S.presheaf.stalk (f (g' x')))
      (S'.presheaf.stalk (f' x')) :=
    (baseChangeStalkMap g' f' f g sq x').hom.toAlgebra
  ModuleCat.DerivedBaseChange.cohomologyMap (pointTensorMap g' f' f g sq x').hom
    (g'.stalkMap x').hom (pointTensorMap_includeLeft g' f' f g sq x')
    (Stalk.obj ((ModuleDerived.Quasicoherent.inclusion X).obj K) (g' x'))
    (Stalk.obj ((ModuleDerived.Quasicoherent.inclusion X').obj K') x')
    (pointPullbackStalkMap g' K K' α x') i


end AlgebraicGeometry.Scheme.DerivedQCoh

end

