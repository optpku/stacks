module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.PushforwardTensor
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.RelativeFilteredPushforward
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.RelativeGradedComparison
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Kunneth.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.RelativeCupProduct
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Composition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coextension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Bounded.Local
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Projection formula with ordinary coefficient tensor targets

The comparison below first takes the projection-formula mate, then applies the
specified pullback derivation counit and the ordinary tensor derivation counit.
The initial comparison is defined for arbitrary homotopy complexes. Explicit
identity-on-sections functor comparisons then connect identity coefficients and
scalar restriction to the literal relative inverse-image tensor complex. The
smooth projection formula is stated for quasicoherent base modules.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open AlgebraicGeometry.Scheme.RelativeCupProduct
open DerivedCategory.DerivedTensor.Bifunctor
open RingedSite.Hom
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.DeRham.RelativeProjectionFormula

attribute [local instance] SheafOfModules.RingedSite.moduleCategoryHasDerivedCategory
  CanonicalTensor.hasCoefficientDerivedTensor
  CanonicalTensor.coefficientPushforward_rightAdjoint
  CanonicalTensor.coefficientPullback_hasLeftDerived
  CanonicalTensor.coefficientPushforward_hasRightDerived

variable {X Y S T : Scheme.{u}} {f : X ⟶ Y} {p : X ⟶ S}
  {q : Y ⟶ T} {h : S ⟶ T} (sq : CommSq f p q h)

/-- Ordinary tensor of homotopy coefficient complexes, localized after tensoring. -/
abbrev ordinaryTensorTarget
    (K : ModuleHomotopy.{u} (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))
    (L : ModuleHomotopy.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)) :=
  (moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).obj
    (((modulePullbackHomotopy.{u} (Cohomology.coefficientHom sq)).obj K) ⊗ L)

/-- Derived pullback tensor to ordinary pullback tensor, using the two specified counits. -/
def ordinaryTensorComparison
    (K : ModuleHomotopy.{u} (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))
    (L : ModuleHomotopy.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)) :
    (CanonicalTensor.tensor p).obj
      ((CanonicalTensor.pullback sq).obj
        ((moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).obj K),
       (moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).obj L) ⟶
      ordinaryTensorTarget sq K L :=
  (CanonicalTensor.tensor p).map
      (Prod.mkHom ((CanonicalTensor.pullbackCounit sq).app K) (𝟙 _)) ≫
    (CanonicalTensor.tensorCounit p).app
      ((modulePullbackHomotopy.{u} (Cohomology.coefficientHom sq)).obj K, L)

/-- Projection formula followed by the actual comparison to ordinary tensor direct image. -/
def comparison
    (K : ModuleHomotopy.{u} (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))
    (L : ModuleHomotopy.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)) :
    (CanonicalTensor.tensor q).obj
      ((moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom)).obj K,
       (CanonicalTensor.pushforward sq).obj
         ((moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)).obj L)) ⟶
      (CanonicalTensor.pushforward sq).obj (ordinaryTensorTarget sq K L) :=
  CanonicalTensor.projectionFormulaMap sq _ _ ≫
    (CanonicalTensor.pushforward sq).map (ordinaryTensorComparison sq K L)

/-- The ordinary tensor target is reached by precisely the pullback and tensor counits. -/
theorem comparison_eq
    (K : ModuleHomotopy.{u} (RingedSpace.DeRham.coefficientSite q.toLRSHom.toShHom))
    (L : ModuleHomotopy.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)) :
    comparison sq K L = CanonicalTensor.projectionFormulaMap sq _ _ ≫
      (CanonicalTensor.pushforward sq).map
        ((CanonicalTensor.tensor p).map
            (Prod.mkHom ((CanonicalTensor.pullbackCounit sq).app K) (𝟙 _)) ≫
          (CanonicalTensor.tensorCounit p).app
            ((modulePullbackHomotopy.{u} (Cohomology.coefficientHom sq)).obj K, L)) := rfl

/-- The homotopy tensor presentation is compared with the ordinary tensor
complex by the quotient functor's tensorator, followed by localization.
Both arrows are the existing canonical functor comparisons. -/
def complexTargetIso
    (K : CochainComplex (RingedSpace.DeRham.Modules q.toLRSHom.toShHom) ℤ)
    (L : CochainComplex (RingedSpace.DeRham.Modules p.toLRSHom.toShHom) ℤ) :
    ordinaryTensorTarget sq
      ((HomotopyCategory.quotient _ (up ℤ)).obj K)
      ((HomotopyCategory.quotient _ (up ℤ)).obj L) ≅
    DerivedCategory.Q.obj
      (((modulePullbackComplex.{u} (Cohomology.coefficientHom sq)).obj K) ⊗ L) :=
  DerivedCategory.Qh.mapIso
      (Functor.Monoidal.μIso (HomotopyCategory.quotient _ (up ℤ))
        ((modulePullbackComplex.{u} (Cohomology.coefficientHom sq)).obj K) L) ≪≫
    (DerivedCategory.quotientCompQhIso _).app
      (((modulePullbackComplex.{u} (Cohomology.coefficientHom sq)).obj K) ⊗ L)

/-- The comparison with target literally the localization of an ordinary
pullback tensor complex, rather than a homotopy presentation. -/
def complexComparison
    (K : CochainComplex (RingedSpace.DeRham.Modules q.toLRSHom.toShHom) ℤ)
    (L : CochainComplex (RingedSpace.DeRham.Modules p.toLRSHom.toShHom) ℤ) :=
  comparison sq ((HomotopyCategory.quotient _ (up ℤ)).obj K)
      ((HomotopyCategory.quotient _ (up ℤ)).obj L) ≫
    (CanonicalTensor.pushforward sq).map (complexTargetIso sq K L).hom

set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative ordinary inverse-image tensor presentation for a general
module on `Y`, placed in degree `k`. Quasicoherent modules and base forms are
specializations of the same construction; no differential is required to be
linear over the top structure sheaf. -/
abbrev inverseImageTensorComplex (f : X ⟶ Y) (b : Y ⟶ S)
    (G : Y.toRingedSpace.Modules) (k : ℕ) :=
  (SheafOfModules.RingedSite.DeRham.complexRestriction
      (RingedSpace.DeRham.RelativeFiltration.baseRingMap
        f.toLRSHom.toShHom b.toLRSHom.toShHom)).obj
    (HomologicalComplex.tensorObj
      ((HomologicalComplex.single (RingedSpace.DeRham.Modules f.toLRSHom.toShHom)
          (up ℕ) k).obj
        ((SheafOfModules.RingedSite.InverseImage.modulePullback
          (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
          (TopologicalSpace.Opens.map f.toLRSHom.toShHom.hom.base) Y.sheaf).obj G))
      (RingedSpace.DeRham.complex f.toLRSHom.toShHom))

/-- Specialization recovers the literal target used by the graded comparison,
including its restriction of scalars and its placement in degree `k`. -/
theorem inverseImageTensorComplex_form (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    inverseImageTensorComplex f b
        (RingedSpace.DeRham.form b.toLRSHom.toShHom k) k =
      RingedSpace.DeRham.RelativeFiltration.inverseImageRelativeTensorComplex
        f.toLRSHom.toShHom b.toLRSHom.toShHom k := rfl

/-- Identity coefficients on `Y` and inverse-image coefficients on `X`. -/
theorem identitySquare (f : X ⟶ Y) : CommSq f f (𝟙 Y) (𝟙 Y) :=
  CommSq.mk (by simp)

section PullbackInverseImage

set_option backward.isDefEq.respectTransparency false

/-- The identity coefficient presentation of an ordinary module. -/
abbrev identityModule (G : Y.toRingedSpace.Modules) :=
  (SheafOfModules.RingedSite.restrictionAlong
    (RingedSpace.DeRham.structureMap (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom)).obj G

set_option synthInstance.maxHeartbeats 200000 in
-- The concrete inverse image requires the same colimit search budget as the literal target.
/-- Literal inverse image, with its intermediate coefficient action. -/
abbrev inverseImageModule (f : X ⟶ Y) (G : Y.toRingedSpace.Modules) :=
  (SheafOfModules.RingedSite.InverseImage.modulePullback
    (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
    (TopologicalSpace.Opens.map f.toLRSHom.toShHom.hom.base) Y.sheaf).obj G

set_option synthInstance.maxHeartbeats 200000 in
-- The unit uses the concrete inverse-image owner and its colimit instances.
/-- The inverse-image adjunction unit, viewed with identity coefficients. -/
abbrev inverseImageUnitFunction (f : X ⟶ Y) (G : Y.toRingedSpace.Modules)
    (U : (TopologicalSpace.Opens Y)ᵒᵖ) :=
  ((SheafOfModules.pullbackPushforwardAdjunction
    (SheafOfModules.RingedSite.InverseImage.structureMap
      (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
      (TopologicalSpace.Opens.map f.toLRSHom.toShHom.hom.base) Y.sheaf)).unit.app G).val.app U

/-- For the identity square, the coefficient map is the ordinary inverse-image
unit precomposed with the identity coefficient structure map. -/
theorem identitySquare_baseChangeMap (f : X ⟶ Y) :
    RingedSpace.DeRham.baseChangeMap
        ((identitySquare f).map (Scheme.forgetToLocallyRingedSpace ⋙
          LocallyRingedSpace.forgetToSheafedSpace)) =
      RingedSpace.DeRham.structureMap (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom ≫
        (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
          f.toLRSHom.toShHom.hom.base).unit.app Y.sheaf := by
  unfold RingedSpace.DeRham.baseChangeMap
  have hp : RingedSpace.DeRham.baseChangePullbackMap
      ((identitySquare f).map (Scheme.forgetToLocallyRingedSpace ⋙
        LocallyRingedSpace.forgetToSheafedSpace)) =
      (TopCat.Sheaf.pullback CommRingCat.{u} f.toLRSHom.toShHom.hom.base).map
        (RingedSpace.DeRham.structureMap (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom) := by
    simp [RingedSpace.DeRham.baseChangePullbackMap, TopCat.Sheaf.pullbackCongr]
    rfl
  rw [hp, Adjunction.homEquiv_unit]
  exact ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
    f.toLRSHom.toShHom.hom.base).unit.naturality _).symm

/-- Compatibility of the inverse-image unit with the identity-square coefficient action. -/
theorem inverseImageUnit_smul (f : X ⟶ Y) (G : Y.toRingedSpace.Modules)
    (U : (TopologicalSpace.Opens Y)ᵒᵖ)
    (r : (RingedSpace.DeRham.coefficients (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom).obj.obj U)
    (x : (identityModule G).val.obj U) :
    inverseImageUnitFunction f G U (r • x) =
      r • (show ((modulePushforward (Cohomology.coefficientHom (identitySquare f))).obj
        (inverseImageModule f G)).val.obj U from inverseImageUnitFunction f G U x) := by
  have hm := (inverseImageUnitFunction f G U).hom.map_smul
    ((RingedSpace.DeRham.structureMap (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom).hom.app U r) x
  change inverseImageUnitFunction f G U
      ((RingedSpace.DeRham.structureMap (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom).hom.app U r •
        (show G.val.obj U from x)) =
    (RingedSpace.DeRham.baseChangeMap
      ((identitySquare f).map (Scheme.forgetToLocallyRingedSpace ⋙
        LocallyRingedSpace.forgetToSheafedSpace))).hom.app U r •
      (show (inverseImageModule f G).val.obj
        ((TopologicalSpace.Opens.map f.toLRSHom.toShHom.hom.base).op.obj U)
        from inverseImageUnitFunction f G U x)
  rw [identitySquare_baseChangeMap]
  exact hm

/-- Components of the adjoint comparison; the function is the actual adjunction unit. -/
def inverseImageUnitApp (f : X ⟶ Y) (G : Y.toRingedSpace.Modules)
    (U : (TopologicalSpace.Opens Y)ᵒᵖ) :
    (identityModule G).val.obj U ⟶
      ((modulePushforward (Cohomology.coefficientHom (identitySquare f))).obj
        (inverseImageModule f G)).val.obj U :=
  ModuleCat.ofHom (X := (identityModule G).val.obj U)
    (Y := ((modulePushforward (Cohomology.coefficientHom (identitySquare f))).obj
      (inverseImageModule f G)).val.obj U) {
    toFun := fun x ↦ inverseImageUnitFunction f G U x
    map_add' := fun x y ↦ map_add (inverseImageUnitFunction f G U).hom x y
    map_smul' := inverseImageUnit_smul f G U }

set_option synthInstance.maxHeartbeats 200000 in
/-- The unit components commute with restriction of sections. -/
theorem inverseImageUnitApp_naturality (f : X ⟶ Y) (G : Y.toRingedSpace.Modules)
    {U V : (TopologicalSpace.Opens Y)ᵒᵖ} (i : U ⟶ V) :
    (identityModule G).val.map i ≫
      (ModuleCat.restrictScalars
        (((TopCat.Sheaf.ringSheafOfComm
          (RingedSpace.DeRham.coefficients (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom)).obj.map i).hom)).map
          (inverseImageUnitApp f G V) =
      inverseImageUnitApp f G U ≫
        ((modulePushforward (Cohomology.coefficientHom (identitySquare f))).obj
          (inverseImageModule f G)).val.map i := by
  ext x
  exact PresheafOfModules.naturality_apply
    ((SheafOfModules.pullbackPushforwardAdjunction
      (SheafOfModules.RingedSite.InverseImage.structureMap
        (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
        (TopologicalSpace.Opens.map f.toLRSHom.toShHom.hom.base) Y.sheaf)).unit.app G).val i x

/-- The specified unit, assembled as a coefficient-module morphism. -/
def inverseImageUnit (f : X ⟶ Y) (G : Y.toRingedSpace.Modules) :
    identityModule G ⟶
      (modulePushforward (Cohomology.coefficientHom (identitySquare f))).obj
        (inverseImageModule f G) where
  val := { app := inverseImageUnitApp f G
           naturality := inverseImageUnitApp_naturality f G }

/-- Ordinary coefficient pullback compared to literal inverse image by adjunction. -/
def pullbackInverseImageComparison (f : X ⟶ Y) (G : Y.toRingedSpace.Modules) :
    (modulePullback (Cohomology.coefficientHom (identitySquare f))).obj
      (identityModule G) ⟶ inverseImageModule f G :=
  (modulePullbackHomEquiv (Cohomology.coefficientHom (identitySquare f)) _ _).symm
    (inverseImageUnit f G)

/-- Pullback of the single complex, followed by single of the actual module comparison. -/
def singleInverseImageComparison (f : X ⟶ Y) (G : Y.toRingedSpace.Modules) (k : ℕ) :=
  (HomologicalComplex.singleMapHomologicalComplex
    (modulePullback (Cohomology.coefficientHom (identitySquare f))) (up ℕ) k).hom.app
      (identityModule G) ≫
    (HomologicalComplex.single (RingedSpace.DeRham.Modules f.toLRSHom.toShHom)
      (up ℕ) k).map (pullbackInverseImageComparison f G)

/-- Placement in natural degree `k` is negative shift after extension to integers.
Both identifications are mathlib's canonical single-complex identifications. -/
def singleExtendNegativeShiftIso (f : X ⟶ Y) (M : RingedSpace.DeRham.Modules
    f.toLRSHom.toShHom) (k : ℕ) :
    ((HomologicalComplex.single _ (up ℕ) k).obj M).extend embeddingUpNat ≅
      ((HomologicalComplex.single _ (up ℤ) 0).obj M)⟦-(k : ℤ)⟧ :=
  HomologicalComplex.extendSingleIso embeddingUpNat M k (k : ℤ) rfl ≪≫
    ((CochainComplex.singleFunctors _).shiftIso (-(k : ℤ)) (k : ℤ) 0
      (by simp)).symm.app M

/-- Transposition recovers precisely the inverse-image unit. -/
theorem pullbackInverseImageComparison_adj (f : X ⟶ Y) (G : Y.toRingedSpace.Modules) :
    (modulePullbackHomEquiv (Cohomology.coefficientHom (identitySquare f)) _ _)
      (pullbackInverseImageComparison f G) = inverseImageUnit f G :=
  Equiv.apply_symm_apply _ _

/-- Ordinary pullback tensor presentation, in the same coefficients as the literal target.
The single factor is in degree `k`: after extension to integers this is placement
in degree zero followed by shift `-(k : ℤ)`, not the positive shift. The other
factor is only linear over `f⁻¹𝒪_Y`; no top-ring-linear differential is used. -/
abbrev ordinaryPullbackTensorComplex (f : X ⟶ Y) (b : Y ⟶ S)
    (G : Y.toRingedSpace.Modules) (k : ℕ) :=
  (SheafOfModules.RingedSite.DeRham.complexRestriction
    (RingedSpace.DeRham.RelativeFiltration.baseRingMap
      f.toLRSHom.toShHom b.toLRSHom.toShHom)).obj
    (HomologicalComplex.tensorObj
      (((modulePullback (Cohomology.coefficientHom (identitySquare f))).mapHomologicalComplex
        (up ℕ)).obj ((HomologicalComplex.single _ (up ℕ) k).obj (identityModule G)))
      (RingedSpace.DeRham.complex f.toLRSHom.toShHom))

/-- The requested comparison is restriction of single/pullback comparison tensor identity. -/
def ordinaryPullbackInverseImageComparison (f : X ⟶ Y) (b : Y ⟶ S)
    (G : Y.toRingedSpace.Modules) (k : ℕ) :
    ordinaryPullbackTensorComplex f b G k ⟶ inverseImageTensorComplex f b G k :=
  (SheafOfModules.RingedSite.DeRham.complexRestriction
    (RingedSpace.DeRham.RelativeFiltration.baseRingMap
      f.toLRSHom.toShHom b.toLRSHom.toShHom)).map
    (HomologicalComplex.tensorHom (singleInverseImageComparison f G k)
      (𝟙 (RingedSpace.DeRham.complex f.toLRSHom.toShHom)))

/-- Extension of the specified comparison, with exactly the literal extended endpoints. -/
def extendedOrdinaryPullbackInverseImageComparison (f : X ⟶ Y) (b : Y ⟶ S)
    (G : Y.toRingedSpace.Modules) (k : ℕ) :
    (ordinaryPullbackTensorComplex f b G k).extend embeddingUpNat ⟶
      (inverseImageTensorComplex f b G k).extend embeddingUpNat :=
  HomologicalComplex.extendMap (ordinaryPullbackInverseImageComparison f b G k) embeddingUpNat

/-- Degreewise restriction/tensor factorization of the comparison. -/
theorem ordinaryPullbackInverseImageComparison_f (f : X ⟶ Y) (b : Y ⟶ S)
    (G : Y.toRingedSpace.Modules) (k n : ℕ) :
    (ordinaryPullbackInverseImageComparison f b G k).f n =
      (SheafOfModules.RingedSite.DeRham.restriction
        (RingedSpace.DeRham.RelativeFiltration.baseRingMap
          f.toLRSHom.toShHom b.toLRSHom.toShHom)).map
        ((HomologicalComplex.tensorHom (singleInverseImageComparison f G k)
          (𝟙 (RingedSpace.DeRham.complex f.toLRSHom.toShHom))).f n) := rfl

/-- The single comparison retains its two specified factors in every degree. -/
theorem singleInverseImageComparison_f (f : X ⟶ Y) (G : Y.toRingedSpace.Modules)
    (k n : ℕ) :
    (singleInverseImageComparison f G k).f n =
      ((HomologicalComplex.singleMapHomologicalComplex
        (modulePullback (Cohomology.coefficientHom (identitySquare f))) (up ℕ) k).hom.app
          (identityModule G)).f n ≫
      ((HomologicalComplex.single (RingedSpace.DeRham.Modules f.toLRSHom.toShHom)
        (up ℕ) k).map (pullbackInverseImageComparison f G)).f n := rfl

/-- On each tensor summand the only nonidentity factor is the single comparison.
Together with `ordinaryPullbackInverseImageComparison_f` this computes every term. -/
theorem singleInverseImageComparison_tensor_summand (f : X ⟶ Y)
    (G : Y.toRingedSpace.Modules) (k i j n : ℕ) (hij : i + j = n) :
    let A := ((modulePullback (Cohomology.coefficientHom (identitySquare f))).mapHomologicalComplex
      (up ℕ)).obj ((HomologicalComplex.single _ (up ℕ) k).obj (identityModule G))
    let B := (HomologicalComplex.single (RingedSpace.DeRham.Modules f.toLRSHom.toShHom)
      (up ℕ) k).obj (inverseImageModule f G)
    let D := RingedSpace.DeRham.complex f.toLRSHom.toShHom
    HomologicalComplex.ιTensorObj A D i j n hij ≫
      (HomologicalComplex.tensorHom (singleInverseImageComparison f G k) (𝟙 D)).f n =
      ((curriedTensor _).map ((singleInverseImageComparison f G k).f i)).app (D.X j) ≫
        ((curriedTensor _).obj (B.X i)).map ((𝟙 D : D ⟶ D).f j) ≫
          HomologicalComplex.ιTensorObj B D i j n hij := by
  apply HomologicalComplex.ι_mapBifunctorMap

/-- In nonnegative degrees, extension is conjugation by the standard extension identifications. -/
theorem extendedOrdinaryPullbackInverseImageComparison_f (f : X ⟶ Y) (b : Y ⟶ S)
    (G : Y.toRingedSpace.Modules) (k n : ℕ) :
    (extendedOrdinaryPullbackInverseImageComparison f b G k).f (n : ℤ) =
      ((ordinaryPullbackTensorComplex f b G k).extendXIso embeddingUpNat rfl).hom ≫
      (ordinaryPullbackInverseImageComparison f b G k).f n ≫
      ((inverseImageTensorComplex f b G k).extendXIso embeddingUpNat rfl).inv := by
  apply HomologicalComplex.extendMap_f

end PullbackInverseImage

/-- Restriction from identity coefficients to the coefficients of a base morphism. -/
theorem scalarSquare (b : Y ⟶ S) : CommSq (𝟙 Y) (𝟙 Y) b b :=
  CommSq.mk rfl

/-- The scalar restriction square uses exactly the coefficient-site map of the
relative filtered pushforward interface. -/
theorem scalarSquare_coefficientHom (b : Y ⟶ S) :
    Cohomology.coefficientHom (scalarSquare b) = scalarRestrictionHom b := rfl

/-- Apply the specified derived scalar restriction to the ordinary-tensor comparison.
This retains the actual composite direct image; no direct-image composition
isomorphism is inserted implicitly. -/
def scalarRestrictedComparison (f : X ⟶ Y) (b : Y ⟶ S)
    (K : ModuleHomotopy.{u} (RingedSpace.DeRham.coefficientSite (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom))
    (L : ModuleHomotopy.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) :=
  (CanonicalTensor.pushforward (scalarSquare b)).map (comparison (identitySquare f) K L)

/-- Scalar restriction acts on the displayed projection/counit composite by functoriality. -/
theorem scalarRestrictedComparison_eq (f : X ⟶ Y) (b : Y ⟶ S)
    (K : ModuleHomotopy.{u} (RingedSpace.DeRham.coefficientSite (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom))
    (L : ModuleHomotopy.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) :
    scalarRestrictedComparison f b K L =
      (CanonicalTensor.pushforward (scalarSquare b)).map
        (CanonicalTensor.projectionFormulaMap (identitySquare f) _ _) ≫
      (CanonicalTensor.pushforward (scalarSquare b)).map
        ((CanonicalTensor.pushforward (identitySquare f)).map
          (ordinaryTensorComparison (identitySquare f) K L)) := by
  exact Functor.map_comp _ _ _

/-! The complex-level spelling is kept separate from the homotopy-level
`scalarRestrictedComparison`.  In particular, its source is the quotient of
the displayed complexes and its last factor is the canonical tensorator
`complexTargetIso`; no comparison object is chosen by existence. -/

/-- Scalar restriction of the ordinary-complex comparison. -/
def scalarRestrictedComplexComparison (f : X ⟶ Y) (b : Y ⟶ S)
    (K : CochainComplex (RingedSpace.DeRham.Modules (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom) ℤ)
    (L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ) :=
  (CanonicalTensor.pushforward (scalarSquare b)).map
    (complexComparison (identitySquare f) K L)

/-- The complex comparison retains the projection mate, the two specified
    counits, and the quotient/tensor presentation comparison in this order. -/
theorem scalarRestrictedComplexComparison_eq (f : X ⟶ Y) (b : Y ⟶ S)
    (K : CochainComplex (RingedSpace.DeRham.Modules (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom) ℤ)
    (L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ) :
    scalarRestrictedComplexComparison f b K L =
      (CanonicalTensor.pushforward (scalarSquare b)).map
        (CanonicalTensor.projectionFormulaMap (identitySquare f) _ _) ≫
      (CanonicalTensor.pushforward (scalarSquare b)).map
        ((CanonicalTensor.pushforward (identitySquare f)).map
          (ordinaryTensorComparison (identitySquare f)
            ((HomotopyCategory.quotient _ (up ℤ)).obj K)
            ((HomotopyCategory.quotient _ (up ℤ)).obj L))) ≫
      (CanonicalTensor.pushforward (scalarSquare b)).map
        ((CanonicalTensor.pushforward (identitySquare f)).map
          (complexTargetIso (identitySquare f) K L).hom) := by
  simp only [scalarRestrictedComplexComparison, complexComparison, comparison,
    Functor.map_comp, Category.assoc]

/-! The following objects are the coefficient-site presentation used by the
first-page consumer.  They deliberately repeat the formula at this lower
layer, so this file does not import the spectral-sequence facade. -/

/-- Base forms in the identity-coefficient category, concentrated in degree zero. -/
abbrev pageOneFormDerived (b : Y ⟶ S) (p : ℕ) :
    ModuleDerived.{u} (RingedSpace.DeRham.coefficientSite (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom) :=
  (@DerivedCategory.singleFunctor
    (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom))
    _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory
      (RingedSpace.DeRham.coefficientSite (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom)) 0).obj
      ((SheafOfModules.RingedSite.restrictionAlong
        (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).obj
          (RingedSpace.DeRham.form b.toLRSHom.toShHom p))

section PageOneDerived

variable (f : X ⟶ Y) (b : Y ⟶ S)
variable [hPush : Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{u}
    (DerivedPushforward.pushforwardHom f))
  (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))]
variable [hRestr : Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{u} (scalarRestrictionHom b))
  (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom))]
variable [hTensor : @Has
  (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom)) _ _
  (RingedSite.Hom.moduleCat_hasDerivedCategory
    (RingedSpace.DeRham.coefficientSite (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom))
  _ _ _ _ _ _ _]

/-- The derived tensor object `D_p` used by the first-page term. -/
abbrev pageOneDerivedTensor (p : ℕ) :
    ModuleDerived.{u} (RingedSpace.DeRham.coefficientSite b.toLRSHom.toShHom) :=
  (@modulePushforwardDerived.{u}
    _ _ (scalarRestrictionHom b) inferInstance inferInstance hRestr).obj
      (((@coefficientDerivedTensor _ _ (𝟙 Y : Y ⟶ Y) hTensor).obj
        (pageOneFormDerived b p)).obj
          ((@modulePushforwardDerived.{u}
            _ _ (DerivedPushforward.pushforwardHom f)
            inferInstance inferInstance hPush).obj
              (DerivedPushforward.derivedComplex f)))

/-- Move the first factor through the specified tensor/direct-image shifts. -/
def pageOneTensorShiftIso (p : ℕ) (n : ℤ) :
    ((CanonicalTensor.pushforward (scalarSquare b)).obj
      ((CanonicalTensor.tensor (𝟙 Y : Y ⟶ Y)).obj
        ((pageOneFormDerived b p)⟦n⟧,
          (@modulePushforwardDerived.{u}
            _ _ (DerivedPushforward.pushforwardHom f)
            inferInstance inferInstance hPush).obj
            (DerivedPushforward.derivedComplex f)))) ≅
      (pageOneDerivedTensor f b p)⟦n⟧ := by
  letI := CanonicalTensor.pushforwardCommShift (scalarSquare b)
  exact (CanonicalTensor.pushforward (scalarSquare b)).mapIso
      (CanonicalTensor.shiftFirst (𝟙 Y : Y ⟶ Y) (pageOneFormDerived b p)
        ((@modulePushforwardDerived.{u}
          _ _ (DerivedPushforward.pushforwardHom f)
          inferInstance inferInstance hPush).obj
          (DerivedPushforward.derivedComplex f)) n) ≪≫
    ((CanonicalTensor.pushforward (scalarSquare b)).commShiftIso n).app _

/-- The canonical negative-shift presentation, with no geometric assumptions. -/
def pageOneNegativeShiftIso (p : ℕ) :=
  (pageOneTensorShiftIso f b p (-(p : ℤ))).symm

end PageOneDerived

/-- Applying the specified total right-derived functor to the literal inverse-image complex. -/
abbrev pageOneInverseImageTarget (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) :=
  (Functor.RightDerived.Homotopy.cochainFunctor
    (RelativeFilteredPushforward.pushforward f b)).obj
      ((RelativeGradedComparison.inverseImageRelativeTensorComplex f b p).extend embeddingUpNat)

/-- A type-level check that the named page-one endpoint is the specified
cochain-functor value, rather than a separately selected derived object. -/
theorem pageOneInverseImageTarget_eq_cochainFunctor (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) :
    pageOneInverseImageTarget f b p =
      (Functor.RightDerived.Homotopy.cochainFunctor
        (RelativeFilteredPushforward.pushforward f b)).obj
        ((RelativeGradedComparison.inverseImageRelativeTensorComplex f b p).extend
          embeddingUpNat) := rfl


section Presentations

set_option backward.isDefEq.respectTransparency false

/-- Ordinary structure-sheaf modules in the identity-coefficient presentation.
The functor is restriction along the specified inverse-image structure map. -/
abbrev identityCoefficients (Y : Scheme.{u}) :
    Y.toRingedSpace.Modules ⥤ RingedSpace.DeRham.Modules (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom :=
  SheafOfModules.RingedSite.restrictionAlong.{u, u, u, u}
    (RingedSpace.DeRham.structureMap (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom)

set_option synthInstance.maxHeartbeats 200000 in
/-- The ordinary inverse image over `f⁻¹𝒪_Y`, before any extension to `𝒪_X`. -/
abbrev inverseImageModules (f : X ⟶ Y) :
    Y.toRingedSpace.Modules ⥤ RingedSpace.DeRham.Modules f.toLRSHom.toShHom :=
  SheafOfModules.RingedSite.InverseImage.modulePullback
    (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
    (TopologicalSpace.Opens.map f.toLRSHom.toShHom.hom.base) Y.sheaf

set_option synthInstance.maxHeartbeats 200000 in
/-- The right adjoint used by ordinary inverse image. -/
abbrev inverseImagePushforward (f : X ⟶ Y) :=
  SheafOfModules.pushforward.{u}
    (SheafOfModules.RingedSite.InverseImage.structureMap
      (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
      (TopologicalSpace.Opens.map f.toLRSHom.toShHom.hom.base) Y.sheaf)

set_option synthInstance.maxHeartbeats 200000 in
/-- The specified ordinary inverse-image adjunction, in the same presentations. -/
def inverseImageAdjunction (f : X ⟶ Y) :
    inverseImageModules f ⊣ inverseImagePushforward f :=
  SheafOfModules.pullbackPushforwardAdjunction
    (SheafOfModules.RingedSite.InverseImage.structureMap
      (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
      (TopologicalSpace.Opens.map f.toLRSHom.toShHom.hom.base) Y.sheaf)

/-- The two scalar actions on sections agree: the coefficient-square map is
restriction of the ordinary inverse-image unit along the identity structure map. -/
theorem identityCoefficientPushforward_smul (f : X ⟶ Y)
    (N : RingedSpace.DeRham.Modules f.toLRSHom.toShHom)
    (U : (TopologicalSpace.Opens Y)ᵒᵖ)
    (r : (RingedSpace.DeRham.coefficients (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom).obj.obj U)
    (x : N.val.obj ((TopologicalSpace.Opens.map f.toLRSHom.toShHom.hom.base).op.obj U)) :
    (ModuleCat.smul
      (((identityCoefficients Y).obj ((inverseImagePushforward f).obj N)).val.obj U) r).hom x =
      (ModuleCat.smul
        (((modulePushforward.{u} (Cohomology.coefficientHom
          (identitySquare f))).obj N).val.obj U) r).hom x := by
  sorry

/-- Identity on sections identifies the two right-adjoint presentations.
No module, morphism, or isomorphism is selected from an existence assertion. -/
def identityCoefficientPushforwardIso (f : X ⟶ Y) :
    inverseImagePushforward f ⋙ identityCoefficients Y ≅
      modulePushforward.{u} (Cohomology.coefficientHom (identitySquare f)) :=
  NatIso.ofComponents (fun N =>
    { hom := { val :=
        { app := fun U => ModuleCat.ofHom
            (X := ((identityCoefficients Y).obj ((inverseImagePushforward f).obj N)).val.obj U)
            (Y := ((modulePushforward.{u} (Cohomology.coefficientHom (identitySquare f))).obj N).val.obj U)
            { toFun := fun x => x
              map_add' := fun _ _ => rfl
              map_smul' := identityCoefficientPushforward_smul f N U }
          naturality := by intros; ext; rfl } }
      inv := { val :=
        { app := fun U => ModuleCat.ofHom
            (X := ((modulePushforward.{u} (Cohomology.coefficientHom (identitySquare f))).obj N).val.obj U)
            (Y := ((identityCoefficients Y).obj ((inverseImagePushforward f).obj N)).val.obj U)
            { toFun := fun x => x
              map_add' := fun _ _ => rfl
              map_smul' := fun r x => (identityCoefficientPushforward_smul f N U r x).symm }
          naturality := by intros; ext; rfl } }
      hom_inv_id := by ext; rfl
      inv_hom_id := by ext; rfl }) (by intros; ext; rfl)

/-- The comparison is the transpose of the ordinary inverse-image unit,
restricted to identity coefficients. -/
def identityPullbackComparisonApp (f : X ⟶ Y) (G : Y.toRingedSpace.Modules) :
    (modulePullback.{u} (Cohomology.coefficientHom (identitySquare f))).obj
        ((identityCoefficients Y).obj G) ⟶ (inverseImageModules f).obj G :=
  ((modulePullbackPushforwardAdjunction.{u}
    (Cohomology.coefficientHom (identitySquare f))).homEquiv _ _).symm
    ((identityCoefficients Y).map
        ((inverseImageAdjunction f).unit.app G) ≫
      (identityCoefficientPushforwardIso f).hom.app ((inverseImageModules f).obj G))

/-- Naturality of the specified adjunction mate. -/
theorem identityPullbackComparisonApp_naturality (f : X ⟶ Y)
    {G H : Y.toRingedSpace.Modules} (a : G ⟶ H) :
    (modulePullback.{u} (Cohomology.coefficientHom (identitySquare f))).map
        ((identityCoefficients Y).map a) ≫ identityPullbackComparisonApp f H =
      identityPullbackComparisonApp f G ≫ (inverseImageModules f).map a := by
  apply ((modulePullbackPushforwardAdjunction.{u}
    (Cohomology.coefficientHom (identitySquare f))).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [identityPullbackComparisonApp, Equiv.apply_symm_apply]
  rw [← Category.assoc, ← Functor.map_comp]
  have hη : a ≫ (inverseImageAdjunction f).unit.app H =
      (inverseImageAdjunction f).unit.app G ≫
        (inverseImagePushforward f).map ((inverseImageModules f).map a) :=
    (inverseImageAdjunction f).unit.naturality a
  have he :
      (identityCoefficients Y).map
          ((inverseImagePushforward f).map ((inverseImageModules f).map a)) ≫
        (identityCoefficientPushforwardIso f).hom.app ((inverseImageModules f).obj H) =
      (identityCoefficientPushforwardIso f).hom.app ((inverseImageModules f).obj G) ≫
        (modulePushforward.{u} (Cohomology.coefficientHom (identitySquare f))).map
          ((inverseImageModules f).map a) :=
    (identityCoefficientPushforwardIso f).hom.naturality ((inverseImageModules f).map a)
  rw [hη, Functor.map_comp, Category.assoc, he]
  simp only [Category.assoc]


/-- Actual comparison of functors, with the identity-coefficient transport explicit. -/
def identityPullbackComparison (f : X ⟶ Y) :
    identityCoefficients Y ⋙ modulePullback.{u}
        (Cohomology.coefficientHom (identitySquare f)) ⟶ inverseImageModules f where
  app := identityPullbackComparisonApp f
  naturality := fun _ _ a => identityPullbackComparisonApp_naturality f a

/-- Transposing the comparison recovers the restricted ordinary inverse-image unit. -/
theorem identityPullbackComparisonApp_mate (f : X ⟶ Y) (G : Y.toRingedSpace.Modules) :
    ((modulePullbackPushforwardAdjunction.{u}
      (Cohomology.coefficientHom (identitySquare f))).homEquiv _ _)
        (identityPullbackComparisonApp f G) =
      (identityCoefficients Y).map
        ((inverseImageAdjunction f).unit.app G) ≫
        (identityCoefficientPushforwardIso f).hom.app ((inverseImageModules f).obj G) :=
  (Equiv.apply_symm_apply _ _)


/-- The presentation comparison on complexes is degreewise the specified mate. -/
def identityPullbackComplexComparison (f : X ⟶ Y)
    (K : CochainComplex Y.toRingedSpace.Modules ℤ) :
    (modulePullbackComplex.{u} (Cohomology.coefficientHom (identitySquare f))).obj
        (((identityCoefficients Y).mapHomologicalComplex (up ℤ)).obj K) ⟶
      ((inverseImageModules f).mapHomologicalComplex (up ℤ)).obj K where
  f n := identityPullbackComparisonApp f (K.X n)
  comm' i j _ := (identityPullbackComparisonApp_naturality f (K.d i j)).symm

/-- The literal relative triangle, with no equality of coefficient sites suppressed. -/
theorem relativeSquare (f : X ⟶ Y) (b : Y ⟶ S) :
    CommSq f (f ≫ b) b (𝟙 S) := CommSq.mk (by simp)

/-- Restrict scalars from `f⁻¹𝒪_Y` to `(f ≫ b)⁻¹𝒪_S` on `X`. -/
abbrev relativeRestriction (f : X ⟶ Y) (b : Y ⟶ S) :=
  SheafOfModules.RingedSite.restrictionAlong.{u, u, u, u}
    (RingedSpace.DeRham.RelativeFiltration.baseRingMap
      f.toLRSHom.toShHom b.toLRSHom.toShHom)

/-- The scalar action for iterated coefficient direct image agrees with the
scalar action for relative direct image after restriction on `X`. -/
theorem scalarPushforward_smul (f : X ⟶ Y) (b : Y ⟶ S)
    (N : RingedSpace.DeRham.Modules f.toLRSHom.toShHom)
    (U : (TopologicalSpace.Opens Y)ᵒᵖ)
    (r : (RingedSpace.DeRham.coefficients b.toLRSHom.toShHom).obj.obj U)
    (x : N.val.obj ((TopologicalSpace.Opens.map f.toLRSHom.toShHom.hom.base).op.obj U)) :
    (ModuleCat.smul
      (((modulePushforward.{u} (scalarRestrictionHom b)).obj
        ((modulePushforward.{u} (Cohomology.coefficientHom (identitySquare f))).obj N)).val.obj U) r).hom x =
    (ModuleCat.smul
      (((modulePushforward.{u} (relativePushforwardHom (relativeSquare f b))).obj
        ((relativeRestriction f b).obj N)).val.obj U) r).hom x := by
  sorry

/-- Explicit direct-image composition comparison: both maps are identity on sections. -/
def scalarPushforwardIso (f : X ⟶ Y) (b : Y ⟶ S) :
    modulePushforward.{u} (Cohomology.coefficientHom (identitySquare f)) ⋙
        modulePushforward.{u} (scalarRestrictionHom b) ≅
      relativeRestriction f b ⋙
        modulePushforward.{u} (relativePushforwardHom (relativeSquare f b)) :=
  NatIso.ofComponents (fun N =>
    { hom := { val :=
        { app := fun U => ModuleCat.ofHom
            (X := ((modulePushforward.{u} (scalarRestrictionHom b)).obj
              ((modulePushforward.{u} (Cohomology.coefficientHom (identitySquare f))).obj N)).val.obj U)
            (Y := ((modulePushforward.{u} (relativePushforwardHom (relativeSquare f b))).obj
              ((relativeRestriction f b).obj N)).val.obj U)
            { toFun := fun x => x
              map_add' := fun _ _ => rfl
              map_smul' := scalarPushforward_smul f b N U }
          naturality := by intros; ext; rfl } }
      inv := { val :=
        { app := fun U => ModuleCat.ofHom
            (X := ((modulePushforward.{u} (relativePushforwardHom (relativeSquare f b))).obj
              ((relativeRestriction f b).obj N)).val.obj U)
            (Y := ((modulePushforward.{u} (scalarRestrictionHom b)).obj
              ((modulePushforward.{u} (Cohomology.coefficientHom (identitySquare f))).obj N)).val.obj U)
            { toFun := fun x => x
              map_add' := fun _ _ => rfl
              map_smul' := fun r x => (scalarPushforward_smul f b N U r x).symm }
          naturality := by intros; ext; rfl } }
      hom_inv_id := by ext; rfl
      inv_hom_id := by ext; rfl }) (by intros; ext; rfl)

/-- Derived restriction is induced by the actual exact restriction functor. -/
abbrev relativeRestrictionDerived (f : X ⟶ Y) (b : Y ⟶ S) :
    ModuleDerived.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) ⥤
      ModuleDerived.{u} (RingedSpace.DeRham.coefficientSite (f ≫ b).toLRSHom.toShHom) :=
  @Functor.mapDerivedCategory
    (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) _ _
    (moduleCat_hasDerivedCategory.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
    (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite (f ≫ b).toLRSHom.toShHom)) _ _
    (moduleCat_hasDerivedCategory.{u} (RingedSpace.DeRham.coefficientSite (f ≫ b).toLRSHom.toShHom))
    (relativeRestriction f b) _ _ _

/-- Exact restriction commutes with the specified module localization.
Both derived-category structures are pinned to the coefficient-site owner. -/
def relativeRestrictionLocalizationIso (f : X ⟶ Y) (b : Y ⟶ S) :
    moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) ⋙
        relativeRestrictionDerived f b ≅
      (relativeRestriction f b).mapHomotopyCategory (up ℤ) ⋙
        moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite (f ≫ b).toLRSHom.toShHom) :=
  @Functor.mapDerivedCategoryFactorsh
    (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) _ _
    (moduleCat_hasDerivedCategory.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
    (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite (f ≫ b).toLRSHom.toShHom)) _ _
    (moduleCat_hasDerivedCategory.{u} (RingedSpace.DeRham.coefficientSite (f ≫ b).toLRSHom.toShHom))
    (relativeRestriction f b) _ _ _

/-- The same exact-restriction localization comparison on ordinary complexes. -/
def relativeRestrictionComplexLocalizationIso (f : X ⟶ Y) (b : Y ⟶ S) :
    (DerivedCategory.Q : CochainComplex
      (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ ⥤ _) ⋙
        relativeRestrictionDerived f b ≅
      (relativeRestriction f b).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q :=
  @Functor.mapDerivedCategoryFactors
    (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) _ _
    (moduleCat_hasDerivedCategory.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
    (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite (f ≫ b).toLRSHom.toShHom)) _ _
    (moduleCat_hasDerivedCategory.{u} (RingedSpace.DeRham.coefficientSite (f ≫ b).toLRSHom.toShHom))
    (relativeRestriction f b) _ _ _

/-- The ordinary composite, on homotopy complexes, followed by localization. -/
abbrev scalarCompositeSource (f : X ⟶ Y) (b : Y ⟶ S) :=
  (modulePushforward.{u} (Cohomology.coefficientHom (identitySquare f))).mapHomotopyCategory (up ℤ) ⋙
    modulePushforwardToDerived.{u} (scalarRestrictionHom b)

/-- The specified unit for the iterated derived direct image. -/
def scalarCompositeUnit (f : X ⟶ Y) (b : Y ⟶ S) :
    scalarCompositeSource f b ⟶
      moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) ⋙
        (CanonicalTensor.pushforward (identitySquare f) ⋙
          CanonicalTensor.pushforward (scalarSquare b)) :=
  Functor.whiskerLeft
      ((modulePushforward.{u} (Cohomology.coefficientHom (identitySquare f))).mapHomotopyCategory (up ℤ))
      ((modulePushforwardToDerived.{u} (Cohomology.coefficientHom (scalarSquare b))).totalRightDerivedUnit
        (moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite
          (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom))
        (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite
          (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom))) ≫
    Functor.whiskerRight
      ((modulePushforwardToDerived.{u} (Cohomology.coefficientHom
        (identitySquare f))).totalRightDerivedUnit
        (moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
        (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)))
      (CanonicalTensor.pushforward (scalarSquare b))

/-- The actual composite of the two coefficient-site morphisms. -/
abbrev scalarCompositeHom (f : X ⟶ Y) (b : Y ⟶ S) :=
  (Cohomology.coefficientHom (identitySquare f)).comp (scalarRestrictionHom b)

/-- Existence of its native derived direct image is the existing K-injective
construction on the source module category. No new existence axiom is used. -/
theorem scalarComposite_hasRightDerived (f : X ⟶ Y) (b : Y ⟶ S) :
    Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u} (scalarCompositeHom f b))
      (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) :=
  modulePushforwardToDerived.hasRightDerived (scalarCompositeHom f b)

attribute [local instance] scalarComposite_hasRightDerived

/-- The fixed native derived functor of the composite coefficient morphism. -/
abbrev scalarCompositeDerived (f : X ⟶ Y) (b : Y ⟶ S) :=
  modulePushforwardDerived.{u} (scalarCompositeHom f b)

/-- Ordinary direct-image composition, lifted to the homotopy presentations. -/
def scalarCompositeHomotopyIso (f : X ⟶ Y) (b : Y ⟶ S) :
    scalarCompositeSource f b ≅ modulePushforwardToDerived.{u} (scalarCompositeHom f b) :=
  Functor.isoWhiskerRight
    (Functor.mapHomotopyCategoryCompIso
      (modulePushforwardCompIso
        (Cohomology.coefficientHom (identitySquare f)) (scalarRestrictionHom b)) (up ℤ))
    (moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite b.toLRSHom.toShHom))

/-- The native right-derivation unit of that composite. -/
abbrev scalarNativeUnit (f : X ⟶ Y) (b : Y ⟶ S) :=
  (modulePushforwardToDerived.{u} (scalarCompositeHom f b)).totalRightDerivedUnit
    (moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
    (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))

/-- A specified map from native composite direct image to iterated direct image,
constructed using the already established native right-derived universal property. -/
def scalarCompositeComparison (f : X ⟶ Y) (b : Y ⟶ S) :
    scalarCompositeDerived f b ⟶
      CanonicalTensor.pushforward (identitySquare f) ⋙
        CanonicalTensor.pushforward (scalarSquare b) :=
  Functor.rightDerivedDesc _ (scalarNativeUnit f b)
    (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) _
    ((scalarCompositeHomotopyIso f b).inv ≫ scalarCompositeUnit f b)

/-- D1: invertibility of this specified comparison is the only new obligation
used to reverse direct-image composition. -/
theorem scalarCompositeComparison_isIso (f : X ⟶ Y) (b : Y ⟶ S) :
    IsIso (scalarCompositeComparison f b) := by
  sorry

-- Normalizing these two specified coefficient presentations exceeded the default budget.
set_option maxHeartbeats 600000 in
/-- The relative direct image of the exact scalar restriction. -/
abbrev scalarCompositeTarget (f : X ⟶ Y) (b : Y ⟶ S) :
    ModuleDerived.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) ⥤
      ModuleDerived.{u} (RingedSpace.DeRham.coefficientSite b.toLRSHom.toShHom) :=
  relativeRestrictionDerived f b ⋙ CanonicalTensor.pushforward (relativeSquare f b)

/-- The comparison of ordinary composites, lifted by the actual homotopy functors. -/
def scalarHomotopyComparison (f : X ⟶ Y) (b : Y ⟶ S) :
    scalarCompositeSource f b ⟶
      (relativeRestriction f b).mapHomotopyCategory (up ℤ) ⋙
        modulePushforwardToDerived.{u} (relativePushforwardHom (relativeSquare f b)) :=
  Functor.whiskerRight
    ((Functor.mapHomotopyCategoryCompIso (scalarPushforwardIso f b) (up ℤ)).hom ≫
      (Functor.mapHomotopyCategoryCompIso
        (Iso.refl (relativeRestriction f b ⋙
          modulePushforward.{u} (relativePushforwardHom (relativeSquare f b))))
        (up ℤ)).inv)
    (moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite b.toLRSHom.toShHom))

-- The exact-restriction localization comparison needs the same coefficient normalization.
set_option maxHeartbeats 600000 in
/-- The relative comparison unit: ordinary composite comparison, relative
right-derivation unit, and the exact-restriction localization comparison. -/
def scalarRelativeUnit (f : X ⟶ Y) (b : Y ⟶ S) :
    scalarCompositeSource f b ⟶
      moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) ⋙
        scalarCompositeTarget f b :=
  scalarHomotopyComparison f b ≫
    Functor.whiskerLeft ((relativeRestriction f b).mapHomotopyCategory (up ℤ))
      ((modulePushforwardToDerived.{u} (Cohomology.coefficientHom
        (relativeSquare f b))).totalRightDerivedUnit
        (moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite
          (f ≫ b).toLRSHom.toShHom))
        (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite (f ≫ b).toLRSHom.toShHom))) ≫
    Functor.whiskerRight (relativeRestrictionLocalizationIso f b).inv
      (CanonicalTensor.pushforward (relativeSquare f b))

/-- Native composite direct image to relative direct image, derived from the
explicit ordinary comparison and the established native universal property. -/
def scalarCompositeRelativeComparison (f : X ⟶ Y) (b : Y ⟶ S) :
    scalarCompositeDerived f b ⟶ scalarCompositeTarget f b :=
  Functor.rightDerivedDesc _ (scalarNativeUnit f b)
    (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) _
    ((scalarCompositeHomotopyIso f b).inv ≫ scalarRelativeUnit f b)

/-- Reverse only the specified composition comparison, then apply the native
right-derived comparison. This uses D1 solely for a unique inverse morphism. -/
def scalarDerivedCompositionComparison (f : X ⟶ Y) (b : Y ⟶ S) :
    CanonicalTensor.pushforward (identitySquare f) ⋙
        CanonicalTensor.pushforward (scalarSquare b) ⟶ scalarCompositeTarget f b :=
  letI := scalarCompositeComparison_isIso f b
  inv (scalarCompositeComparison f b) ≫ scalarCompositeRelativeComparison f b

/-- Recover the native comparison after composing with the specified forward map. -/
theorem scalarDerivedCompositionComparison_comp (f : X ⟶ Y) (b : Y ⟶ S) :
    scalarCompositeComparison f b ≫ scalarDerivedCompositionComparison f b =
      scalarCompositeRelativeComparison f b := by
  letI := scalarCompositeComparison_isIso f b
  simp [scalarDerivedCompositionComparison]

/-- The unit computation characterizes the comparison and its scalar restriction. -/
theorem scalarDerivedCompositionComparison_unit (f : X ⟶ Y) (b : Y ⟶ S) :
    scalarCompositeUnit f b ≫ Functor.whiskerLeft
      (moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
      (scalarDerivedCompositionComparison f b) = scalarRelativeUnit f b := by
  have hc : scalarNativeUnit f b ≫ Functor.whiskerLeft
      (moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
      (scalarCompositeComparison f b) =
      (scalarCompositeHomotopyIso f b).inv ≫ scalarCompositeUnit f b :=
    Functor.rightDerived_fac _ _ _ _ _
  have hr : scalarNativeUnit f b ≫ Functor.whiskerLeft
      (moduleLocalization.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
      (scalarCompositeRelativeComparison f b) =
      (scalarCompositeHomotopyIso f b).inv ≫ scalarRelativeUnit f b :=
    Functor.rightDerived_fac _ _ _ _ _
  apply (cancel_epi (scalarCompositeHomotopyIso f b).inv).mp
  rw [← Category.assoc, ← hc, Category.assoc, ← Functor.whiskerLeft_comp,
    scalarDerivedCompositionComparison_comp, hr]


/-- Ordinary inverse-image tensor of complexes, with the base scalar restriction
retained in the target category. -/
abbrev relativeTensorComplex (f : X ⟶ Y) (b : Y ⟶ S)
    (K : CochainComplex Y.toRingedSpace.Modules ℤ)
    (L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ) :=
  ((relativeRestriction f b).mapHomologicalComplex (up ℤ)).obj
    ((((inverseImageModules f).mapHomologicalComplex (up ℤ)).obj K) ⊗ L)

/-- Derived tensor to the relative direct image of the ordinary inverse-image
tensor. Every intermediate category is displayed by its actual functor. -/
def relativeComplexComparison (f : X ⟶ Y) (b : Y ⟶ S)
    (K : CochainComplex Y.toRingedSpace.Modules ℤ)
    (L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ) :=
  scalarRestrictedComplexComparison f b
      (((identityCoefficients Y).mapHomologicalComplex (up ℤ)).obj K) L ≫
    (CanonicalTensor.pushforward (scalarSquare b)).map
      ((CanonicalTensor.pushforward (identitySquare f)).map
        (DerivedCategory.Q.map
          (identityPullbackComplexComparison f K ⊗ₘ 𝟙 L))) ≫
    (scalarDerivedCompositionComparison f b).app
      (DerivedCategory.Q.obj
        ((((inverseImageModules f).mapHomologicalComplex (up ℤ)).obj K) ⊗ L)) ≫
    (CanonicalTensor.pushforward (relativeSquare f b)).map
      ((relativeRestrictionComplexLocalizationIso f b).hom.app
        ((((inverseImageModules f).mapHomologicalComplex (up ℤ)).obj K) ⊗ L))

/-- The target of the ordinary-complex comparison is literally the cochain-level
total right-derived value of the relative filtered pushforward. -/
theorem relativeComplexComparison_target (f : X ⟶ Y) (b : Y ⟶ S)
    (K : CochainComplex Y.toRingedSpace.Modules ℤ)
    (L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ) :
    (CanonicalTensor.pushforward (relativeSquare f b)).obj
        (((relativeRestriction f b).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q).obj
          (((inverseImageModules f).mapHomologicalComplex (up ℤ)).obj K ⊗ L)) =
      (Functor.RightDerived.Homotopy.cochainFunctor
        (RelativeFilteredPushforward.pushforward f b)).obj
        (relativeTensorComplex f b K L) := rfl

/-- The input module in degree `k`, extended from nonnegative degrees.
In particular this keeps the sign convention `G[-k]`. -/
abbrev extendedSingle (G : Y.toRingedSpace.Modules) (k : ℕ) :=
  ((HomologicalComplex.single Y.toRingedSpace.Modules (up ℕ) k).obj G).extend embeddingUpNat

/-- The actual complex-target comparison uses extension/change-of-coefficients,
single-complex functoriality, and extension/tensor, in that order. -/
def inverseImageTensorTargetIso (f : X ⟶ Y) (b : Y ⟶ S)
    (G : Y.toRingedSpace.Modules) (k : ℕ) :
    relativeTensorComplex f b (extendedSingle G k) (extendedDeRhamComplex f) ≅
      (inverseImageTensorComplex f b G k).extend embeddingUpNat :=
  ((relativeRestriction f b).mapHomologicalComplex (up ℤ)).mapIso
    ((MonoidalCategory.tensorIso
      (embeddingUpNat.mapAppIso (inverseImageModules f)
        ((HomologicalComplex.single Y.toRingedSpace.Modules (up ℕ) k).obj G) ≪≫
        (embeddingUpNat.extendFunctor _).mapIso
          ((HomologicalComplex.singleMapHomologicalComplex
            (inverseImageModules f) (up ℕ) k).app G))
      (Iso.refl (extendedDeRhamComplex f))) ≪≫
      embeddingUpNat.extendTensorIso
        ((HomologicalComplex.single
          (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) (up ℕ) k).obj
          ((inverseImageModules f).obj G))
        (RingedSpace.DeRham.complex f.toLRSHom.toShHom)) ≪≫
    embeddingUpNat.mapAppIso (relativeRestriction f b)
      (HomologicalComplex.tensorObj
        ((HomologicalComplex.single
          (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) (up ℕ) k).obj
          ((inverseImageModules f).obj G))
        (RingedSpace.DeRham.complex f.toLRSHom.toShHom))

/-- The specified projection comparison with literal relative inverse-image tensor
endpoint, for an arbitrary base module. -/
def inverseImageComparison (f : X ⟶ Y) (b : Y ⟶ S)
    (G : Y.toRingedSpace.Modules) (k : ℕ) :=
  relativeComplexComparison f b (extendedSingle G k) (extendedDeRhamComplex f) ≫
    (CanonicalTensor.pushforward (relativeSquare f b)).map
      (DerivedCategory.Q.map (inverseImageTensorTargetIso f b G k).hom)

/-- The inverse-image endpoint is attached by the specified complex comparison. -/
theorem inverseImageComparison_eq (f : X ⟶ Y) (b : Y ⟶ S)
    (G : Y.toRingedSpace.Modules) (k : ℕ) :
    inverseImageComparison f b G k =
      relativeComplexComparison f b (extendedSingle G k) (extendedDeRhamComplex f) ≫
        (CanonicalTensor.pushforward (relativeSquare f b)).map
          (DerivedCategory.Q.map (inverseImageTensorTargetIso f b G k).hom) := rfl

/-- The literal endpoint for base forms is the one owned by the graded comparison. -/
theorem inverseImageTensorComplex_graded (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    inverseImageTensorComplex f b (RingedSpace.DeRham.form b.toLRSHom.toShHom k) k =
      RelativeGradedComparison.inverseImageRelativeTensorComplex f b k := rfl

/-- Smooth de Rham complexes are locally bounded as complexes over the
inverse-image coefficient ring; global quasi-compactness of `X` is unnecessary. -/
theorem deRham_locallyBounded (f : X ⟶ Y) (hf : Smooth f) :
    RingedSpace.CochainComplex.IsLocallyBoundedAbove
        (X := coefficientRingedSpace f) (extendedDeRhamComplex f) ∧
      RingedSpace.CochainComplex.IsLocallyBoundedBelow
        (X := coefficientRingedSpace f) (extendedDeRhamComplex f) := by
  sorry

/-- Flatness is relative to `Y`, with the top-module structure retained. -/
theorem deRham_form_flatOver (f : X ⟶ Y) (hf : Smooth f) (n : ℕ) :
    SheafOfModules.IsFlatOver
      (RingedSpace.DeRham.form f.toLRSHom.toShHom n) f.toLRSHom.toShHom := by
  letI := hf
  simpa only [Kunneth.operatorForm,
    Hom.FiniteOrderDifferentialOperatorCat.underlying_ofQCoh] using
      Kunneth.operatorForm_isFlatOver f n

/-- The actual coefficient-module term is flat over `f⁻¹𝒪_Y`.
This is the flatness certificate consumed by ordinary tensor computation. -/
theorem deRham_term_flat (f : X ⟶ Y) (hf : Smooth f) (n : ℕ) :
    SheafOfModules.RingedSite.IsFlat.{u, u, u}
      (J := Opens.grothendieckTopology X)
      (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom)
      ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).X n) := by
  letI : SheafOfModules.IsFlat (X := coefficientRingedSpace f)
      ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).X n) :=
    deRham_form_flatOver f hf n
  exact SheafOfModules.IsFlat.ringedSite
    (X := coefficientRingedSpace f)
    ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).X n)

/-- Quasicoherence concerns the top `𝒪_X`-module in each degree, not an
incorrect `𝒪_X`-linear structure on the de Rham differential. -/
theorem deRham_form_quasicoherent (f : X ⟶ Y) (n : ℕ) :
    (RingedSpace.DeRham.form f.toLRSHom.toShHom n).IsQuasicoherent :=
  Kunneth.formIsQuasicoherent f n

/-- The specified projection/counit/presentation composite is invertible for
quasicoherent base modules and a smooth quasi-compact quasi-separated morphism.
All geometric assumptions occur explicitly in the resulting type. -/
theorem inverseImageComparison_isIso (f : X ⟶ Y) (b : Y ⟶ S)
    (G : Y.toRingedSpace.Modules) (k : ℕ)
    (hf : Smooth f) (hqc : QuasiCompact f) (hqs : QuasiSeparated f)
    (hG : G.IsQuasicoherent) : IsIso (inverseImageComparison f b G k) := by
  sorry

/-- D1: only the unique inverse of the displayed canonical map is used. -/
def inverseImageIso (f : X ⟶ Y) (b : Y ⟶ S)
    (G : Y.toRingedSpace.Modules) (k : ℕ)
    (hf : Smooth f) (hqc : QuasiCompact f) (hqs : QuasiSeparated f)
    (hG : G.IsQuasicoherent) :=
  letI := inverseImageComparison_isIso f b G k hf hqc hqs hG
  asIso (inverseImageComparison f b G k)

@[simp]
theorem inverseImageIso_hom (f : X ⟶ Y) (b : Y ⟶ S)
    (G : Y.toRingedSpace.Modules) (k : ℕ)
    (hf : Smooth f) (hqc : QuasiCompact f) (hqs : QuasiSeparated f)
    (hG : G.IsQuasicoherent) :
    (inverseImageIso f b G k hf hqc hqs hG).hom = inverseImageComparison f b G k := rfl


/-- The identity-coefficient presentation change preserves every local section. -/
@[simp]
theorem identityCoefficientPushforwardIso_hom_app (f : X ⟶ Y)
    (N : RingedSpace.DeRham.Modules f.toLRSHom.toShHom)
    (U : (TopologicalSpace.Opens Y)ᵒᵖ)
    (x : N.val.obj ((TopologicalSpace.Opens.map f.toLRSHom.toShHom.hom.base).op.obj U)) :
    ((identityCoefficientPushforwardIso f).hom.app N).val.app U x = x := rfl

/-- The scalar-restriction composition comparison preserves every local section. -/
@[simp]
theorem scalarPushforwardIso_hom_app (f : X ⟶ Y) (b : Y ⟶ S)
    (N : RingedSpace.DeRham.Modules f.toLRSHom.toShHom)
    (U : (TopologicalSpace.Opens Y)ᵒᵖ)
    (x : N.val.obj ((TopologicalSpace.Opens.map f.toLRSHom.toShHom.hom.base).op.obj U)) :
    ((scalarPushforwardIso f b).hom.app N).val.app U x = x := rfl

/-- Computation of the full relative comparison. The first arrow has the
projection/counit formula `comparison_eq`; the last arrow is exact restriction. -/
theorem relativeComplexComparison_eq (f : X ⟶ Y) (b : Y ⟶ S)
    (K : CochainComplex Y.toRingedSpace.Modules ℤ)
    (L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ) :
    relativeComplexComparison f b K L =
      (CanonicalTensor.pushforward (scalarSquare b)).map
        (complexComparison (identitySquare f)
          (((identityCoefficients Y).mapHomologicalComplex (up ℤ)).obj K) L) ≫
      (CanonicalTensor.pushforward (scalarSquare b)).map
        ((CanonicalTensor.pushforward (identitySquare f)).map
          (DerivedCategory.Q.map
            (identityPullbackComplexComparison f K ⊗ₘ 𝟙 L))) ≫
      (scalarDerivedCompositionComparison f b).app
        (DerivedCategory.Q.obj
          ((((inverseImageModules f).mapHomologicalComplex (up ℤ)).obj K) ⊗ L)) ≫
      (CanonicalTensor.pushforward (relativeSquare f b)).map
        ((relativeRestrictionComplexLocalizationIso f b).hom.app
          ((((inverseImageModules f).mapHomologicalComplex (up ℤ)).obj K) ⊗ L)) := rfl


/-- Base differential forms specialize the general quasicoherent-module formula.
The endpoint is definitionally the integer extension of
`RelativeGradedComparison.inverseImageRelativeTensorComplex`. -/
def formInverseImageIso (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ)
    (hf : Smooth f) (hqc : QuasiCompact f) (hqs : QuasiSeparated f) :=
  inverseImageIso f b (RingedSpace.DeRham.form b.toLRSHom.toShHom k) k hf hqc hqs
    (deRham_form_quasicoherent b k)

@[simp]
theorem formInverseImageIso_hom (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ)
    (hf : Smooth f) (hqc : QuasiCompact f) (hqs : QuasiSeparated f) :
    (formInverseImageIso f b k hf hqc hqs).hom =
      inverseImageComparison f b (RingedSpace.DeRham.form b.toLRSHom.toShHom k) k := rfl

/-- Localization of the identity-coefficient single presentation, with its
natural degree converted to the negative cohomological shift. -/
def pageOneCoefficientIso (G : Y.toRingedSpace.Modules) (k : ℕ) :
    (moduleLocalization.{u}
      (RingedSpace.DeRham.coefficientSite (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom)).obj
      ((HomotopyCategory.quotient _ (up ℤ)).obj
        (((identityCoefficients Y).mapHomologicalComplex (up ℤ)).obj
          (extendedSingle G k))) ≅
      ((DerivedCategory.singleFunctor
        (RingedSpace.DeRham.Modules (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom) 0).obj
          (identityModule G))⟦-(k : ℤ)⟧ :=
  (DerivedCategory.quotientCompQhIso
    (RingedSpace.DeRham.Modules (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom)).app
      (((identityCoefficients Y).mapHomologicalComplex (up ℤ)).obj
        (extendedSingle G k)) ≪≫
    DerivedCategory.Q.mapIso
      (((identityCoefficients Y).mapHomologicalComplex (up ℤ)).mapIso
          (HomologicalComplex.extendSingleIso embeddingUpNat G k (k : ℤ) rfl) ≪≫
        (HomologicalComplex.singleMapHomologicalComplex
          (identityCoefficients Y) (up ℤ) (k : ℤ)).app G) ≪≫
    ((DerivedCategory.singleFunctors _).shiftIso (-(k : ℤ)) (k : ℤ) 0
      (by simp)).symm.app (identityModule G)

/-- The source of the specified form comparison is the negative shift of the
unshifted derived projection-formula term. Only canonical single, tensor and
direct-image shift comparisons are used; no geometric assumptions are needed. -/
def pageOneSourceIso (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :=
  let G := RingedSpace.DeRham.form b.toLRSHom.toShHom k
  let K := (DerivedCategory.singleFunctor
    (RingedSpace.DeRham.Modules (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom) 0).obj
      (identityModule G)
  let E := (CanonicalTensor.pushforward (identitySquare f)).obj
    (DerivedPushforward.derivedComplex f)
  letI := CanonicalTensor.pushforwardCommShift (scalarSquare b)
  (CanonicalTensor.pushforward (scalarSquare b)).mapIso
    ((CanonicalTensor.tensor (𝟙 Y : Y ⟶ Y)).mapIso
        (Iso.prod (pageOneCoefficientIso G k) (Iso.refl E)) ≪≫
      CanonicalTensor.shiftFirst (𝟙 Y : Y ⟶ Y) K E (-(k : ℤ))) ≪≫
    ((CanonicalTensor.pushforward (scalarSquare b)).commShiftIso (-(k : ℤ))).app
      ((CanonicalTensor.tensor (𝟙 Y : Y ⟶ Y)).obj (K, E))

/-- Compatibility interface for the first-page consumer: undo the canonical
source shift presentation, then apply the specified inverse-image comparison. -/
def relativePageOneDerivedIso (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ)
    (hf : Smooth f) (hqc : QuasiCompact f) (hqs : QuasiSeparated f) :=
  (pageOneSourceIso f b k).symm ≪≫ formInverseImageIso f b k hf hqc hqs

/-- The inverse retains the specified projection comparison and source shift
as its two factors, as required by the first-page computation. -/
@[simp]
theorem relativePageOneDerivedIso_inv (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ)
    (hf : Smooth f) (hqc : QuasiCompact f) (hqs : QuasiSeparated f) :
    (relativePageOneDerivedIso f b k hf hqc hqs).inv =
      (formInverseImageIso f b k hf hqc hqs).inv ≫
        (pageOneSourceIso f b k).hom := rfl

/-! The complete lower-layer comparison.  Its source is the shifted derived
tensor `D_p[-p]`; the target is definitionally the cochain-level total
right-derived value on the literal inverse-image tensor complex. -/

section PageOneCompositeComparison

variable (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ)
variable [hPush : Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{u}
    (DerivedPushforward.pushforwardHom f))
  (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))]
variable [hRestr : Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{u} (scalarRestrictionHom b))
  (ModuleQis.{u} (RingedSpace.DeRham.coefficientSite (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom))]
variable [hTensor : @Has
  (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom)) _ _
  (RingedSite.Hom.moduleCat_hasDerivedCategory
    (RingedSpace.DeRham.coefficientSite (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom))
  _ _ _ _ _ _ _]

/-- The canonical presentation map from a tensor with the first factor
shifted to the ordinary single-complex presentation. -/
def pageOneShiftedSourceIso :=
  let K := pageOneFormDerived b p
  let E := (@modulePushforwardDerived.{u}
    _ _ (DerivedPushforward.pushforwardHom f)
    inferInstance inferInstance hPush).obj (DerivedPushforward.derivedComplex f)
  letI := CanonicalTensor.pushforwardCommShift (scalarSquare b)
  (CanonicalTensor.pushforward (scalarSquare b)).mapIso
      (CanonicalTensor.shiftFirst (𝟙 Y : Y ⟶ Y) K E (-(p : ℤ))) ≪≫
    ((CanonicalTensor.pushforward (scalarSquare b)).commShiftIso (-(p : ℤ))).app
      ((CanonicalTensor.tensor (𝟙 Y : Y ⟶ Y)).obj (K, E)) ≪≫
    (pageOneSourceIso f b p).symm

/-- From the shifted projection-formula tensor to the literal inverse-image
complex, using the ordinary composite and the specified right-derived units. -/
def pageOneDerivedComparison :
    (pageOneDerivedTensor f b p)⟦-(p : ℤ)⟧ ⟶ pageOneInverseImageTarget f b p :=
  (pageOneNegativeShiftIso f b p).hom ≫
    (pageOneShiftedSourceIso f b p).hom ≫
    inverseImageComparison f b (RingedSpace.DeRham.form b.toLRSHom.toShHom p) p

/-- The comparison is the displayed shift, presentation, and complex factors
in exactly the order used by `scalarRestrictedComplexComparison`. -/
theorem pageOneDerivedComparison_eq :
    pageOneDerivedComparison f b p =
      (pageOneNegativeShiftIso f b p).hom ≫
        (pageOneShiftedSourceIso f b p).hom ≫
        relativeComplexComparison f b
          (extendedSingle (RingedSpace.DeRham.form b.toLRSHom.toShHom p) p)
          (extendedDeRhamComplex f) ≫
        (CanonicalTensor.pushforward (relativeSquare f b)).map
          (DerivedCategory.Q.map
            (inverseImageTensorTargetIso f b
              (RingedSpace.DeRham.form b.toLRSHom.toShHom p) p).hom) := by
  rfl

include hPush hRestr hTensor in
/-- The complete first-page comparison is invertible under the geometric
assumptions used for the de Rham projection formula.  The three displayed
factors are isomorphisms: the canonical negative shift, the presentation
change, and the inverse-image tensor comparison. -/
theorem pageOneDerivedComparison_isIso
    (hf : Smooth f) (hqc : QuasiCompact f) (hqs : QuasiSeparated f) :
    IsIso (pageOneDerivedComparison f b p) := by
  letI := inverseImageComparison_isIso f b
    (RingedSpace.DeRham.form b.toLRSHom.toShHom p) p hf hqc hqs
    (deRham_form_quasicoherent b p)
  dsimp [pageOneDerivedComparison]
  infer_instance

include hPush hRestr hTensor in
/-- The specified `asIso` of the complete first-page comparison. -/
def pageOneDerivedComparisonIso
    (hf : Smooth f) (hqc : QuasiCompact f) (hqs : QuasiSeparated f) :
    (pageOneDerivedTensor f b p)⟦-(p : ℤ)⟧ ≅ pageOneInverseImageTarget f b p :=
  letI := pageOneDerivedComparison_isIso f b p hf hqc hqs
  asIso (pageOneDerivedComparison f b p)

include hPush hRestr hTensor in
@[simp]
theorem pageOneDerivedComparisonIso_hom
    (hf : Smooth f) (hqc : QuasiCompact f) (hqs : QuasiSeparated f) :
    (pageOneDerivedComparisonIso f b p hf hqc hqs).hom =
      pageOneDerivedComparison f b p := rfl

include hPush hRestr hTensor in
/-- The native right-derived unit compatibility used by the comparison.
The existence certificates are propositions, so the canonical units use the
same specified certificates by proof irrelevance. -/
theorem pageOneDerivedComparison_unit :
    scalarCompositeUnit f b ≫
        Functor.whiskerLeft
          (moduleLocalization.{u}
            (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
          (scalarDerivedCompositionComparison f b) =
      scalarRelativeUnit f b :=
  scalarDerivedCompositionComparison_unit f b

end PageOneCompositeComparison

end Presentations

end AlgebraicGeometry.Scheme.DeRham.RelativeProjectionFormula
