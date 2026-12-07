module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PullbackSmallSource
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.PresentationComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.PullbackComparisonBasic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.LocalComparison
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Limits
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Composition
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Extension of modules from the Zariski site to the small étale site -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct ChangeOfRings
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction
variable {S : Scheme.{u}}

/-- The actual underived direct image, retaining the canonical module restriction. -/
def ordinary (U : Over S) :
    (ofOver U).Modules ⥤ U.left.toRingedSpace.Modules :=
  Modules.restrictToScheme U ⋙ Scheme.Modules.toRingedSpace U.left

/-- The actual full étale-to-open ringed-site morphism; its source object universe is large
but its base starts at the original small open site. -/
def epsilon (U : Over S) :=
  RingedSite.Hom.comp (schemeEtaleRingedHom U) (smallEtaleToOpensRingedHom U.left)

/-- Continuity is retained from the stored ringed-site morphism. -/
def epsilon_isContinuous (U : Over S) :
    (epsilon U).base.IsContinuous
      (Opens.grothendieckTopology U.left) (smallEtaleTopology (ofOver U)) :=
  RingedSite.Hom.base_isContinuous (epsilon U)

/-- The underlying presheaf pushforward has an actual left adjoint by the small-source
free represented construction, retaining the original coefficient universe. -/
def epsilonPresheaf_isRightAdjoint (U : Over S) :
    (PresheafOfModules.pushforward.{u} (epsilon U).structureSheafMap.hom).IsRightAdjoint :=
  PresheafOfModules.SmallSourcePullback.isRightAdjoint (epsilon U).structureSheafMap.hom

/-- The sheaf inverse image is the actual presheaf pullback followed by sheafification. -/
def epsilonPullback (U : Over S) :
    RingedSite.ModuleCat.{u}
        (RingedSite.ofRingSheaf (Opens.grothendieckTopology U.left)
          ⟨Scheme.Site.structurePresheaf (U.left.restrictFunctor ⋙ Over.forget U.left),
            opensStructurePresheaf_isSheaf U.left⟩) ⥤ (ofOver U).Modules :=
  SheafOfModules.forget _ ⋙
    @PresheafOfModules.pullback.{u} _ _ _ _ _ _ _
      (epsilon U).structureSheafMap.hom (epsilonPresheaf_isRightAdjoint U) ⋙
    @PresheafOfModules.sheafification _ _ _ _ _
      (𝟙 (structureSheaf (ofOver U)).obj)
      (Presheaf.isLocallyInjective_of_injective _ _ (fun _ ↦ Function.injective_id))
      (Presheaf.isLocallySurjective_of_surjective _ _ (fun _ ↦ Function.surjective_id))
      inferInstance inferInstance

/-- The adjunction stores the native free presentation/sheafification Hom maps. -/
def epsilonAdjunction (U : Over S) :
    epsilonPullback U ⊣ (epsilon U).modulePushforward.{u} :=
  @SheafOfModules.PullbackConstruction.adjunction.{u} _ _ _ _ _ _ _ _ _
    (epsilon_isContinuous U) (epsilon U).structureSheafMap
    (epsilonPresheaf_isRightAdjoint U) inferInstance inferInstance

/-- Source modules with the open-subscheme coefficient presentation used by epsilon. -/
abbrev epsilonSource (U : Over S) :=
  SheafOfModules.{u}
    (⟨Scheme.Site.structurePresheaf (U.left.restrictFunctor ⋙ Over.forget U.left),
      opensStructurePresheaf_isSheaf U.left⟩ : Sheaf _ RingCat.{u})

/-- The source-section generator in the actual sheaf inverse image. -/
def epsilonGenerator (U : Over S) (M : epsilonSource U) (V : U.left.Opens)
    (m : M.val.obj (Opposite.op V)) :
    ((epsilonPullback U).obj M).val.obj (Opposite.op ((epsilon U).base.obj V)) :=
  ((((epsilonAdjunction U).unit.app M).val.app (Opposite.op V)).hom m)

set_option backward.isDefEq.respectTransparency false in
/-- The actual unit first inserts the free-presentation generator and then sheafifies it.
This formula applies to arbitrary source modules, without a freeness hypothesis. -/
theorem epsilonGenerator_eq_sheafify (U : Over S) (M : epsilonSource U)
    (V : U.left.Opens) (m : M.val.obj (Opposite.op V)) :
    epsilonGenerator U M V m =
      ((CategoryTheory.toSheafify (smallEtaleTopology (ofOver U))
        ((@PresheafOfModules.pullback.{u} _ _ _ _ _ _ _
          (epsilon U).structureSheafMap.hom (epsilonPresheaf_isRightAdjoint U)).obj
            M.val).presheaf).app (Opposite.op ((epsilon U).base.obj V))).hom
        ((((@PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _ _ _ _
          (epsilon U).structureSheafMap.hom (epsilonPresheaf_isRightAdjoint U)).unit.app
            M.val).app (Opposite.op V)).hom m) := by
  rfl

/-- The specified unit is semilinear for the actual epsilon coefficient map. -/
theorem epsilonGenerator_smul (U : Over S) (M : epsilonSource U) (V : U.left.Opens)
    (r : (Scheme.Site.structurePresheaf
      (U.left.restrictFunctor ⋙ Over.forget U.left)).obj (Opposite.op V))
    (m : M.val.obj (Opposite.op V)) :
    epsilonGenerator U M V (r • m) =
      (show (structureSheaf (ofOver U)).obj.obj
        (Opposite.op ((epsilon U).base.obj V)) from
          ((epsilon U).structureSheafMap.hom.app (Opposite.op V)).hom r) •
        epsilonGenerator U M V m :=
  ((((epsilonAdjunction U).unit.app M).val.app (Opposite.op V)).hom.map_smul r m)

/-- Generators commute with restriction along source opens. -/
theorem epsilonGenerator_restrict (U : Over S) (M : epsilonSource U)
    {V W : U.left.Opens} (i : W ⟶ V) (m : M.val.obj (Opposite.op V)) :
    epsilonGenerator U M W ((M.val.map i.op).hom m) =
      ((((epsilonPullback U).obj M).val.map ((epsilon U).base.map i).op).hom
        (epsilonGenerator U M V m)) := by
  exact PresheafOfModules.naturality_apply
    ((epsilonAdjunction U).unit.app M).val i.op m

set_option backward.isDefEq.respectTransparency false in
/-- The actual counit evaluates a generator of the actual pushforward at its original
section. The formula is the right triangle identity, with no QCoh or free-module assumption. -/
theorem epsilonCounit_generator (U : Over S) (M : (ofOver U).Modules)
    (V : U.left.Opens)
    (m : ((epsilon U).modulePushforward.obj M).val.obj (Opposite.op V)) :
    ((((epsilonAdjunction U).counit.app M).val.app
      (Opposite.op ((epsilon U).base.obj V))).hom
        (epsilonGenerator U ((epsilon U).modulePushforward.obj M) V m)) = m := by
  exact congrArg (fun f ↦ (f.val.app (Opposite.op V)).hom m)
    ((epsilonAdjunction U).right_triangle_components M)

section EpsilonTensor

open scoped TensorProduct ChangeOfRings

/-- Global functions on the source open-subscheme chart. -/
abbrev epsilonOpenRing (U : Over S) (V : U.left.Opens) :=
  (Scheme.Site.structurePresheaf
    (U.left.restrictFunctor ⋙ Over.forget U.left)).obj (Opposite.op V)

local instance epsilonOpenRing_commRing (U : Over S) (V : U.left.Opens) :
    CommRing (epsilonOpenRing U V) :=
  inferInstanceAs (CommRing
    Γ((U.left.restrictFunctor ⋙ Over.forget U.left).obj V, ⊤))

local instance epsilonChartRing_commRing (U : Over S) (T : smallEtaleSite (ofOver U)) :
    CommRing ((structureSheaf (ofOver U)).obj.obj (Opposite.op T)) :=
  inferInstanceAs (CommRing Γ(T.left.left, ⊤))

/-- The coefficient map to a refining chart is the actual epsilon map followed by restriction. -/
def epsilonSectionRingMap (U : Over S) (V : U.left.Opens)
    (T : smallEtaleSite (ofOver U)) (j : T ⟶ (epsilon U).base.obj V) :
    epsilonOpenRing U V →+* (structureSheaf (ofOver U)).obj.obj (Opposite.op T) :=
  (((structureSheaf (ofOver U)).obj.map j.op).hom).comp
    (((epsilon U).structureSheafMap.hom.app (Opposite.op V)).hom)

/-- Restrict the actual unit generator to any chart over the source open. -/
def epsilonGeneratorAt (U : Over S) (M : epsilonSource U) (V : U.left.Opens)
    (T : smallEtaleSite (ofOver U)) (j : T ⟶ (epsilon U).base.obj V)
    (m : M.val.obj (Opposite.op V)) : ((epsilonPullback U).obj M).val.obj (Opposite.op T) :=
  (((epsilonPullback U).obj M).val.map j.op).hom (epsilonGenerator U M V m)

set_option backward.isDefEq.respectTransparency false in
/-- The unit generator is linear after restriction along the specified coefficient map. -/
def epsilonGeneratorAtLinear (U : Over S) (M : epsilonSource U) (V : U.left.Opens)
    (T : smallEtaleSite (ofOver U)) (j : T ⟶ (epsilon U).base.obj V) :
    M.val.obj (Opposite.op V) ⟶
      (ModuleCat.restrictScalars (epsilonSectionRingMap U V T j)).obj
        (((epsilonPullback U).obj M).val.obj (Opposite.op T)) :=
  ModuleCat.ofHom (Y :=
    (ModuleCat.restrictScalars (epsilonSectionRingMap U V T j)).obj
      (((epsilonPullback U).obj M).val.obj (Opposite.op T)))
    { toFun := epsilonGeneratorAt U M V T j
      map_add' := by
        intro x y
        simp only [epsilonGeneratorAt, epsilonGenerator, map_add]
      map_smul' := by
        intro r m
        simp only [epsilonGeneratorAt, epsilonGenerator_smul, map_smul]
        rfl }

set_option backward.isDefEq.respectTransparency false in
/-- The canonical local scalar-extension map into the actual sheaf inverse image.
Its source is Γ(T, 𝒪) tensor over Γ(V, 𝒪) with M(V); no freeness is assumed. -/
def epsilonTensorComparison (U : Over S) (M : epsilonSource U) (V : U.left.Opens)
    (T : smallEtaleSite (ofOver U)) (j : T ⟶ (epsilon U).base.obj V) :
    (ModuleCat.extendScalars (epsilonSectionRingMap U V T j)).obj
      (M.val.obj (Opposite.op V)) ⟶
        ((epsilonPullback U).obj M).val.obj (Opposite.op T) :=
  ((ModuleCat.extendRestrictScalarsAdj (epsilonSectionRingMap U V T j)).homEquiv _ _).symm
    (epsilonGeneratorAtLinear U M V T j)

set_option backward.isDefEq.respectTransparency false in
/-- On a tensor with coefficient one, the local comparison is the restricted actual unit. -/
theorem epsilonTensorComparison_one_tmul (U : Over S) (M : epsilonSource U)
    (V : U.left.Opens) (T : smallEtaleSite (ofOver U))
    (j : T ⟶ (epsilon U).base.obj V) (m : M.val.obj (Opposite.op V)) :
    epsilonTensorComparison U M V T j
      ((1 : (structureSheaf (ofOver U)).obj.obj (Opposite.op T))
        ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T j] m) =
      epsilonGeneratorAt U M V T j m := by
  have h := ((ModuleCat.extendRestrictScalarsAdj
    (epsilonSectionRingMap U V T j)).homEquiv _ _).apply_symm_apply
      (epsilonGeneratorAtLinear U M V T j)
  exact congrArg (fun q : M.val.obj (Opposite.op V) ⟶
    (ModuleCat.restrictScalars (epsilonSectionRingMap U V T j)).obj
      (((epsilonPullback U).obj M).val.obj (Opposite.op T)) ↦ q.hom m) h

/-- Further refinement of a chart restricts the same actual unit generator. -/
theorem epsilonGeneratorAt_restrict (U : Over S) (M : epsilonSource U)
    (V : U.left.Opens) (T T' : smallEtaleSite (ofOver U))
    (j : T ⟶ (epsilon U).base.obj V) (f : T' ⟶ T)
    (m : M.val.obj (Opposite.op V)) :
    epsilonGeneratorAt U M V T' (f ≫ j) m =
      (((epsilonPullback U).obj M).val.map f.op).hom
        (epsilonGeneratorAt U M V T j m) := by
  exact ((epsilonPullback U).obj M).val.map_comp_apply j.op f.op _

set_option backward.isDefEq.respectTransparency false in
/-- The counit evaluates a restricted generator by restriction of the original section. -/
theorem epsilonCounit_generatorAt (U : Over S) (M : (ofOver U).Modules)
    (V : U.left.Opens) (T : smallEtaleSite (ofOver U))
    (j : T ⟶ (epsilon U).base.obj V)
    (m : ((epsilon U).modulePushforward.obj M).val.obj (Opposite.op V)) :
    ((((epsilonAdjunction U).counit.app M).val.app (Opposite.op T)).hom
      (epsilonGeneratorAt U ((epsilon U).modulePushforward.obj M) V T j m)) =
        (M.val.map j.op).hom m := by
  exact (PresheafOfModules.naturality_apply
    ((epsilonAdjunction U).counit.app M).val j.op _).trans
      (congrArg (M.val.map j.op).hom (epsilonCounit_generator U M V m))

set_option backward.isDefEq.respectTransparency false in
/-- The local scalar-extension comparison sends a pure tensor to its coefficient
acting on the restricted actual unit generator. -/
theorem epsilonTensorComparison_tmul (U : Over S) (M : epsilonSource U)
    (V : U.left.Opens) (T : smallEtaleSite (ofOver U))
    (j : T ⟶ (epsilon U).base.obj V)
    (a : (structureSheaf (ofOver U)).obj.obj (Opposite.op T))
    (m : M.val.obj (Opposite.op V)) :
    epsilonTensorComparison U M V T j
      (a ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T j] m) =
        a • epsilonGeneratorAt U M V T j m := by
  have h : (a • ((1 : (structureSheaf (ofOver U)).obj.obj (Opposite.op T))
      ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T j] m) :
      (ModuleCat.extendScalars (epsilonSectionRingMap U V T j)).obj
        (M.val.obj (Opposite.op V))) =
      a ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T j] m := by
    rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
  rw [← h, map_smul, epsilonTensorComparison_one_tmul]

set_option backward.isDefEq.respectTransparency false in
/-- Local tensor comparisons commute with further étale refinement on pure tensors. -/
theorem epsilonTensorComparison_restrict_tmul (U : Over S) (M : epsilonSource U)
    (V : U.left.Opens) (T T' : smallEtaleSite (ofOver U))
    (j : T ⟶ (epsilon U).base.obj V) (f : T' ⟶ T)
    (a : (structureSheaf (ofOver U)).obj.obj (Opposite.op T))
    (m : M.val.obj (Opposite.op V)) :
    (((epsilonPullback U).obj M).val.map f.op).hom
      (epsilonTensorComparison U M V T j
        (a ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T j] m)) =
      epsilonTensorComparison U M V T' (f ≫ j)
        ((((structureSheaf (ofOver U)).obj.map f.op).hom a)
          ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T' (f ≫ j)] m) := by
  rw [epsilonTensorComparison_tmul, map_smul, epsilonTensorComparison_tmul,
    epsilonGeneratorAt_restrict]
  rfl

/-- The coefficient maps compose along a refinement. -/
theorem epsilonSectionRingMap_restrict (U : Over S) (V : U.left.Opens)
    (T T' : smallEtaleSite (ofOver U)) (j : T ⟶ (epsilon U).base.obj V)
    (f : T' ⟶ T) :
    epsilonSectionRingMap U V T' (f ≫ j) =
      (((structureSheaf (ofOver U)).obj.map f.op).hom).comp
        (epsilonSectionRingMap U V T j) := by
  ext r
  exact congrArg (fun h ↦ h.hom
    (((epsilon U).structureSheafMap.hom.app (Opposite.op V)).hom r))
    ((structureSheaf (ofOver U)).obj.map_comp j.op f.op)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction on local tensors, constructed by the scalar-extension adjunction
and the actual coefficient restriction; no affine or QCoh hypothesis is needed. -/
def epsilonTensorRestriction (U : Over S) (M : epsilonSource U) (V : U.left.Opens)
    (T T' : smallEtaleSite (ofOver U)) (j : T ⟶ (epsilon U).base.obj V)
    (f : T' ⟶ T) :
    (ModuleCat.extendScalars (epsilonSectionRingMap U V T j)).obj
      (M.val.obj (Opposite.op V)) ⟶
    (ModuleCat.restrictScalars (((structureSheaf (ofOver U)).obj.map f.op).hom)).obj
      ((ModuleCat.extendScalars (epsilonSectionRingMap U V T' (f ≫ j))).obj
        (M.val.obj (Opposite.op V))) :=
  ((ModuleCat.extendRestrictScalarsAdj (epsilonSectionRingMap U V T j)).homEquiv _ _).symm
    ((ModuleCat.extendRestrictScalarsAdj (epsilonSectionRingMap U V T' (f ≫ j))).unit.app _ ≫
      (ModuleCat.restrictScalarsComp'App (epsilonSectionRingMap U V T j)
        (((structureSheaf (ofOver U)).obj.map f.op).hom)
        (epsilonSectionRingMap U V T' (f ≫ j))
        (epsilonSectionRingMap_restrict U V T T' j f) _).hom)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem epsilonTensorRestriction_tmul (U : Over S) (M : epsilonSource U)
    (V : U.left.Opens) (T T' : smallEtaleSite (ofOver U))
    (j : T ⟶ (epsilon U).base.obj V) (f : T' ⟶ T)
    (a : (structureSheaf (ofOver U)).obj.obj (Opposite.op T))
    (m : M.val.obj (Opposite.op V)) :
    epsilonTensorRestriction U M V T T' j f
      (a ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T j] m) =
    (((structureSheaf (ofOver U)).obj.map f.op).hom a)
      ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T' (f ≫ j)] m := by
  change (((structureSheaf (ofOver U)).obj.map f.op).hom a) •
    ((1 : (structureSheaf (ofOver U)).obj.obj (Opposite.op T'))
      ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T' (f ≫ j)] m) = _
  rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction compatibility of the entire comparison morphism. -/
theorem epsilonTensorComparison_restrict (U : Over S) (M : epsilonSource U)
    (V : U.left.Opens) (T T' : smallEtaleSite (ofOver U))
    (j : T ⟶ (epsilon U).base.obj V) (f : T' ⟶ T) :
    epsilonTensorComparison U M V T j ≫ ((epsilonPullback U).obj M).val.map f.op =
      epsilonTensorRestriction U M V T T' j f ≫
        (ModuleCat.restrictScalars (((structureSheaf (ofOver U)).obj.map f.op).hom)).map
          (epsilonTensorComparison U M V T' (f ≫ j)) := by
  apply ModuleCat.hom_ext
  ext t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul a m =>
    change _ = epsilonTensorComparison U M V T' (f ≫ j)
      (epsilonTensorRestriction U M V T T' j f
        (a ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T j] m))
    rw [epsilonTensorRestriction_tmul]
    exact epsilonTensorComparison_restrict_tmul U M V T T' j f a m

set_option backward.isDefEq.respectTransparency false in
/-- The actual counit sends a local pure tensor to the coefficient times the
restriction of its original pushforward section. -/
theorem epsilonCounit_tensorComparison_tmul (U : Over S) (M : (ofOver U).Modules)
    (V : U.left.Opens) (T : smallEtaleSite (ofOver U))
    (j : T ⟶ (epsilon U).base.obj V)
    (a : (structureSheaf (ofOver U)).obj.obj (Opposite.op T))
    (m : ((epsilon U).modulePushforward.obj M).val.obj (Opposite.op V)) :
    ((((epsilonAdjunction U).counit.app M).val.app (Opposite.op T)).hom
      (epsilonTensorComparison U ((epsilon U).modulePushforward.obj M) V T j
        (a ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T j] m))) =
      a • (M.val.map j.op).hom m := by
  rw [epsilonTensorComparison_tmul, map_smul, epsilonCounit_generatorAt]

end EpsilonTensor
/-- The forward map in the open coefficient comparison. -/
def opensCoefficientIsoHom (U : Over S) :
    U.left.ringCatSheaf ⟶
      ⟨Scheme.Site.structurePresheaf (U.left.restrictFunctor ⋙ Over.forget U.left),
        opensStructurePresheaf_isSheaf U.left⟩ :=
  opensStructureToRingCatSheaf U.left

/-- The reverse map in the open coefficient comparison, given by restriction of global
sections. This is an explicit map; only its two inverse laws remain propositional. -/
def opensCoefficientIsoInv (U : Over S) :
    (⟨Scheme.Site.structurePresheaf (U.left.restrictFunctor ⋙ Over.forget U.left),
      opensStructurePresheaf_isSheaf U.left⟩ : Sheaf _ RingCat.{u}) ⟶ U.left.ringCatSheaf :=
  ⟨Functor.whiskerRight (@Scheme.restrictFunctorΓ U.left).hom (forget₂ CommRingCat RingCat)⟩

/-- The open coefficient maps are mutually inverse. -/
theorem opensCoefficientIso_laws (U : Over S) :
    opensCoefficientIsoHom U ≫ opensCoefficientIsoInv U = 𝟙 _ ∧
      opensCoefficientIsoInv U ≫ opensCoefficientIsoHom U = 𝟙 _ := by
  constructor
  · apply Sheaf.hom_ext
    change Functor.whiskerRight (@Scheme.restrictFunctorΓ U.left).inv _ ≫
      Functor.whiskerRight (@Scheme.restrictFunctorΓ U.left).hom _ = 𝟙 _
    rw [← Functor.whiskerRight_comp, Iso.inv_hom_id]
    exact Functor.whiskerRight_id' _
  · apply Sheaf.hom_ext
    change Functor.whiskerRight (@Scheme.restrictFunctorΓ U.left).hom _ ≫
      Functor.whiskerRight (@Scheme.restrictFunctorΓ U.left).inv _ = 𝟙 _
    rw [← Functor.whiskerRight_comp, Iso.hom_inv_id]
    exact Functor.whiskerRight_id' _

/-- The two open coefficient presentations have the native restriction-global-sections maps
in both directions. -/
def opensCoefficientIso (U : Over S) :
    U.left.ringCatSheaf ≅
      ⟨Scheme.Site.structurePresheaf (U.left.restrictFunctor ⋙ Over.forget U.left),
        opensStructurePresheaf_isSheaf U.left⟩ :=
  { hom := opensCoefficientIsoHom U
    inv := opensCoefficientIsoInv U
    hom_inv_id := (opensCoefficientIso_laws U).1
    inv_hom_id := (opensCoefficientIso_laws U).2 }

/-- The forward coefficient comparison is the native open-subscheme section map. -/
@[simp]
theorem opensCoefficientIso_hom_app (U : Over S) (V : U.left.Opens) :
    (opensCoefficientIso U).hom.hom.app (Opposite.op V) =
      (forget₂ CommRingCat RingCat).map
        ((@Scheme.restrictFunctorΓ U.left).inv.app (Opposite.op V)) := rfl

/-- The reverse coefficient comparison is the native restriction of global sections. -/
@[simp]
theorem opensCoefficientIso_inv_app (U : Over S) (V : U.left.Opens) :
    (opensCoefficientIso U).inv.hom.app (Opposite.op V) =
      (forget₂ CommRingCat RingCat).map
        ((@Scheme.restrictFunctorΓ U.left).hom.app (Opposite.op V)) := rfl

/-- The local coefficient round trip fixes each original section. -/
@[simp]
theorem opensCoefficientIso_inv_hom_apply (U : Over S) (V : U.left.Opens)
    (r : U.left.ringCatSheaf.obj.obj (Opposite.op V)) :
    ((opensCoefficientIso U).inv.hom.app (Opposite.op V)).hom
      (((opensCoefficientIso U).hom.hom.app (Opposite.op V)).hom r) = r :=
  congrArg (fun f ↦ (f.hom.app (Opposite.op V)).hom r)
    (opensCoefficientIso U).hom_inv_id

/-- The local coefficient round trip fixes each open-subscheme global section. -/
@[simp]
theorem opensCoefficientIso_hom_inv_apply (U : Over S) (V : U.left.Opens)
    (r : (Scheme.Site.structurePresheaf
      (U.left.restrictFunctor ⋙ Over.forget U.left)).obj (Opposite.op V)) :
    ((opensCoefficientIso U).hom.hom.app (Opposite.op V)).hom
      (((opensCoefficientIso U).inv.hom.app (Opposite.op V)).hom r) = r :=
  congrArg (fun f ↦ (f.hom.app (Opposite.op V)).hom r)
    (opensCoefficientIso U).inv_hom_id

/-- The open-coefficient presentation is an equivalence with actual inverse scalar restriction. -/
def opensModuleEquivalence (U : Over S) :=
  SheafOfModules.ChangeOfRings.restrictScalarsEquivalence (opensCoefficientIso U)

/-- Coefficient transport's unit keeps the underlying section on every open. -/
@[simp]
theorem opensModuleEquivalence_unit_hom_app (U : Over S) (M : U.left.Modules)
    (V : U.left.Opens) (x : M.val.obj (Opposite.op V)) :
    (((opensModuleEquivalence U).unitIso.hom.app M).val.app (Opposite.op V)).hom x = x := rfl

/-- The inverse unit of coefficient transport keeps the same local section. -/
@[simp]
theorem opensModuleEquivalence_unit_inv_app (U : Over S) (M : U.left.Modules)
    (V : U.left.Opens)
    (x : ((opensModuleEquivalence U).inverse.obj
      ((opensModuleEquivalence U).functor.obj M)).val.obj (Opposite.op V)) :
    (((opensModuleEquivalence U).unitIso.inv.app M).val.app (Opposite.op V)).hom x = x := rfl

/-- Coefficient transport's counit keeps the underlying open-subscheme section. -/
@[simp]
theorem opensModuleEquivalence_counit_hom_app (U : Over S)
    (M : SheafOfModules.{u}
      (⟨Scheme.Site.structurePresheaf (U.left.restrictFunctor ⋙ Over.forget U.left),
        opensStructurePresheaf_isSheaf U.left⟩ : Sheaf _ RingCat.{u})) (V : U.left.Opens)
    (x : ((opensModuleEquivalence U).functor.obj
      ((opensModuleEquivalence U).inverse.obj M)).val.obj (Opposite.op V)) :
    (((opensModuleEquivalence U).counitIso.hom.app M).val.app (Opposite.op V)).hom x = x := rfl

/-- The inverse counit of coefficient transport keeps the same local section. -/
@[simp]
theorem opensModuleEquivalence_counit_inv_app (U : Over S)
    (M : SheafOfModules.{u}
      (⟨Scheme.Site.structurePresheaf (U.left.restrictFunctor ⋙ Over.forget U.left),
        opensStructurePresheaf_isSheaf U.left⟩ : Sheaf _ RingCat.{u})) (V : U.left.Opens)
    (x : M.val.obj (Opposite.op V)) :
    (((opensModuleEquivalence U).counitIso.inv.app M).val.app (Opposite.op V)).hom x = x := rfl

/-! ## Source-section generators in the actual sheaf inverse image

These are sections, before any choice of a presentation. They are obtained by the
presheaf pullback generator followed by the actual sheafification unit.
-/

namespace EpsilonSections

/-- The coefficient ringed site on the open scheme used by `epsilon`. -/
abbrev epsilonSource (U : Over S) :=
  RingedSite.ofRingSheaf (Opens.grothendieckTopology U.left)
    ⟨Scheme.Site.structurePresheaf (U.left.restrictFunctor ⋙ Over.forget U.left),
      opensStructurePresheaf_isSheaf U.left⟩

/-- The genuine small-source presheaf generator before sheafification. -/
def presheafGenerator (U : Over S) (M : (epsilonSource U).ModuleCat.{u})
    (V : U.left.Opensᵒᵖ) (m : M.val.obj V) :=
  PresheafOfModules.SmallSourcePullback.generator
    (epsilon U).structureSheafMap.hom M.val V m

/-- Presheaf generators commute with restriction before the sheafification unit is applied. -/
theorem presheafGenerator_map (U : Over S) (M : (epsilonSource U).ModuleCat.{u})
    {V W : U.left.Opensᵒᵖ} (f : V ⟶ W) (m : M.val.obj V) :
    presheafGenerator U M W ((M.val.map f).hom m) =
      (((@PresheafOfModules.pullback.{u} _ _ _ _ _ _ _
        (epsilon U).structureSheafMap.hom
          (epsilonPresheaf_isRightAdjoint U)).obj M.val).map
            ((epsilon U).base.op.map f)).hom (presheafGenerator U M V m) :=
  PresheafOfModules.SmallSourcePullback.generator_map
    (epsilon U).structureSheafMap.hom M.val f m

/-- A source section mapped into the actual inverse-image sheaf. -/
def extensionGenerator (U : Over S)
    (M : (epsilonSource U).ModuleCat.{u}) (V : U.left.Opensᵒᵖ)
    (m : M.val.obj V) :
    ((epsilonPullback U).obj M).val.obj ((epsilon U).base.op.obj V) :=
  ((((epsilonAdjunction U).unit.app M).val.app V).hom m)

/-- The unit applies the actual sheafification unit to the presheaf pullback generator. -/
theorem extensionGenerator_eq_sheafificationUnit (U : Over S)
    (M : (epsilonSource U).ModuleCat.{u}) (V : U.left.Opensᵒᵖ)
    (m : M.val.obj V) :
    extensionGenerator U M V m =
      ((((PresheafOfModules.sheafificationAdjunction.{u}
        (𝟙 (structureSheaf (ofOver U)).obj)).unit.app
          ((@PresheafOfModules.pullback.{u} _ _ _ _ _ _ _
            (epsilon U).structureSheafMap.hom
              (epsilonPresheaf_isRightAdjoint U)).obj M.val)).app
                ((epsilon U).base.op.obj V)).hom
        (PresheafOfModules.SmallSourcePullback.generator
          (epsilon U).structureSheafMap.hom M.val V m)) := by
  rfl

/-- Restricting a source section restricts its inverse-image generator. -/
theorem extensionGenerator_restrict (U : Over S)
    (M : (epsilonSource U).ModuleCat.{u}) {V W : U.left.Opensᵒᵖ}
    (f : V ⟶ W) (m : M.val.obj V) :
    extensionGenerator U M W ((M.val.map f).hom m) =
      ((((epsilonPullback U).obj M).val.map ((epsilon U).base.op.map f)).hom
        (extensionGenerator U M V m)) := by
  exact PresheafOfModules.naturality_apply ((epsilonAdjunction U).unit.app M).val f m

/-- The coefficient of a generator is transported by the actual structure-sheaf map. -/
theorem extensionGenerator_smul (U : Over S)
    (M : (epsilonSource U).ModuleCat.{u}) (V : U.left.Opensᵒᵖ)
    (r : (epsilonSource U).structureSheaf.obj.obj V) (m : M.val.obj V) :
    extensionGenerator U M V (r • m) =
      (show (structureSheaf (ofOver U)).obj.obj ((epsilon U).base.op.obj V) from
        ((epsilon U).structureSheafMap.hom.app V).hom r) •
        extensionGenerator U M V m :=
  (((epsilonAdjunction U).unit.app M).val.app V).hom.map_smul r m

/-- The actual counit sends the generator of a pushed-forward section back to that section. -/
@[simp]
theorem counit_extensionGenerator (U : Over S) (M : (ofOver U).Modules)
    (V : U.left.Opensᵒᵖ)
    (m : M.val.obj ((epsilon U).base.op.obj V)) :
    ((((epsilonAdjunction U).counit.app M).val.app
      ((epsilon U).base.op.obj V)).hom
        (extensionGenerator U ((epsilon U).modulePushforward.obj M) V m)) = m := by
  exact congrArg (fun f => (f.val.app V).hom m)
    ((epsilonAdjunction U).right_triangle_components M)

/-- A specified finite linear combination of actual extension sections. -/
def extensionLinearCombination (U : Over S)
    (M : (epsilonSource U).ModuleCat.{u}) (V : U.left.Opensᵒᵖ)
    {I : Type u} (t : Finset I)
    (a : I → (structureSheaf (ofOver U)).obj.obj ((epsilon U).base.op.obj V))
    (m : I → M.val.obj V) :
    ((epsilonPullback U).obj M).val.obj ((epsilon U).base.op.obj V) :=
  t.sum (fun i ↦ a i • extensionGenerator U M V (m i))

/-! The following objectwise interface is the actual local-generation statement for the
sheafified inverse image.  The index records the source open, its section, and the arrow from
the corresponding epsilon image into the target object; consequently different summands may
come from different source opens. -/

def extensionTargetGeneratorIndex (U : Over S)
    (M : (epsilonSource U).ModuleCat.{u}) (Y : smallEtaleSite (ofOver U)) :=
  Σ V : U.left.Opensᵒᵖ, M.val.obj V ×
    ((epsilon U).base.op.obj V ⟶ Opposite.op Y)

def extensionTargetGenerator (U : Over S)
    (M : (epsilonSource U).ModuleCat.{u}) {Y : smallEtaleSite (ofOver U)}
    (i : extensionTargetGeneratorIndex U M Y) :
    ((epsilonPullback U).obj M).val.obj (Opposite.op Y) :=
  (((epsilonPullback U).obj M).val.map i.2.2).hom
    (extensionGenerator U M i.1 i.2.1)

def extensionTargetLinearCombination (U : Over S)
    (M : (epsilonSource U).ModuleCat.{u}) {Y : smallEtaleSite (ofOver U)}
    {I : Type u} (t : Finset I)
    (ι : I → extensionTargetGeneratorIndex U M Y)
    (a : I → (structureSheaf (ofOver U)).obj.obj (Opposite.op Y)) :
    ((epsilonPullback U).obj M).val.obj (Opposite.op Y) :=
  t.sum (fun j ↦ a j • extensionTargetGenerator U M (ι j))

/-! A covering-sieve formulation of local finite generation for the actual epsilon pullback.
This is deliberately stronger than the old chart-presentation compatibility conjunct: it names
the genuine sheaf sections `extensionGenerator` and permits each summand to use its own source
open and arrow into the target. -/
def LocalFiniteExtensionGeneratorExpression (U : Over S)
    (M : (epsilonSource U).ModuleCat.{u}) : Prop :=
  ∀ {Y : smallEtaleSite (ofOver U)}
    (x : ((epsilonPullback U).obj M).val.obj (Opposite.op Y)),
    ∃ s : Sieve Y, s ∈ smallEtaleTopology (ofOver U) Y ∧
      ∀ (Z : smallEtaleSite (ofOver U)) (f : Z ⟶ Y), s.arrows f →
        ∃ (t : Finset (extensionTargetGeneratorIndex U M Z))
          (a : extensionTargetGeneratorIndex U M Z →
            (structureSheaf (ofOver U)).obj.obj (Opposite.op Z)),
          (((epsilonPullback U).obj M).val.map f.op).hom x =
            t.sum (fun i ↦ a i • extensionTargetGenerator U M i)

/-! Coefficients and source arrows in a finite expression restrict along an arbitrary target
refinement.  This is separate from `extensionGenerator_restrict`, since it also records the
structure-sheaf restriction of every coefficient. -/
theorem extensionTargetLinearCombination_restrict (U : Over S)
    (M : (epsilonSource U).ModuleCat.{u}) {Y Z : smallEtaleSite (ofOver U)}
    (f : Z ⟶ Y) {I : Type u} (t : Finset I)
    (ι : I → extensionTargetGeneratorIndex U M Y)
    (a : I → (structureSheaf (ofOver U)).obj.obj (Opposite.op Y)) :
    (((epsilonPullback U).obj M).val.map f.op).hom
        (t.sum (fun j ↦ a j • extensionTargetGenerator U M (ι j))) =
      t.sum (fun j ↦
        ((structureSheaf (ofOver U)).obj.map f.op).hom (a j) •
          (((epsilonPullback U).obj M).val.map ((ι j).2.2 ≫ f.op)).hom
            (extensionGenerator U M (ι j).1 (ι j).2.1)) := by
  simp only [map_sum, PresheafOfModules.map_smul, extensionTargetGenerator]
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun x ↦
    ((structureSheaf (ofOver U)).obj.map f.op).hom (a j) • x)
      (PresheafOfModules.map_comp_apply _ (ι j).2.2 f.op
        (extensionGenerator U M (ι j).1 (ι j).2.1)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual sheafification unit locally lifts sections, after which the small-source
finite-support theorem supplies the expression on a further covering sieve. -/
theorem localFiniteExtensionGeneratorExpression (U : Over S)
    (M : (epsilonSource U).ModuleCat.{u}) :
    LocalFiniteExtensionGeneratorExpression U M := by
  classical
  let N := (@PresheafOfModules.pullback.{u} _ _ _ _ _ _ _
    (epsilon U).structureSheafMap.hom (epsilonPresheaf_isRightAdjoint U)).obj M.val
  let E := ((epsilonPullback U).obj M).val
  let η := (PresheafOfModules.sheafificationAdjunction.{u}
    (𝟙 (structureSheaf (ofOver U)).obj)).unit.app N
  intro Y x
  let s : Sieve Y :=
    { arrows := fun Z f ↦
        ∃ (t : Finset (extensionTargetGeneratorIndex U M Z))
          (a : extensionTargetGeneratorIndex U M Z →
            (structureSheaf (ofOver U)).obj.obj (Opposite.op Z)),
          (E.map f.op).hom x = t.sum (fun i ↦ a i • extensionTargetGenerator U M i)
      downward_closed := by
        intro Z W f hf g
        obtain ⟨t, a, ha⟩ := hf
        let ρ : extensionTargetGeneratorIndex U M Z →
            extensionTargetGeneratorIndex U M W :=
          fun i ↦ ⟨i.1, i.2.1, i.2.2 ≫ g.op⟩
        refine ⟨t.image ρ, fun i ↦ ?_, ?_⟩
        · exact ∑ j ∈ t.filter (fun j ↦ ρ j = i),
            ((structureSheaf (ofOver U)).obj.map g.op).hom (a j)
        · have hcomp := E.map_comp_apply f.op g.op x
          change (E.map (g ≫ f).op).hom x =
            (E.map g.op).hom ((E.map f.op).hom x) at hcomp
          rw [hcomp, ha]
          rw [extensionTargetLinearCombination_restrict]
          change (∑ j ∈ t, _ • extensionTargetGenerator U M (ρ j)) = _
          apply (Finset.sum_image' (g := ρ)
            (fun j ↦ ((structureSheaf (ofOver U)).obj.map g.op).hom (a j) •
              extensionTargetGenerator U M (ρ j)) ?_).symm
          intro i hi
          rw [Finset.sum_smul]
          apply Finset.sum_congr rfl
          intro j hj
          rw [(Finset.mem_filter.mp hj).2] }
  refine ⟨s, ?_, fun Z f hf ↦ hf⟩
  apply (smallEtaleTopology (ofOver U)).transitive
    (Presheaf.imageSieve_mem (smallEtaleTopology (ofOver U))
      (toSheafify (smallEtaleTopology (ofOver U)) N.presheaf) x) s
  intro Z f hf
  obtain ⟨y, hy⟩ := hf
  obtain ⟨t, ht, hlin⟩ := PresheafOfModules.SmallSourcePullback.localFiniteGeneratorExpression
    (epsilon U).structureSheafMap.hom (smallEtaleTopology (ofOver U)) M.val y
  apply (smallEtaleTopology (ofOver U)).superset_covering ?_ ht
  intro W g hg
  obtain ⟨b, a, ha⟩ := hlin W g hg
  refine ⟨b, a, ?_⟩
  change (η.app (Opposite.op Z)).hom y = (E.map f.op).hom x at hy
  change (E.map (g ≫ f).op).hom x = _
  have hcomp := E.map_comp_apply f.op g.op x
  change (E.map (g ≫ f).op).hom x =
    (E.map g.op).hom ((E.map f.op).hom x) at hcomp
  rw [hcomp, ← hy]
  have hη := PresheafOfModules.naturality_apply η g.op y
  change (η.app (Opposite.op W)).hom ((N.map g.op).hom y) =
    (E.map g.op).hom ((η.app (Opposite.op Z)).hom y) at hη
  rw [← hη]
  change (N.map g.op).hom y = _ at ha
  rw [ha, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(η.app (Opposite.op W)).hom.map_smul]
  change a i • (η.app (Opposite.op W)).hom
    ((N.map i.2.2).hom (EpsilonSections.presheafGenerator U M i.1 i.2.1)) = _
  exact congrArg (fun z ↦ a i • z)
    (PresheafOfModules.naturality_apply η i.2.2 (presheafGenerator U M i.1 i.2.1))

/-- Restriction transports each coefficient by the structure sheaf and each source
section by its module restriction, with the same finite support. -/
theorem extensionLinearCombination_restrict (U : Over S)
    (M : (epsilonSource U).ModuleCat.{u}) {V W : U.left.Opensᵒᵖ}
    (f : V ⟶ W) {I : Type u} (t : Finset I)
    (a : I → (structureSheaf (ofOver U)).obj.obj ((epsilon U).base.op.obj V))
    (m : I → M.val.obj V) :
    ((((epsilonPullback U).obj M).val.map ((epsilon U).base.op.map f)).hom
      (extensionLinearCombination U M V t a m)) =
      extensionLinearCombination U M W t
        (fun i ↦ ((structureSheaf (ofOver U)).obj.map ((epsilon U).base.op.map f)).hom (a i))
        (fun i ↦ (M.val.map f).hom (m i)) := by
  simp only [extensionLinearCombination, map_sum, PresheafOfModules.map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun x ↦
    ((structureSheaf (ofOver U)).obj.map ((epsilon U).base.op.map f)).hom (a i) • x)
      (extensionGenerator_restrict U M f (m i)).symm

/-- The counit evaluates a specified finite linear combination coefficient by coefficient. -/
@[simp]
theorem counit_extensionLinearCombination (U : Over S) (M : (ofOver U).Modules)
    (V : U.left.Opensᵒᵖ) {I : Type u} (t : Finset I)
    (a : I → (structureSheaf (ofOver U)).obj.obj ((epsilon U).base.op.obj V))
    (m : I → M.val.obj ((epsilon U).base.op.obj V)) :
    ((((epsilonAdjunction U).counit.app M).val.app
      ((epsilon U).base.op.obj V)).hom
        (extensionLinearCombination U ((epsilon U).modulePushforward.obj M) V t a m)) =
      t.sum (fun i ↦ a i • m i) := by
  let c := (((epsilonAdjunction U).counit.app M).val.app
    ((epsilon U).base.op.obj V)).hom
  change c (t.sum (fun i ↦ a i • extensionGenerator U _ V (m i))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    c (a i • extensionGenerator U ((epsilon U).modulePushforward.obj M) V (m i)) =
        a i • c (extensionGenerator U ((epsilon U).modulePushforward.obj M) V (m i)) :=
      c.map_smul _ _
    _ = a i • m i := congrArg (fun x ↦ a i • x)
      (counit_extensionGenerator U M V (m i))

/-- In particular, the actual free scheme module supplies extension basis sections via
coefficient transport and the same sheafification unit. -/
def extensionBasisSection (U : Over S) (I : Type u) (V : U.left.Opensᵒᵖ) (i : I) :
    ((epsilonPullback U).obj ((opensModuleEquivalence U).functor.obj
      (SheafOfModules.free (R := U.left.ringCatSheaf) I))).val.obj
        ((epsilon U).base.op.obj V) :=
  extensionGenerator U ((opensModuleEquivalence U).functor.obj
    (SheafOfModules.free (R := U.left.ringCatSheaf) I)) V
      ((SheafOfModules.freeSection (R := U.left.ringCatSheaf) i).val V)

/-- The free extension basis sections commute with restriction along scheme opens. -/
theorem extensionBasisSection_restrict (U : Over S) (I : Type u)
    {V W : U.left.Opensᵒᵖ} (f : V ⟶ W) (i : I) :
    ((((epsilonPullback U).obj ((opensModuleEquivalence U).functor.obj
      (SheafOfModules.free (R := U.left.ringCatSheaf) I))).val.map
        ((epsilon U).base.op.map f)).hom (extensionBasisSection U I V i)) =
      extensionBasisSection U I W i := by
  rw [extensionBasisSection, ← extensionGenerator_restrict]
  exact congrArg (extensionGenerator U _ W)
    (PresheafOfModules.sections_property (SheafOfModules.freeSection i) f)

end EpsilonSections

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
open DerivedQCoh.SchemeRestriction
variable {S : Scheme.{u}}

/-- Restriction agrees with direct image along the étale-to-open morphism followed by
transport of the coefficient sheaf. -/
def restrictionIsoEpsilon (U : Over S) :
    Modules.restrictToScheme U ≅ (epsilon U).modulePushforward.{u} ⋙
      (opensModuleEquivalence U).inverse :=
  restrictionIsoBare U ≪≫
    (Functor.associator (schemeEtaleRingedHom U).modulePushforward
      (smallEtaleToOpensRingedHom U.left).modulePushforward (opensToSchemeModules U.left)).symm ≪≫
    Functor.isoWhiskerRight
      (RingedSite.Hom.modulePushforwardCompIso (schemeEtaleRingedHom U)
        (smallEtaleToOpensRingedHom U.left)) (opensToSchemeModules U.left)

/-- Extension is coefficient transport followed by the presheaf inverse image and sheafification. -/
def extension (U : Over S) : U.left.Modules ⥤ (ofOver U).Modules :=
  (opensModuleEquivalence U).functor ⋙ epsilonPullback U

/-- Extension is left adjoint to restriction to scheme opens. -/
def extensionAdjunction (U : Over S) : extension U ⊣ Modules.restrictToScheme U :=
  ((opensModuleEquivalence U).toAdjunction.comp (epsilonAdjunction U)).ofNatIsoRight
    (restrictionIsoEpsilon U).symm

/-- Extension is left adjoint to the equivalent composite direct-image presentation. -/
def extensionAdjunctionBare (U : Over S) : extension U ⊣ restrictionBare U :=
  (extensionAdjunction U).ofNatIsoRight (restrictionIsoBare U)

/-! The generator attached to a chart presentation is obtained by the actual
extension/restriction adjunction.  The source is the free module on the transported
generator index and the coefficient comparison is the explicit free restriction map;
no inverse or choice of a presentation is used. -/

noncomputable def extensionGenerator {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    (extension U.left).obj
        (SheafOfModules.free (R := U.left.left.ringCatSheaf)
          (chartPresentation M U P).generators.I) ⟶
      (@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M := by
  let R := (@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M
  let g := (freeRestrictionComparison U.left (chartPresentation M U P).generators.I) ≫
    (Modules.restrictToScheme U.left).map
      (chartPresentation M U P).generators.π
  exact ((extensionAdjunction U.left).homEquiv _ _).symm g

noncomputable def extensionGenerator_restrict {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    (Modules.restrictToScheme U.left).obj
        ((extension U.left).obj
          (SheafOfModules.free (R := U.left.left.ringCatSheaf)
            (chartPresentation M U P).generators.I)) ⟶
      (Modules.restrictToScheme U.left).obj
        ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M) :=
  (Modules.restrictToScheme U.left).map (extensionGenerator M U P)

@[simp]
theorem counit_extensionGenerator {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    extensionGenerator M U P =
      (extension U.left).map
          ((freeRestrictionComparison U.left (chartPresentation M U P).generators.I) ≫
            (Modules.restrictToScheme U.left).map
              (chartPresentation M U P).generators.π) ≫
        (extensionAdjunction U.left).counit.app
          ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M) := by
  dsimp [extensionGenerator]
  exact (extensionAdjunction U.left).homEquiv_counit _ _ _

/-! The chart presentation carries the local finite-support statement through the actual
extension generator.  The first conjunct records the canonical map used here; the second is a
named Prop obligation and deliberately retains the covering sieve in its type. -/
theorem extensionGenerator_localFiniteLinearExpression {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    extensionGenerator M U P =
        ((extensionAdjunction U.left).homEquiv _ _).symm
          ((freeRestrictionComparison U.left (chartPresentation M U P).generators.I) ≫
            (Modules.restrictToScheme U.left).map
              (chartPresentation M U P).generators.π) ∧
      SheafOfModules.Presentation.LocalFiniteLinearExpression
        (chartPresentation M U P) := by
  constructor
  · rfl
  · exact SheafOfModules.Presentation.localFiniteLinearExpression _

/-- The explicit openwise realization comparison, with the native restriction presentation. -/
def representedModuleRestrictionIso (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) :
    (Modules.restrictToScheme U).obj (Modules.representedModule U M hM) ≅ M :=
  (restrictionIsoBare U).app _ ≪≫ Modules.representedModuleToSchemeIso U M hM

/-- The specified forward comparison is the transpose of the explicit openwise inverse.
The source is the original free-presheaf extension, with its original adjunction. -/
def extensionToRepresentedModule (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) :
    (extension U).obj M ⟶ Modules.representedModule U M hM :=
  ((extensionAdjunction U).homEquiv _ _).symm
    (representedModuleRestrictionIso U M hM).inv

set_option backward.isDefEq.respectTransparency false in
/-- The forward comparison has the prescribed adjoint transpose. -/
@[reassoc]
theorem extensionToRepresentedModule_transpose (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) :
    (extensionAdjunction U).unit.app M ≫
        (Modules.restrictToScheme U).map (extensionToRepresentedModule U M hM) =
      (representedModuleRestrictionIso U M hM).inv := by
  exact ((extensionAdjunction U).homEquiv M (Modules.representedModule U M hM)).apply_symm_apply
    (representedModuleRestrictionIso U M hM).inv

set_option backward.isDefEq.respectTransparency false in
/-- Maps out of the original extension are determined by their values on the
unit sections. The Hom equivalence retains the relations of the free presentation. -/
theorem extension_hom_ext (U : Over S) {M : U.left.Modules} {N : (ofOver U).Modules}
    {f g : (extension U).obj M ⟶ N}
    (h : ∀ (W : U.left.Opensᵒᵖ) (s : M.val.obj W),
      (((Modules.restrictToScheme U).map f).val.app W).hom
          ((((extensionAdjunction U).unit.app M).val.app W).hom s) =
        (((Modules.restrictToScheme U).map g).val.app W).hom
          ((((extensionAdjunction U).unit.app M).val.app W).hom s)) : f = g := by
  apply ((extensionAdjunction U).homEquiv M N).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  ext s
  exact h W s

/-- A specified left inverse for the actual extension unit, obtained by restriction
of the forward comparison and the explicit openwise realization map. -/
def extensionUnitRetraction (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) :
    (Modules.restrictToScheme U).obj ((extension U).obj M) ⟶ M :=
  (Modules.restrictToScheme U).map (extensionToRepresentedModule U M hM) ≫
    (representedModuleRestrictionIso U M hM).hom

set_option backward.isDefEq.respectTransparency false in
/-- The left-inverse identity follows from the specified transpose, without a
quasi-coherent counit or a full-faithfulness certificate. -/
@[reassoc (attr := simp)]
theorem extensionUnitRetraction_id (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) :
    (extensionAdjunction U).unit.app M ≫ extensionUnitRetraction U M hM = 𝟙 M := by
  rw [extensionUnitRetraction, ← Category.assoc, extensionToRepresentedModule_transpose,
    Iso.inv_hom_id]
  rfl

/-- The actual extension unit has the displayed retraction on quasi-coherent inputs. -/
def extensionUnitSplitMono (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) : SplitMono ((extensionAdjunction U).unit.app M) where
  retraction := extensionUnitRetraction U M hM
  id := extensionUnitRetraction_id U M hM

/-- The ring map from an open of the represented scheme to a chart over that open.
It is open-subscheme coefficient transport followed by the actual chart restriction. -/
def extensionChartRingHom (U : Over S) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) :
    Γ(U.left, W) →+* Γ(V.left.left, ⊤) :=
  (((structureSheaf (ofOver U)).obj.map j.op).hom).comp
    ((opensCoefficientIso U).hom.hom.app (Opposite.op W)).hom

/-- On functions the coefficient map is pullback along the underlying chart map,
after identifying functions on the open with global functions on its open subscheme. -/
@[simp]
theorem extensionChartRingHom_apply (U : Over S) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) (r : Γ(U.left, W)) :
    extensionChartRingHom U W j r =
      j.left.left.appTop.hom ((@Scheme.restrictFunctorΓ U.left).inv.app (Opposite.op W) r) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the actual adjunction-unit section to a chart over an open.
The bundled scalar action records the coefficient balance needed for tensor descent. -/
def extensionChartSection (U : Over S) (M : U.left.Modules) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) :
    M.val.obj (Opposite.op W) ⟶
      (ModuleCat.restrictScalars (extensionChartRingHom U W j)).obj
        (((extension U).obj M).val.obj (Opposite.op V)) :=
  (((extensionAdjunctionBare U).unit.app M).val.app (Opposite.op W)) ≫
    (ModuleCat.restrictScalars
      ((opensCoefficientIso U).hom.hom.app (Opposite.op W)).hom).map
      (((extension U).obj M).val.map j.op) ≫
    (ModuleCat.restrictScalarsComp'
      ((opensCoefficientIso U).hom.hom.app (Opposite.op W)).hom
      (((structureSheaf (ofOver U)).obj.map j.op).hom)
      (extensionChartRingHom U W j) rfl).inv.app _

/-- On sections the chart map is exactly restriction of the original unit. -/
@[simp]
theorem extensionChartSection_apply (U : Over S) (M : U.left.Modules) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) (s : M.val.obj (Opposite.op W)) :
    (extensionChartSection U M W j).hom s =
      (((extension U).obj M).val.map j.op).hom
        ((((extensionAdjunctionBare U).unit.app M).val.app (Opposite.op W)).hom s) := rfl

/-- The section used in the tensor formula comes from the original extension
unit; the intervening native/bare comparison preserves the open-chart section. -/
@[simp]
theorem extensionChartSection_apply_unit (U : Over S) (M : U.left.Modules)
    (W : U.left.Opens) {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) (s : M.val.obj (Opposite.op W)) :
    (extensionChartSection U M W j).hom s =
      (((extension U).obj M).val.map j.op).hom
        ((((restrictionIsoBare U).hom.app ((extension U).obj M)).val.app (Opposite.op W)).hom
          ((((extensionAdjunction U).unit.app M).val.app (Opposite.op W)).hom s)) := rfl

/-- The local tensor map into the original extension. Affineness and
quasi-coherence are needed only when identifying its source with pullback sections. -/
def extensionChartTensorMap (U : Over S) (M : U.left.Modules) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) :
    (ModuleCat.extendScalars (extensionChartRingHom U W j)).obj
      (M.val.obj (Opposite.op W)) ⟶ ((extension U).obj M).val.obj (Opposite.op V) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (extensionChartRingHom U W j) (extensionChartSection U M W j)

set_option backward.isDefEq.respectTransparency false in
/-- The tensor map has the prescribed formula `r ⊗ s ↦ r • res(η(s))`. -/
@[simp]
theorem extensionChartTensorMap_tmul (U : Over S) (M : U.left.Modules) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W))
    (r : Γ(V.left.left, ⊤)) (s : M.val.obj (Opposite.op W)) :
    (extensionChartTensorMap U M W j).hom
      (r ⊗ₜ[Γ(U.left, W), extensionChartRingHom U W j] s) =
      r • (extensionChartSection U M W j).hom s := by
  letI : Module Γ(U.left, W) Γ(V.left.left, ⊤) :=
    Module.compHom _ (extensionChartRingHom U W j)
  letI : Module Γ(U.left, W) (((extension U).obj M).val.obj (Opposite.op V)) :=
    Module.compHom _ (extensionChartRingHom U W j)
  unfold extensionChartTensorMap
  erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
    TensorProduct.lift.tmul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Coefficients from the affine base open can be moved across the local tensor pairing. -/
theorem extensionChartTensorMap_balanced (U : Over S) (M : U.left.Modules)
    (W : U.left.Opens) {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W))
    (a : Γ(U.left, W)) (r : Γ(V.left.left, ⊤)) (s : M.val.obj (Opposite.op W)) :
    r • (extensionChartSection U M W j).hom (a • s) =
      (r * extensionChartRingHom U W j a) • (extensionChartSection U M W j).hom s := by
  have h := (extensionChartSection U M W j).hom.map_smul a s
  change (extensionChartSection U M W j).hom (a • s) =
    extensionChartRingHom U W j a • (extensionChartSection U M W j).hom s at h
  rw [h, mul_smul]


set_option backward.isDefEq.respectTransparency false in
/-- Restricting the unit section and then refining a chart agrees with direct restriction. -/
theorem extensionChartSection_refine (U : Over S) (M : U.left.Modules) (W : U.left.Opens)
    {V V' : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) (i : V' ⟶ V)
    (s : M.val.obj (Opposite.op W)) :
    (((extension U).obj M).val.map i.op).hom ((extensionChartSection U M W j).hom s) =
      (extensionChartSection U M W (i ≫ j)).hom s := by
  exact (((extension U).obj M).val.map_comp_apply j.op i.op _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The local tensor formula is compatible with étale chart refinement. -/
theorem extensionChartTensorMap_refine (U : Over S) (M : U.left.Modules) (W : U.left.Opens)
    {V V' : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) (i : V' ⟶ V)
    (r : Γ(V.left.left, ⊤)) (s : M.val.obj (Opposite.op W)) :
    (((extension U).obj M).val.map i.op).hom
        ((extensionChartTensorMap U M W j).hom
          (r ⊗ₜ[Γ(U.left, W), extensionChartRingHom U W j] s)) =
      ((structureSheaf (ofOver U)).obj.map i.op).hom r •
        (extensionChartSection U M W (i ≫ j)).hom s := by
  rw [extensionChartTensorMap_tmul, PresheafOfModules.map_smul, extensionChartSection_refine]

set_option backward.isDefEq.respectTransparency false in
/-- Shrinking the base open first gives the same local unit section. This is the
compatibility used when the affine basis open in a tensor description changes. -/
theorem extensionChartSection_restrict (U : Over S) (M : U.left.Modules)
    {W' W : U.left.Opens} (i : W' ⟶ W) {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W')) (s : M.val.obj (Opposite.op W)) :
    (extensionChartSection U M W
      (j ≫ (schemeEtaleRingedHom U).base.map
        ((smallEtaleToOpensRingedHom U.left).base.map i))).hom s =
      (extensionChartSection U M W' j).hom ((M.val.map i.op).hom s) := by
  let k := (schemeEtaleRingedHom U).base.map
    ((smallEtaleToOpensRingedHom U.left).base.map i)
  rw [← extensionChartSection_refine U M W k j s]
  change (((extension U).obj M).val.map j.op).hom
      ((((extension U).obj M).val.map k.op).hom
        ((((extensionAdjunctionBare U).unit.app M).val.app (Opposite.op W)).hom s)) =
    (((extension U).obj M).val.map j.op).hom
      ((((extensionAdjunctionBare U).unit.app M).val.app (Opposite.op W')).hom
        ((M.val.map i.op).hom s))
  exact congrArg (((extension U).obj M).val.map j.op).hom
    (PresheafOfModules.naturality_apply
      ((extensionAdjunctionBare U).unit.app M).val i.op s).symm

set_option backward.isDefEq.respectTransparency false in
/-- Changing the affine basis open is compatible with the tensor pairing. -/
theorem extensionChartTensorMap_restrict (U : Over S) (M : U.left.Modules)
    {W' W : U.left.Opens} (i : W' ⟶ W) {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W'))
    (r : Γ(V.left.left, ⊤)) (s : M.val.obj (Opposite.op W)) :
    (extensionChartTensorMap U M W
      (j ≫ (schemeEtaleRingedHom U).base.map
        ((smallEtaleToOpensRingedHom U.left).base.map i))).hom
        (r ⊗ₜ[Γ(U.left, W), extensionChartRingHom U W
          (j ≫ (schemeEtaleRingedHom U).base.map
            ((smallEtaleToOpensRingedHom U.left).base.map i))] s) =
      (extensionChartTensorMap U M W' j).hom
        (r ⊗ₜ[Γ(U.left, W'), extensionChartRingHom U W' j] (M.val.map i.op).hom s) := by
  rw [extensionChartTensorMap_tmul, extensionChartTensorMap_tmul,
    extensionChartSection_restrict]

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction
variable {S : Scheme.{u}}

/-- Ordinary restriction agrees with étale-to-open direct image and coefficient transport. -/
def ordinaryIso (U : Over S) :
    ordinary U ≅ (epsilon U).modulePushforward.{u} ⋙
      (opensModuleEquivalence U).inverse ⋙ Scheme.Modules.toRingedSpace U.left :=
  Functor.isoWhiskerRight (Modules.RestrictToScheme.restrictionIsoEpsilon U)
    (Scheme.Modules.toRingedSpace U.left) ≪≫ Functor.associator _ _ _

/-- Inverse image on ringed-space modules is the inverse scheme presentation followed by extension. -/
def epsilonStar (U : Over S) : U.left.toRingedSpace.Modules ⥤ (ofOver U).Modules :=
  (Scheme.Modules.ringedSpaceEquivalence U.left).inverse ⋙ Modules.RestrictToScheme.extension U

/-- Inverse image is left adjoint to ordinary restriction through the scheme presentation. -/
def adjunction (U : Over S) : epsilonStar U ⊣ ordinary U :=
  (Scheme.Modules.ringedSpaceEquivalence U.left).symm.toAdjunction.comp
    (Modules.RestrictToScheme.extensionAdjunction U)

/-- The coefficient map for the actual inverse image is the adjoint transpose of
restriction's identity-on-functions map. -/
def epsilonStarUnitHom (U : Over S) :
    (epsilonStar U).obj (SheafOfModules.unit U.left.toRingedSpace.ringCatSheaf) ⟶
      SheafOfModules.unit (structureSheaf (ofOver U)) :=
  ((adjunction U).homEquiv _ _).symm
    ((Scheme.Modules.toRingedSpace U.left).map (Modules.RestrictToScheme.unitMap U))

/-- The actual site functor underlying ordinary restriction, before coefficient transport. -/
def ordinarySite (U : Over S) : U.left.Opens ⥤ smallEtaleSite (ofOver U) :=
  SmallEtale.openChart (Modules.tautologicalChart U) ⋙ SmallEtale.toPresentation (ofOver U)

/-- The largest open gives a terminal represented chart. Its incoming arrows use the
Yoneda preimage followed by the inverse of the canonical top-open isomorphism. -/
def ordinarySiteTopIsTerminal (U : Over S) :
    IsTerminal ((ordinarySite U).obj ⊤) := by
  have hpre {A B : Over S} (f : ofOver A ⟶ ofOver B) :
      ofOverMap (ofOverPreimage f) = f :=
    Yoneda.fullyFaithful.map_preimage f
  let V := (ordinarySite U).obj ⊤
  let e : V.left ≅ U := Over.isoMk U.left.topIso (by rfl)
  have he : V.hom = ofOverMap e.hom := by
    change ofOverMap e.hom ≫ 𝟙 _ = ofOverMap e.hom
    exact Category.comp_id _
  haveI : IsIso V.hom := by
    rw [he]
    change IsIso ((ofOverFunctor S).map e.hom)
    infer_instance
  have hto (W : smallEtaleSite (ofOver U)) :
      ofOverMap (ofOverPreimage W.hom ≫ e.inv) ≫ V.hom = W.hom := by
    rw [he]
    change (ofOverFunctor S).map (ofOverPreimage W.hom ≫ e.inv) ≫
      (ofOverFunctor S).map e.hom = W.hom
    rw [CategoryTheory.Functor.map_comp, Category.assoc,
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
    exact hpre W.hom
  refine IsTerminal.ofUniqueHom (fun W ↦
    MorphismProperty.CostructuredArrow.homMk
      (ofOverPreimage W.hom ≫ e.inv) trivial (hto W)) ?_
  intro W a
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply yoneda.map_injective
  change (ofOverFunctor S).map a.left =
    (ofOverFunctor S).map (ofOverPreimage W.hom ≫ e.inv)
  apply (cancel_mono V.hom).mp
  exact (smallEtaleSite.w a).trans (hto W).symm

/-- Ordinary restriction evaluates global sections along a final native-chart functor. -/
theorem ordinarySite_final (U : Over S) : (ordinarySite U).Final := by
  haveI : (Functor.fromPUnit.{0} (⊤ : U.left.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal isTerminalTop
  haveI : (Functor.fromPUnit.{0} ((ordinarySite U).obj ⊤)).Final :=
    Functor.final_fromPUnit_of_isTerminal (ordinarySiteTopIsTerminal U)
  haveI : (Functor.fromPUnit.{0} (⊤ : U.left.Opens) ⋙ ordinarySite U).Final :=
    Functor.final_of_natIso
      (F := Functor.fromPUnit.{0} ((ordinarySite U).obj ⊤))
      (Discrete.natIso (fun _ ↦ Iso.refl _))
  exact Functor.final_of_final_comp (Functor.fromPUnit.{0} (⊤ : U.left.Opens)) _
/-- The coefficient map transposes back to restriction's specified coefficient map. -/
theorem epsilonStarUnitHom_transpose (U : Over S) :
    (adjunction U).homEquiv _ _ (epsilonStarUnitHom U) =
      (Scheme.Modules.toRingedSpace U.left).map (Modules.RestrictToScheme.unitMap U) :=
  ((adjunction U).homEquiv _ _).apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
/-- The transpose of a map out of the coefficient module evaluates at the same section one
on the native chart. -/
theorem epsilonStarUnitHom_comp_apply (U : Over S) (M : (ofOver U).Modules)
    (g : SheafOfModules.unit (structureSheaf (ofOver U)) ⟶ M) (V : U.left.Opensᵒᵖ) :
    (((adjunction U).homEquiv _ _ (epsilonStarUnitHom U ≫ g)).val.app V).hom
        (1 : U.left.toRingedSpace.ringCatSheaf.obj.obj V) =
      (g.val.app ((ordinarySite U).op.obj V)).hom
        (1 : (structureSheaf (ofOver U)).obj.obj ((ordinarySite U).op.obj V)) := by
  have ht := (adjunction U).homEquiv_naturality_right (epsilonStarUnitHom U) g
  rw [epsilonStarUnitHom_transpose] at ht
  have hv :
      (((Scheme.Modules.toRingedSpace U.left).map (Modules.RestrictToScheme.unitMap U) ≫
        (ordinary U).map g).val.app V).hom
          (1 : U.left.toRingedSpace.ringCatSheaf.obj.obj V) =
      (g.val.app ((ordinarySite U).op.obj V)).hom
        (1 : (structureSheaf (ofOver U)).obj.obj ((ordinarySite U).op.obj V)) := by
    change (g.val.app ((ordinarySite U).op.obj V)).hom
      (((Modules.RestrictToScheme.unitMap U).val.app V).hom
        (1 : U.left.ringCatSheaf.obj.obj V)) = _
    apply congrArg (g.val.app ((ordinarySite U).op.obj V)).hom
    change ((Modules.toPresentationStructureMap (ofOver U)).hom.app _).hom
      (((SmallEtale.openChartStructureMap (Modules.tautologicalChart U)).hom.app V).hom 1) = 1
    simp only [map_one]
  exact (congrArg (fun k ↦ (k.val.app V).hom
    (1 : U.left.toRingedSpace.ringCatSheaf.obj.obj V)) ht).trans hv

set_option backward.isDefEq.respectTransparency false in
/-- The specified coefficient map is invertible: both coefficient modules corepresent global
sections, and native-chart restriction induces a bijection on those sections. -/
theorem epsilonStarUnitHom_isIso (U : Over S) : IsIso (epsilonStarUnitHom U) := by
  haveI : (ordinarySite U).Final := ordinarySite_final U
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  rw [← ((adjunction U).homEquiv _ _).bijective.of_comp_iff',
    ← (SheafOfModules.unitHomEquiv _).bijective.of_comp_iff']
  dsimp only [ordinary, Modules.restrictToScheme, Functor.comp_obj,
    Scheme.Modules.toRingedSpace, Scheme.Modules.toRingedSpaceObj,
    Modules.toSmallEtaleModules, SmallEtale.Modules.toScheme,
    SheafOfModules.pushforward, PresheafOfModules.pushforward,
    PresheafOfModules.pushforward₀, PresheafOfModules.pushforward₀Obj,
    PresheafOfModules.restrictScalars, PresheafOfModules.restrictScalarsObj]
  convert! (Functor.bijective_sectionsPrecomp (ordinarySite U).op
    (M.val.presheaf ⋙ forget _)).comp (SheafOfModules.unitHomEquiv M).bijective using 1
  ext g V
  exact epsilonStarUnitHom_comp_apply U M g V

/-- The reverse coefficient map is specified by the adjunction unit at the top open.
Its section on any chart is restriction from that terminal chart. -/
def epsilonStarUnitInv (U : Over S) :
    SheafOfModules.unit (structureSheaf (ofOver U)) ⟶
      (epsilonStar U).obj (SheafOfModules.unit U.left.toRingedSpace.ringCatSheaf) := by
  let E := (epsilonStar U).obj (SheafOfModules.unit U.left.toRingedSpace.ringCatSheaf)
  let x : E.val.obj (Opposite.op ((ordinarySite U).obj ⊤)) :=
    (((adjunction U).unit.app
      (SheafOfModules.unit U.left.toRingedSpace.ringCatSheaf)).val.app
        (Opposite.op (⊤ : U.left.Opens))).hom (1 : U.left.toRingedSpace.ringCatSheaf.obj.obj (Opposite.op (⊤ : U.left.Opens)))
  refine (SheafOfModules.unitHomEquiv E).symm ?_
  refine PresheafOfModules.sectionsMk
    (fun V ↦ (E.val.map ((ordinarySiteTopIsTerminal U).from V.unop).op).hom x) ?_
  intro V W f
  have hj : ((ordinarySiteTopIsTerminal U).from V.unop).op ≫ f =
      ((ordinarySiteTopIsTerminal U).from W.unop).op :=
    congrArg Quiver.Hom.op ((ordinarySiteTopIsTerminal U).hom_ext
      (f.unop ≫ (ordinarySiteTopIsTerminal U).from V.unop)
      ((ordinarySiteTopIsTerminal U).from W.unop))
  rw [← PresheafOfModules.map_comp_apply, hj]

set_option backward.isDefEq.respectTransparency false in
/-- The explicit top-open section is the unique reverse of the coefficient comparison.
The isomorphism certificate is used only to prove this equality, not to define the map. -/
theorem epsilonStarUnitInv_eq_inv (U : Over S) :
    epsilonStarUnitInv U = @inv _ _ _ _ (epsilonStarUnitHom U)
      (epsilonStarUnitHom_isIso U) := by
  letI := epsilonStarUnitHom_isIso U
  let E := (epsilonStar U).obj (SheafOfModules.unit U.left.toRingedSpace.ringCatSheaf)
  let g := inv (epsilonStarUnitHom U)
  have ht := epsilonStarUnitHom_comp_apply U E g
    (Opposite.op (⊤ : U.left.Opens))
  have hcomp : epsilonStarUnitHom U ≫ g = 𝟙 _ := IsIso.hom_inv_id _
  rw [hcomp, Adjunction.homEquiv_id] at ht
  change ((((adjunction U).unit.app (SheafOfModules.unit U.left.toRingedSpace.ringCatSheaf)).val.app
    (Opposite.op (⊤ : U.left.Opens))).hom (1 : U.left.toRingedSpace.ringCatSheaf.obj.obj (Opposite.op (⊤ : U.left.Opens)))) =
      (g.val.app (Opposite.op ((ordinarySite U).obj ⊤))).hom (1 : (structureSheaf (ofOver U)).obj.obj (Opposite.op ((ordinarySite U).obj ⊤))) at ht
  apply (SheafOfModules.unitHomEquiv E).injective
  dsimp only [E, epsilonStarUnitInv]
  rw [Equiv.apply_symm_apply]
  apply PresheafOfModules.sections_ext
  intro V
  change (E.val.map ((ordinarySiteTopIsTerminal U).from V.unop).op).hom
    ((((adjunction U).unit.app (SheafOfModules.unit U.left.toRingedSpace.ringCatSheaf)).val.app
      (Opposite.op (⊤ : U.left.Opens))).hom (1 : U.left.toRingedSpace.ringCatSheaf.obj.obj (Opposite.op (⊤ : U.left.Opens)))) = (g.val.app V).hom (1 : (structureSheaf (ofOver U)).obj.obj V)
  rw [ht, ← PresheafOfModules.naturality_apply]
  change (g.val.app V).hom (((structureSheaf (ofOver U)).obj.map
    ((ordinarySiteTopIsTerminal U).from V.unop).op).hom 1) = _
  rw [map_one]

/-- Inverse image of the coefficient module, with forward map fixed by the adjunction. -/
def epsilonStarUnitIso (U : Over S) :
    (epsilonStar U).obj (SheafOfModules.unit U.left.toRingedSpace.ringCatSheaf) ≅
      SheafOfModules.unit (structureSheaf (ofOver U)) :=
  { hom := epsilonStarUnitHom U
    inv := epsilonStarUnitInv U
    hom_inv_id := by
      rw [epsilonStarUnitInv_eq_inv]
      exact @IsIso.hom_inv_id _ _ _ _ (epsilonStarUnitHom U) (epsilonStarUnitHom_isIso U)
    inv_hom_id := by
      rw [epsilonStarUnitInv_eq_inv]
      exact @IsIso.inv_hom_id _ _ _ _ (epsilonStarUnitHom U) (epsilonStarUnitHom_isIso U) }

/-- The coefficient comparison retains the canonical adjoint transpose. -/
@[simp]
theorem epsilonStarUnitIso_hom (U : Over S) :
    (epsilonStarUnitIso U).hom = epsilonStarUnitHom U := rfl

@[simp, reassoc]
theorem epsilonStarUnitIso_hom_inv_id (U : Over S) :
    (epsilonStarUnitIso U).hom ≫ (epsilonStarUnitIso U).inv = 𝟙 _ :=
  (epsilonStarUnitIso U).hom_inv_id

@[simp, reassoc]
theorem epsilonStarUnitIso_inv_hom_id (U : Over S) :
    (epsilonStarUnitIso U).inv ≫ (epsilonStarUnitIso U).hom = 𝟙 _ :=
  (epsilonStarUnitIso U).inv_hom_id

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

open DerivedQCoh.SchemeRestriction

section AffineComparison
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}}

/-- The chart arrow to the largest open, using the explicit terminal-chart construction. -/
def extensionTopChartMap (U : Over S) (V : smallEtaleSite (ofOver U)) :
    V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj ⊤) :=
  (ordinarySiteTopIsTerminal U).from V

theorem extensionTopChartMap_comp_ι (U : Over S) (V : smallEtaleSite (ofOver U)) :
    (extensionTopChartMap U V).left.left ≫ (⊤ : U.left.Opens).ι = representedChartHom U V := by
  simpa only [representedChartHom_open] using representedChartHom_naturality U (extensionTopChartMap U V)

theorem extensionTopChartRingHom_eq (U : Over S) (V : smallEtaleSite (ofOver U)) :
    extensionChartRingHom U ⊤ (extensionTopChartMap U V) = (representedChartHom U V).appTop.hom := by
  rw [← extensionTopChartMap_comp_ι U V]
  ext r
  change (extensionTopChartMap U V).left.left.appTop.hom
    ((@Scheme.restrictFunctorΓ U.left).inv.app (Opposite.op ⊤) r) = _
  rw [Scheme.Hom.comp_appTop]
  change (extensionTopChartMap U V).left.left.appTop.hom
      ((@Scheme.restrictFunctorΓ U.left).inv.app (Opposite.op ⊤) r) =
    (extensionTopChartMap U V).left.left.appTop.hom ((⊤ : U.left.Opens).ι.appTop.hom r)
  apply congrArg (extensionTopChartMap U V).left.left.appTop.hom
  have he : (@Scheme.restrictFunctorΓ U.left).inv.app (Opposite.op ⊤) =
      (⊤ : U.left.Opens).ι.appTop := by
    rw [Scheme.Opens.ι_appTop]
    rfl
  exact congrArg (fun f ↦ f.hom r) he

def extensionTopChartSection (U : Over S) (M : U.left.Modules) (V : smallEtaleSite (ofOver U)) :
    Scheme.Modules.PullbackSections.sectionModule M ⟶
      (ModuleCat.restrictScalars (representedChartHom U V).appTop.hom).obj
        (((extension U).obj M).val.obj (Opposite.op V)) := by
  letI : Module Γ(U.left, ⊤) (((extension U).obj M).val.obj (Opposite.op V)) :=
    Module.compHom _ (representedChartHom U V).appTop.hom
  let A := Scheme.Modules.PullbackSections.sectionModule M
  let B := (ModuleCat.restrictScalars (representedChartHom U V).appTop.hom).obj
    (((extension U).obj M).val.obj (Opposite.op V))
  exact @ModuleCat.ofHom Γ(U.left, ⊤) _ A B
    A.isAddCommGroup A.isModule B.isAddCommGroup B.isModule
    { toFun := fun m ↦ (extensionChartSection U M ⊤ (extensionTopChartMap U V)).hom m
      map_add' := (extensionChartSection U M ⊤ (extensionTopChartMap U V)).hom.map_add
      map_smul' := fun a m ↦ by
        change (extensionChartSection U M ⊤ (extensionTopChartMap U V)).hom (a • m) =
          (representedChartHom U V).appTop.hom a • _
        rw [← extensionTopChartRingHom_eq U V]
        exact (extensionChartSection U M ⊤ (extensionTopChartMap U V)).hom.map_smul a m }

@[simp] theorem extensionTopChartSection_apply (U : Over S) (M : U.left.Modules)
    (V : smallEtaleSite (ofOver U)) (m : Scheme.Modules.PullbackSections.sectionModule M) :
    (extensionTopChartSection U M V).hom m =
      (extensionChartSection U M ⊤ (extensionTopChartMap U V)).hom m := rfl

def extensionTopChartTensorMap (U : Over S) (M : U.left.Modules) (V : smallEtaleSite (ofOver U)) :
    (ModuleCat.extendScalars (representedChartHom U V).appTop.hom).obj
      (Scheme.Modules.PullbackSections.sectionModule M) ⟶
        ((extension U).obj M).val.obj (Opposite.op V) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (representedChartHom U V).appTop.hom (extensionTopChartSection U M V)

theorem extensionTopChartTensorMap_tmul (U : Over S) (M : U.left.Modules) (V : smallEtaleSite (ofOver U))
    (r : Γ(V.left.left, ⊤)) (m : Scheme.Modules.PullbackSections.sectionModule M) :
    (extensionTopChartTensorMap U M V).hom (r ⊗ₜ[Γ(U.left, ⊤), (representedChartHom U V).appTop.hom] m) =
      r • (extensionTopChartSection U M V).hom m := by
  letI : Module Γ(U.left, ⊤) Γ(V.left.left, ⊤) :=
    Module.compHom _ (representedChartHom U V).appTop.hom
  letI : Module Γ(U.left, ⊤) (((extension U).obj M).val.obj (Opposite.op V)) :=
    Module.compHom _ (representedChartHom U V).appTop.hom
  unfold extensionTopChartTensorMap
  erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
    TensorProduct.lift.tmul]
  rfl

/-- The reverse comparison on actual affine-chart sections over an affine base.
The tensor inverse is the explicit tilde--Γ inverse of the scheme pullback comparison. -/
def representedModuleToExtensionAffineApp (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    (V : smallEtaleSite (ofOver U)) [IsAffine U.left] [IsAffine V.left.left] :
    (representedModule U M hM).val.obj (Opposite.op V) ⟶
      ((extension U).obj M).val.obj (Opposite.op V) :=
  (representedModuleAffineTensorIso U M hM V).inv ≫ extensionTopChartTensorMap U M V

theorem representedModuleToExtensionAffineApp_tmul (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    (V : smallEtaleSite (ofOver U)) [IsAffine U.left] [IsAffine V.left.left]
    (r : Γ(V.left.left, ⊤)) (m : Scheme.Modules.PullbackSections.sectionModule M) :
    (representedModuleToExtensionAffineApp U M hM V).hom
      ((representedModuleAffineTensorIso U M hM V).hom.hom
        (r ⊗ₜ[Γ(U.left, ⊤), (representedChartHom U V).appTop.hom] m)) =
      r • (extensionTopChartSection U M V).hom m := by
  change (extensionTopChartTensorMap U M V).hom
    ((representedModuleAffineTensorIso U M hM V).inv.hom
      ((representedModuleAffineTensorIso U M hM V).hom.hom _)) = _
  have ht := congrArg (fun k ↦ k.hom
      (r ⊗ₜ[Γ(U.left, ⊤), (representedChartHom U V).appTop.hom] m))
    (representedModuleAffineTensorIso U M hM V).hom_inv_id
  exact (congrArg (extensionTopChartTensorMap U M V).hom ht).trans (extensionTopChartTensorMap_tmul U M V r m)

theorem extensionTopChartSection_refine (U : Over S) (M : U.left.Modules)
    {V W : smallEtaleSite (ofOver U)} (i : V ⟶ W)
    (m : Scheme.Modules.PullbackSections.sectionModule M) :
    (((extension U).obj M).val.map i.op).hom ((extensionTopChartSection U M W).hom m) =
      (extensionTopChartSection U M V).hom m := by
  change (((extension U).obj M).val.map i.op).hom
      ((extensionChartSection U M ⊤ (extensionTopChartMap U W)).hom m) =
    (extensionChartSection U M ⊤ (extensionTopChartMap U V)).hom m
  rw [extensionChartSection_refine]
  have h : i ≫ extensionTopChartMap U W = extensionTopChartMap U V :=
    (ordinarySiteTopIsTerminal U).hom_ext _ _
  rw [h]

theorem representedModuleToExtensionAffineApp_smul_pullback (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    (V : smallEtaleSite (ofOver U)) [IsAffine U.left] [IsAffine V.left.left]
    (r : Γ(V.left.left, ⊤)) (m : Scheme.Modules.PullbackSections.sectionModule M) :
    (representedModuleToExtensionAffineApp U M hM V).hom
        (r • (Scheme.Modules.globalSectionsPullback (representedChartHom U V) M).hom m) =
      r • (extensionTopChartSection U M V).hom m := by
  rw [← representedModuleAffineTensorIso_tmul U M hM V]
  exact representedModuleToExtensionAffineApp_tmul U M hM V r m

theorem representedModuleToExtensionAffineApp_refine (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    {V W : smallEtaleSite (ofOver U)} (i : V ⟶ W)
    [IsAffine U.left] [IsAffine V.left.left] [IsAffine W.left.left]
    (s : (representedModule U M hM).val.obj (Opposite.op W)) :
    (((extension U).obj M).val.map i.op).hom ((representedModuleToExtensionAffineApp U M hM W).hom s) =
      (representedModuleToExtensionAffineApp U M hM V).hom ((representedModuleMap U M i.op).hom s) := by
  let t := (representedModuleAffineTensorIso U M hM W).inv.hom s
  have hs : (representedModuleAffineTensorIso U M hM W).hom.hom t = s :=
    congrArg (fun f ↦ f.hom s) (representedModuleAffineTensorIso U M hM W).inv_hom_id
  rw [← hs]
  induction t using TensorProduct.induction_on with
  | zero =>
      rw [(representedModuleAffineTensorIso U M hM W).hom.hom.map_zero,
        (representedModuleToExtensionAffineApp U M hM W).hom.map_zero, (((extension U).obj M).val.map i.op).hom.map_zero,
        (representedModuleMap U M i.op).hom.map_zero, (representedModuleToExtensionAffineApp U M hM V).hom.map_zero]
  | tmul r m =>
      rw [representedModuleToExtensionAffineApp_tmul, representedModuleAffineTensorIso_refine,
        representedModuleToExtensionAffineApp_smul_pullback, PresheafOfModules.map_smul, extensionTopChartSection_refine]
      rfl
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy


/-- Type-valued sheaf underlying the original extension, without a QCoh assumption. -/
def extensionUnderlyingTypeSheaf (U : Over S) (M : U.left.Modules) :
    Sheaf (smallEtaleTopology (ofOver U)) (Type u) := by
  letI : PreservesLimitsOfSize.{u, u + 1} (forget AddCommGrpCat.{u}) :=
    AddCommGrpCat.forget_preservesLimitsOfSize
  exact ⟨((extension U).obj M).val.presheaf ⋙ forget AddCommGrpCat,
    Presheaf.isSheaf_comp_of_isSheaf _ _ (forget AddCommGrpCat.{u})
      ((extension U).obj M).isSheaf⟩

set_option maxHeartbeats 800000 in
/-- The affine components form a natural transformation with their specified values. -/
def representedModuleToExtensionAffineNatTrans (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    [IsAffine U.left] :
    (affineEtaleInclusion (ofOver U)).op ⋙
        ((representedModule U M hM).val.presheaf ⋙ forget AddCommGrpCat) ⟶
      (affineEtaleInclusion (ofOver U)).op ⋙ (extensionUnderlyingTypeSheaf U M).obj where
  app V := TypeCat.ofHom (fun x ↦ (representedModuleToExtensionAffineApp U M hM V.unop.obj).hom x)
  naturality V W i := by
    ext x
    change (representedModuleToExtensionAffineApp U M hM W.unop.obj).hom
        ((representedModuleMap U M i.unop.hom.op).hom x) =
      (((extension U).obj M).val.map i.unop.hom.op).hom
        ((representedModuleToExtensionAffineApp U M hM V.unop.obj).hom x)
    exact (representedModuleToExtensionAffineApp_refine U M hM i.unop.hom x).symm

/-- The dense-basis lift uses only the extension sheaf's unique amalgamation. -/
def representedModuleToExtensionUnderlyingOfAffine (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    [IsAffine U.left] :
    (representedModule U M hM).val.presheaf ⋙ forget AddCommGrpCat ⟶
      (extensionUnderlyingTypeSheaf U M).obj :=
  Functor.IsCoverDense.sheafHom (G := affineEtaleInclusion (ofOver U))
    (ℱ' := extensionUnderlyingTypeSheaf U M) (representedModuleToExtensionAffineNatTrans U M hM)

theorem representedModuleToExtensionUnderlyingOfAffine_apply (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    [IsAffine U.left] (V : affineEtaleSite (ofOver U))
    (x : (representedModule U M hM).val.obj (Opposite.op V.obj)) :
    (representedModuleToExtensionUnderlyingOfAffine U M hM).app (Opposite.op V.obj) x = (representedModuleToExtensionAffineApp U M hM V.obj).hom x :=
  congrArg (fun k ↦ k.app (Opposite.op V) x)
    (Functor.IsCoverDense.sheafHom_restrict_eq (G := affineEtaleInclusion (ofOver U))
      (ℱ' := extensionUnderlyingTypeSheaf U M) (representedModuleToExtensionAffineNatTrans U M hM))


def representedModuleToExtensionSectionOfAffine (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    [IsAffine U.left] (V : (smallEtaleSite (ofOver U))ᵒᵖ)
    (x : (representedModule U M hM).val.obj V) : ((extension U).obj M).val.obj V :=
  (representedModuleToExtensionUnderlyingOfAffine U M hM).app V x

theorem representedModuleToExtensionSectionOfAffine_apply (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    [IsAffine U.left] (V : affineEtaleSite (ofOver U))
    (x : (representedModule U M hM).val.obj (Opposite.op V.obj)) :
    representedModuleToExtensionSectionOfAffine U M hM (Opposite.op V.obj) x = (representedModuleToExtensionAffineApp U M hM V.obj).hom x :=
  representedModuleToExtensionUnderlyingOfAffine_apply U M hM V x

theorem representedModuleToExtensionSectionOfAffine_naturality (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    [IsAffine U.left] {V W : (smallEtaleSite (ofOver U))ᵒᵖ} (i : V ⟶ W)
    (x : (representedModule U M hM).val.obj V) :
    (((extension U).obj M).val.map i).hom (representedModuleToExtensionSectionOfAffine U M hM V x) =
      representedModuleToExtensionSectionOfAffine U M hM W (((representedModule U M hM).val.map i).hom x) :=
  (NatTrans.naturality_apply (representedModuleToExtensionUnderlyingOfAffine U M hM) i x).symm

set_option maxHeartbeats 800000 in
theorem representedModuleToExtensionSectionOfAffine_add (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    [IsAffine U.left] (V : (smallEtaleSite (ofOver U))ᵒᵖ)
    (x y : (representedModule U M hM).val.obj V) :
    representedModuleToExtensionSectionOfAffine U M hM V (x + y) =
      representedModuleToExtensionSectionOfAffine U M hM V x + representedModuleToExtensionSectionOfAffine U M hM V y := by
  apply Functor.IsCoverDense.ext (affineEtaleInclusion (ofOver U)) (extensionUnderlyingTypeSheaf U M) V.unop
  intro W i
  change W.obj ⟶ V.unop at i
  change (((extension U).obj M).val.map i.op).hom _ =
    (((extension U).obj M).val.map i.op).hom _
  rw [representedModuleToExtensionSectionOfAffine_naturality, map_add, representedModuleToExtensionSectionOfAffine_apply U M hM W,
    (representedModuleToExtensionAffineApp U M hM W.obj).hom.map_add,
    (((extension U).obj M).val.map i.op).hom.map_add,
    representedModuleToExtensionSectionOfAffine_naturality, representedModuleToExtensionSectionOfAffine_naturality,
    representedModuleToExtensionSectionOfAffine_apply U M hM W, representedModuleToExtensionSectionOfAffine_apply U M hM W]

set_option maxHeartbeats 800000 in
theorem representedModuleToExtensionSectionOfAffine_smul (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    [IsAffine U.left] (V : (smallEtaleSite (ofOver U))ᵒᵖ)
    (r : (structureSheaf (ofOver U)).obj.obj V)
    (x : (representedModule U M hM).val.obj V) :
    representedModuleToExtensionSectionOfAffine U M hM V (r • x) = r • representedModuleToExtensionSectionOfAffine U M hM V x := by
  apply Functor.IsCoverDense.ext (affineEtaleInclusion (ofOver U)) (extensionUnderlyingTypeSheaf U M) V.unop
  intro W i
  change W.obj ⟶ V.unop at i
  change (((extension U).obj M).val.map i.op).hom _ =
    (((extension U).obj M).val.map i.op).hom _
  rw [representedModuleToExtensionSectionOfAffine_naturality, PresheafOfModules.map_smul,
    representedModuleToExtensionSectionOfAffine_apply U M hM W, PresheafOfModules.map_smul,
    representedModuleToExtensionSectionOfAffine_naturality, representedModuleToExtensionSectionOfAffine_apply U M hM W]
  exact (representedModuleToExtensionAffineApp U M hM W.obj).hom.map_smul _ _

/-- Dense affine-chart gluing with all section values fixed by the local tensor formula. -/
def representedModuleToExtensionOfAffine (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    [IsAffine U.left] : representedModule U M hM ⟶ (extension U).obj M where
  val := {
    app := fun V ↦ by
      let A := (representedModule U M hM).val.obj V
      let B := ((extension U).obj M).val.obj V
      exact @ModuleCat.ofHom ((structureSheaf (ofOver U)).obj.obj V) _ A B
        A.isAddCommGroup A.isModule B.isAddCommGroup B.isModule {
          toFun := representedModuleToExtensionSectionOfAffine U M hM V
          map_add' := representedModuleToExtensionSectionOfAffine_add U M hM V
          map_smul' := representedModuleToExtensionSectionOfAffine_smul U M hM V }
    naturality := by
      intro V W i
      ext x
      exact (representedModuleToExtensionSectionOfAffine_naturality U M hM i x).symm }

theorem representedModuleToExtensionOfAffine_apply (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    [IsAffine U.left] (V : affineEtaleSite (ofOver U))
    (x : (representedModule U M hM).val.obj (Opposite.op V.obj)) :
    ((representedModuleToExtensionOfAffine U M hM).val.app (Opposite.op V.obj)).hom x =
      (representedModuleToExtensionAffineApp U M hM V.obj).hom x :=
  representedModuleToExtensionUnderlyingOfAffine_apply U M hM V x

theorem representedModuleToExtensionOfAffine_tmul (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    (V : smallEtaleSite (ofOver U)) [IsAffine U.left] [IsAffine V.left.left]
    (r : Γ(V.left.left, ⊤)) (m : Scheme.Modules.PullbackSections.sectionModule M) :
    ((representedModuleToExtensionOfAffine U M hM).val.app (Opposite.op V)).hom
      ((representedModuleAffineTensorIso U M hM V).hom.hom
        (r ⊗ₜ[Γ(U.left, ⊤), (representedChartHom U V).appTop.hom] m)) =
      r • (extensionChartSection U M ⊤ (extensionTopChartMap U V)).hom m := by
  exact (representedModuleToExtensionOfAffine_apply U M hM ⟨V, (inferInstance : IsAffine V.left.left)⟩ _).trans
    (representedModuleToExtensionAffineApp_tmul U M hM V r m)
end AffineComparison

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme


namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

open DerivedQCoh.SchemeRestriction

section AffineOpenComparison
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}}

/-- The underlying chart morphism, with its open-subscheme target exposed. -/
def extensionOpenChartHom (U : Over S) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) : V.left.left ⟶ W.toScheme :=
  j.left.left

/-- On a chart over an open, the recovered structure map factors through that open. -/
theorem representedChartHom_overOpen (U : Over S) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) :
    (extensionOpenChartHom U W j) ≫ W.ι = representedChartHom U V := by
  change j.left.left ≫ W.ι = representedChartHom U V
  simpa only [representedChartHom_open] using representedChartHom_naturality U j

/-- Actual pullback modules on a chart, transported to the restriction on the base open.
All inverse maps are fields of the specified pullback/restriction isomorphisms. -/
def representedModuleOpenChartIso (U : Over S) (M : U.left.Modules) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) :
    representedModuleOnChart U M V ≅
      (Scheme.Modules.pullback (extensionOpenChartHom U W j)).obj ((Scheme.Modules.restrictFunctor W.ι).obj M) :=
  (Scheme.Modules.pullbackCongr (representedChartHom_naturality U j).symm).app M ≪≫
    (Scheme.Modules.pullbackComp (extensionOpenChartHom U W j)
      (representedChartHom U ((schemeEtaleRingedHom U).base.obj
        ((smallEtaleToOpensRingedHom U.left).base.obj W)))).symm.app M ≪≫
    (Scheme.Modules.pullback (extensionOpenChartHom U W j)).mapIso
      ((Scheme.Modules.pullbackCongr (representedChartHom_open U W)).app M ≪≫
        (Scheme.Modules.restrictFunctorIsoPullback W.ι).symm.app M)

/-- The same transport on the actual represented-module section module. -/
def representedModuleOpenChartSectionsIso (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) :
    (representedModule U M hM).val.obj (Opposite.op V) ≅
      Scheme.Modules.PullbackSections.sectionModule
        ((Scheme.Modules.pullback (extensionOpenChartHom U W j)).obj ((Scheme.Modules.restrictFunctor W.ι).obj M)) where
  hom := ((representedModuleOpenChartIso U M W j).hom.val.app (Opposite.op ⊤))
  inv := ((representedModuleOpenChartIso U M W j).inv.val.app (Opposite.op ⊤))
  hom_inv_id := congrArg (fun f ↦ f.val.app (Opposite.op ⊤))
    (representedModuleOpenChartIso U M W j).hom_inv_id
  inv_hom_id := congrArg (fun f ↦ f.val.app (Opposite.op ⊤))
    (representedModuleOpenChartIso U M W j).inv_hom_id

/-- Return a section of the restricted module on the whole open subscheme to the
original section on the ambient open. -/
def extensionOpenSection (U : Over S) (M : U.left.Modules) (W : U.left.Opens) :
    Scheme.Modules.PullbackSections.sectionModule ((Scheme.Modules.restrictFunctor W.ι).obj M) →+
      M.val.obj (Opposite.op W) :=
  (M.presheaf.map (eqToHom W.ι_image_top.symm).op).hom.comp
    (M.restrictAppIso W.ι ⊤).hom.hom

set_option maxHeartbeats 800000 in
/-- The section identification uses the inverse open-coefficient isomorphism. -/
theorem extensionOpenSection_smul (U : Over S) (M : U.left.Modules) (W : U.left.Opens)
    (a : Γ(W.toScheme, ⊤))
    (s : Scheme.Modules.PullbackSections.sectionModule ((Scheme.Modules.restrictFunctor W.ι).obj M)) :
    extensionOpenSection U M W (a • s) =
      ((@Scheme.restrictFunctorΓ U.left).hom.app (Opposite.op W) a) •
        extensionOpenSection U M W s := by
  change M.presheaf.map _ ((M.restrictAppIso W.ι ⊤).hom (a • s)) = _
  rw [Scheme.Modules.smul_restrictAppIso_hom_apply, M.map_smul]
  congr 1
  rw [Scheme.Opens.ι_appIso]
  rfl

set_option maxHeartbeats 800000 in
/-- Unit sections with coefficients expressed on the open subscheme. -/
def extensionOpenChartSectionAdd (U : Over S) (M : U.left.Modules) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) :
    Scheme.Modules.PullbackSections.sectionModule ((Scheme.Modules.restrictFunctor W.ι).obj M) →+
      ((extension U).obj M).val.obj (Opposite.op V) :=
  { toFun := fun s ↦ (extensionChartSection U M W j).hom (extensionOpenSection U M W s)
    map_zero' := by rw [map_zero, map_zero]
    map_add' := by intro s t; rw [map_add, map_add] }

/-- The open-subscheme unit section is balanced with the chart coefficient map. -/
theorem extensionOpenChartSectionAdd_smul (U : Over S) (M : U.left.Modules) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W))
    (a : Γ(W.toScheme, ⊤))
    (s : Scheme.Modules.PullbackSections.sectionModule ((Scheme.Modules.restrictFunctor W.ι).obj M)) :
    extensionOpenChartSectionAdd U M W j (a • s) =
      (extensionOpenChartHom U W j).appTop.hom a • extensionOpenChartSectionAdd U M W j s := by
  change (extensionChartSection U M W j).hom (extensionOpenSection U M W (a • s)) = _
  rw [extensionOpenSection_smul, (extensionChartSection U M W j).hom.map_smul]
  change extensionChartRingHom U W j
      ((@Scheme.restrictFunctorΓ U.left).hom.app (Opposite.op W) a) •
        ((extensionChartSection U M W j).hom (extensionOpenSection U M W s)) =
    (extensionOpenChartHom U W j).appTop.hom a •
        ((extensionChartSection U M W j).hom (extensionOpenSection U M W s))
  rw [extensionChartRingHom_apply]
  have h := CategoryTheory.congr_fun
    ((@Scheme.restrictFunctorΓ U.left).hom_inv_id_app (Opposite.op W)) a
  change (@Scheme.restrictFunctorΓ U.left).inv.app (Opposite.op W)
    ((@Scheme.restrictFunctorΓ U.left).hom.app (Opposite.op W) a) = a at h
  change (extensionOpenChartHom U W j).appTop.hom
    ((@Scheme.restrictFunctorΓ U.left).inv.app (Opposite.op W)
      ((@Scheme.restrictFunctorΓ U.left).hom.app (Opposite.op W) a)) • _ = _
  rw [h]

set_option maxHeartbeats 800000 in
/-- The balanced section map, bundled as a morphism of modules over the open's ring. -/
def extensionOpenChartSection (U : Over S) (M : U.left.Modules) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) :
    Scheme.Modules.PullbackSections.sectionModule ((Scheme.Modules.restrictFunctor W.ι).obj M) ⟶
      (ModuleCat.restrictScalars (extensionOpenChartHom U W j).appTop.hom).obj
        (((extension U).obj M).val.obj (Opposite.op V)) := by
  let A := Scheme.Modules.PullbackSections.sectionModule ((Scheme.Modules.restrictFunctor W.ι).obj M)
  let B := (ModuleCat.restrictScalars (extensionOpenChartHom U W j).appTop.hom).obj
    (((extension U).obj M).val.obj (Opposite.op V))
  exact @ModuleCat.ofHom _ _ A B A.isAddCommGroup A.isModule B.isAddCommGroup B.isModule
    { toFun := extensionOpenChartSectionAdd U M W j
      map_add' := (extensionOpenChartSectionAdd U M W j).map_add
      map_smul' := extensionOpenChartSectionAdd_smul U M W j }

/-- The original unit tensor pairing, in the open-subscheme coefficient presentation. -/
def extensionOpenChartTensorMap (U : Over S) (M : U.left.Modules) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) :
    (ModuleCat.extendScalars (extensionOpenChartHom U W j).appTop.hom).obj
      (Scheme.Modules.PullbackSections.sectionModule ((Scheme.Modules.restrictFunctor W.ι).obj M)) ⟶
        ((extension U).obj M).val.obj (Opposite.op V) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (extensionOpenChartHom U W j).appTop.hom (extensionOpenChartSection U M W j)

@[simp] theorem extensionOpenChartTensorMap_tmul (U : Over S) (M : U.left.Modules)
    (W : U.left.Opens) {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W))
    (r : Γ(V.left.left, ⊤))
    (s : Scheme.Modules.PullbackSections.sectionModule ((Scheme.Modules.restrictFunctor W.ι).obj M)) :
    (extensionOpenChartTensorMap U M W j).hom
      (r ⊗ₜ[Γ(W.toScheme, ⊤), (extensionOpenChartHom U W j).appTop.hom] s) =
      (extensionChartTensorMap U M W j).hom
        (r ⊗ₜ[Γ(U.left, W), extensionChartRingHom U W j] extensionOpenSection U M W s) := by
  rw [extensionChartTensorMap_tmul]
  letI : Module Γ(W.toScheme, ⊤) Γ(V.left.left, ⊤) := Module.compHom _ (extensionOpenChartHom U W j).appTop.hom
  letI : Module Γ(W.toScheme, ⊤) (((extension U).obj M).val.obj (Opposite.op V)) :=
    Module.compHom _ (extensionOpenChartHom U W j).appTop.hom
  unfold extensionOpenChartTensorMap
  erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
    TensorProduct.lift.tmul]
  rfl

/-- A reverse component on an affine chart over an affine open of an arbitrary base.
Its source is the actual represented-module section module; the tensor inverse is
applied only after the displayed pullback transport. -/
def representedModuleToExtensionOpenAffineApp (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (W : U.left.Opens) [IsAffine W.toScheme]
    {V : smallEtaleSite (ofOver U)} [IsAffine V.left.left]
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) :
    (representedModule U M hM).val.obj (Opposite.op V) ⟶
      ((extension U).obj M).val.obj (Opposite.op V) := by
  letI := hM
  letI := Scheme.Modules.isQuasicoherent_restrictFunctor W.ι M
  exact (representedModuleOpenChartSectionsIso U M hM W j).hom ≫
    Scheme.Modules.PullbackSections.sectionsToTensor (extensionOpenChartHom U W j)
      ((Scheme.Modules.restrictFunctor W.ι).obj M) ≫ extensionOpenChartTensorMap U M W j


/-- On a tensor generator in the open-subscheme presentation, the reverse component
is precisely scalar multiplication of the restricted original unit section. -/
@[simp] theorem representedModuleToExtensionOpenAffineApp_tmul
    (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    (W : U.left.Opens) [IsAffine W.toScheme]
    {V : smallEtaleSite (ofOver U)} [IsAffine V.left.left]
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W))
    (r : Γ(V.left.left, ⊤))
    (s : Scheme.Modules.PullbackSections.sectionModule ((Scheme.Modules.restrictFunctor W.ι).obj M)) :
    (representedModuleToExtensionOpenAffineApp U M hM W j).hom
      ((representedModuleOpenChartSectionsIso U M hM W j).inv.hom
        (r • (Scheme.Modules.globalSectionsPullback (extensionOpenChartHom U W j)
          ((Scheme.Modules.restrictFunctor W.ι).obj M)).hom s)) =
      r • (extensionChartSection U M W j).hom (extensionOpenSection U M W s) := by
  letI := hM
  letI := Scheme.Modules.isQuasicoherent_restrictFunctor W.ι M
  change (extensionOpenChartTensorMap U M W j).hom
    ((Scheme.Modules.PullbackSections.sectionsToTensor (extensionOpenChartHom U W j)
      ((Scheme.Modules.restrictFunctor W.ι).obj M)).hom
        ((representedModuleOpenChartSectionsIso U M hM W j).hom.hom
          ((representedModuleOpenChartSectionsIso U M hM W j).inv.hom _))) = _
  rw [show (representedModuleOpenChartSectionsIso U M hM W j).hom.hom
      ((representedModuleOpenChartSectionsIso U M hM W j).inv.hom
        (r • (Scheme.Modules.globalSectionsPullback (extensionOpenChartHom U W j)
          ((Scheme.Modules.restrictFunctor W.ι).obj M)).hom s)) =
        r • (Scheme.Modules.globalSectionsPullback (extensionOpenChartHom U W j)
          ((Scheme.Modules.restrictFunctor W.ι).obj M)).hom s from
    ConcreteCategory.congr_hom (representedModuleOpenChartSectionsIso U M hM W j).inv_hom_id _]
  rw [Scheme.Modules.PullbackSections.sectionsToTensor_smul_pullback,
    extensionOpenChartTensorMap_tmul U M W j r s, extensionChartTensorMap_tmul]


/-- Tensor coordinates for the actual represented sections above an affine base open. -/
def representedModuleOpenAffineTensorIso (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (W : U.left.Opens) [IsAffine W.toScheme]
    {V : smallEtaleSite (ofOver U)} [IsAffine V.left.left]
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) :
    (ModuleCat.extendScalars (extensionOpenChartHom U W j).appTop.hom).obj
      (Scheme.Modules.PullbackSections.sectionModule ((Scheme.Modules.restrictFunctor W.ι).obj M)) ≅
        (representedModule U M hM).val.obj (Opposite.op V) := by
  letI := hM
  letI := Scheme.Modules.isQuasicoherent_restrictFunctor W.ι M
  exact Scheme.Modules.PullbackSections.affineTensorIso (extensionOpenChartHom U W j)
    ((Scheme.Modules.restrictFunctor W.ι).obj M) ≪≫
      (representedModuleOpenChartSectionsIso U M hM W j).symm

/-- Inverse transport from ambient-open sections to sections on the open subscheme. -/
def extensionOpenSectionAddIso (U : Over S) (M : U.left.Modules) (W : U.left.Opens) :=
  M.restrictAppIso W.ι ⊤ ≪≫ M.presheaf.mapIso (eqToIso W.ι_image_top.symm).op

/-- The genuine represented section corresponding to a local tensor generator. -/
def representedModuleOpenChartGenerator (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W))
    (r : Γ(V.left.left, ⊤)) (s : M.val.obj (Opposite.op W)) :
    (representedModule U M hM).val.obj (Opposite.op V) :=
  (representedModuleOpenChartSectionsIso U M hM W j).inv.hom
    (r • (Scheme.Modules.globalSectionsPullback (extensionOpenChartHom U W j)
      ((Scheme.Modules.restrictFunctor W.ι).obj M)).hom
        ((extensionOpenSectionAddIso U M W).inv s))

@[simp] theorem representedModuleToExtensionOpenAffineApp_generator
    (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    (W : U.left.Opens) [IsAffine W.toScheme]
    {V : smallEtaleSite (ofOver U)} [IsAffine V.left.left]
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W))
    (r : Γ(V.left.left, ⊤)) (s : M.val.obj (Opposite.op W)) :
    (representedModuleToExtensionOpenAffineApp U M hM W j).hom
      (representedModuleOpenChartGenerator U M hM W j r s) =
      r • (extensionChartSection U M W j).hom s := by
  rw [representedModuleOpenChartGenerator, representedModuleToExtensionOpenAffineApp_tmul]
  change r • (extensionChartSection U M W j).hom
    ((extensionOpenSectionAddIso U M W).hom ((extensionOpenSectionAddIso U M W).inv s)) = _
  rw [Iso.inv_hom_id_apply]

set_option maxHeartbeats 1600000 in
/-- The tensor chart evaluates on a pure tensor as the actual transported generator. -/
theorem representedModuleOpenAffineTensorIso_tmul (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (W : U.left.Opens) [IsAffine W.toScheme]
    {V : smallEtaleSite (ofOver U)} [IsAffine V.left.left]
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W))
    (r : Γ(V.left.left, ⊤))
    (s : Scheme.Modules.PullbackSections.sectionModule ((Scheme.Modules.restrictFunctor W.ι).obj M)) :
    (representedModuleOpenAffineTensorIso U M hM W j).hom.hom
      (r ⊗ₜ[Γ(W.toScheme, ⊤), (extensionOpenChartHom U W j).appTop.hom] s) =
      representedModuleOpenChartGenerator U M hM W j r (extensionOpenSection U M W s) := by
  letI := hM
  letI := Scheme.Modules.isQuasicoherent_restrictFunctor W.ι M
  change (representedModuleOpenChartSectionsIso U M hM W j).inv.hom
      ((Scheme.Modules.PullbackSections.tensorToSections (extensionOpenChartHom U W j)
        ((Scheme.Modules.restrictFunctor W.ι).obj M)).hom _) = _
  rw [Scheme.Modules.PullbackSections.tensorToSections_tmul (extensionOpenChartHom U W j)
    ((Scheme.Modules.restrictFunctor W.ι).obj M) r s]
  unfold representedModuleOpenChartGenerator
  change _ = (representedModuleOpenChartSectionsIso U M hM W j).inv.hom
    (r • (Scheme.Modules.globalSectionsPullback (extensionOpenChartHom U W j)
      ((Scheme.Modules.restrictFunctor W.ι).obj M)).hom
        ((extensionOpenSectionAddIso U M W).inv ((extensionOpenSectionAddIso U M W).hom s)))
  rw [Iso.hom_inv_id_apply]

set_option maxHeartbeats 800000 in
/-- Pulling a restricted section back through the displayed transport is the actual
represented-module restriction from the open chart. -/
theorem representedModuleOpenChartSectionsIso_inv_pullback
    (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W))
    (m : Scheme.Modules.PullbackSections.sectionModule ((Scheme.Modules.restrictFunctor W.ι).obj M)) :
    (representedModuleOpenChartSectionsIso U M hM W j).inv.hom
      ((Scheme.Modules.globalSectionsPullback (extensionOpenChartHom U W j)
        ((Scheme.Modules.restrictFunctor W.ι).obj M)).hom m) =
      (representedModuleMap U M j.op).hom
        ((((Scheme.Modules.pullbackCongr (representedChartHom_open U W)).inv.app M).app ⊤)
          ((((Scheme.Modules.restrictFunctorIsoPullback W.ι).hom.app M).app ⊤) m)) := by
  let e := (Scheme.Modules.pullbackCongr (representedChartHom_open U W)).app M ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback W.ι).symm.app M
  have hn := congrArg (fun k ↦ (k.app ⊤).hom m)
    ((Scheme.Modules.pullbackPushforwardAdjunction (extensionOpenChartHom U W j)).unit.naturality e.inv)
  change ((representedModuleTransition U M j).app ⊤)
    ((((Scheme.Modules.pullback (extensionOpenChartHom U W j)).map e.inv).app ⊤)
      ((Scheme.Modules.globalSectionsPullback (extensionOpenChartHom U W j)
        ((Scheme.Modules.restrictFunctor W.ι).obj M)).hom m)) =
      ((representedModuleTransition U M j).app ⊤)
        ((Scheme.Modules.globalSectionsPullback (extensionOpenChartHom U W j)
          (representedModuleOnChart U M ((schemeEtaleRingedHom U).base.obj
            ((smallEtaleToOpensRingedHom U.left).base.obj W)))).hom ((e.inv.app ⊤) m))
  exact congrArg ((representedModuleTransition U M j).app ⊤) hn.symm

set_option maxHeartbeats 3200000 in
/-- The transported generator is the restriction of the canonical open comparison's
inverse section, multiplied by its chart coefficient. -/
theorem representedModuleOpenChartGenerator_eq_map (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W))
    (r : Γ(V.left.left, ⊤)) (s : M.val.obj (Opposite.op W)) :
    representedModuleOpenChartGenerator U M hM W j r s =
      r • (representedModuleMap U M j.op).hom
        (((representedModuleToSchemeIso U M hM).inv.val.app (Opposite.op W)).hom s) := by
  let m := (extensionOpenSectionAddIso U M W).inv s
  have hm := representedModuleOpenChartSectionsIso_inv_pullback U M hM W j m
  have hs :
      (((Scheme.Modules.pullbackCongr (representedChartHom_open U W)).inv.app M).app ⊤)
        ((((Scheme.Modules.restrictFunctorIsoPullback W.ι).hom.app M).app ⊤) m) =
        (((representedModuleToSchemeIso U M hM).inv.val.app (Opposite.op W)).hom s) := by
    rw [representedModuleToSchemeIso_inv_app]
    rfl
  calc
    _ = r • (representedModuleOpenChartSectionsIso U M hM W j).inv.hom
        ((Scheme.Modules.globalSectionsPullback (extensionOpenChartHom U W j)
          ((Scheme.Modules.restrictFunctor W.ι).obj M)).hom m) :=
      (representedModuleOpenChartSectionsIso U M hM W j).inv.hom.map_smul r _
    _ = r • (representedModuleMap U M j.op).hom
        ((((Scheme.Modules.pullbackCongr (representedChartHom_open U W)).inv.app M).app ⊤)
          ((((Scheme.Modules.restrictFunctorIsoPullback W.ι).hom.app M).app ⊤) m)) :=
      congrArg (fun x ↦ r • x) hm
    _ = _ := congrArg (fun x ↦ r • (representedModuleMap U M j.op).hom x) hs

set_option maxHeartbeats 1600000 in
/-- Coherence of the specified pullback transport with refinement of the chart.
This concerns genuine represented sections, before any extension tensor pairing. -/
theorem representedModuleOpenChartGenerator_refine (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (W : U.left.Opens)
    {V V' : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) (i : V' ⟶ V)
    (r : Γ(V.left.left, ⊤)) (s : M.val.obj (Opposite.op W)) :
    (representedModuleMap U M i.op).hom (representedModuleOpenChartGenerator U M hM W j r s) =
      representedModuleOpenChartGenerator U M hM W (i ≫ j) (i.left.left.appTop.hom r) s := by
  rw [representedModuleOpenChartGenerator_eq_map, representedModuleOpenChartGenerator_eq_map]
  change (((representedModule U M hM).val.map i.op).hom
    (r • (representedModuleMap U M j.op).hom _)) = _
  rw [PresheafOfModules.map_smul]
  apply congrArg (fun x ↦ i.left.left.appTop.hom r • x)
  exact ((representedModule U M hM).val.map_comp_apply j.op i.op _).symm

set_option maxHeartbeats 1600000 in
/-- Coherence of the specified transport with shrinking the ambient base open. -/
theorem representedModuleOpenChartGenerator_restrict (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) {W' W : U.left.Opens} (i : W' ⟶ W)
    {V : smallEtaleSite (ofOver U)}
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W'))
    (r : Γ(V.left.left, ⊤)) (s : M.val.obj (Opposite.op W)) :
    representedModuleOpenChartGenerator U M hM W
      (j ≫ (schemeEtaleRingedHom U).base.map
        ((smallEtaleToOpensRingedHom U.left).base.map i)) r s =
      representedModuleOpenChartGenerator U M hM W' j r ((M.val.map i.op).hom s) := by
  let k := (schemeEtaleRingedHom U).base.map
    ((smallEtaleToOpensRingedHom U.left).base.map i)
  rw [representedModuleOpenChartGenerator_eq_map, representedModuleOpenChartGenerator_eq_map]
  apply congrArg (fun x ↦ r • x)
  change (((representedModule U M hM).val.map (j ≫ k).op).hom _) = _
  refine (((representedModule U M hM).val.map_comp_apply k.op j.op
    (((representedModuleToSchemeIso U M hM).inv.val.app (Opposite.op W)).hom s))).trans ?_
  apply congrArg ((representedModuleMap U M j.op).hom)
  exact (PresheafOfModules.naturality_apply
    (representedModuleToSchemeIso U M hM).inv.val i.op s).symm

set_option maxHeartbeats 800000 in
/-- Refinement compatibility for every actual represented section, obtained by
transport to tensor coordinates and induction on all tensor generators. -/
theorem representedModuleToExtensionOpenAffineApp_refine
    (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    (W : U.left.Opens) [IsAffine W.toScheme]
    {V V' : smallEtaleSite (ofOver U)} [IsAffine V.left.left] [IsAffine V'.left.left]
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W)) (i : V' ⟶ V)
    (s : (representedModule U M hM).val.obj (Opposite.op V)) :
    (((extension U).obj M).val.map i.op).hom
        ((representedModuleToExtensionOpenAffineApp U M hM W j).hom s) =
      (representedModuleToExtensionOpenAffineApp U M hM W (i ≫ j)).hom
        ((representedModuleMap U M i.op).hom s) := by
  let t := (representedModuleOpenAffineTensorIso U M hM W j).inv.hom s
  have hs : (representedModuleOpenAffineTensorIso U M hM W j).hom.hom t = s :=
    ConcreteCategory.congr_hom (representedModuleOpenAffineTensorIso U M hM W j).inv_hom_id s
  rw [← hs]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r m =>
      rw [representedModuleOpenAffineTensorIso_tmul U M hM W j (show Γ(V.left.left, ⊤) from r) m, representedModuleOpenChartGenerator_refine,
        representedModuleToExtensionOpenAffineApp_generator,
        representedModuleToExtensionOpenAffineApp_generator,
        PresheafOfModules.map_smul, extensionChartSection_refine]
      rfl
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

set_option maxHeartbeats 800000 in
/-- Changing the affine base open gives the same result on every represented
section; the tensor induction is performed over the larger base open. -/
theorem representedModuleToExtensionOpenAffineApp_restrict
    (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    {W' W : U.left.Opens} [IsAffine W.toScheme] [IsAffine W'.toScheme] (i : W' ⟶ W)
    {V : smallEtaleSite (ofOver U)} [IsAffine V.left.left]
    (j : V ⟶ (schemeEtaleRingedHom U).base.obj
      ((smallEtaleToOpensRingedHom U.left).base.obj W'))
    (s : (representedModule U M hM).val.obj (Opposite.op V)) :
    (representedModuleToExtensionOpenAffineApp U M hM W
      (j ≫ (schemeEtaleRingedHom U).base.map
        ((smallEtaleToOpensRingedHom U.left).base.map i))).hom s =
      (representedModuleToExtensionOpenAffineApp U M hM W' j).hom s := by
  let k := j ≫ (schemeEtaleRingedHom U).base.map
    ((smallEtaleToOpensRingedHom U.left).base.map i)
  let t := (representedModuleOpenAffineTensorIso U M hM W k).inv.hom s
  have hs : (representedModuleOpenAffineTensorIso U M hM W k).hom.hom t = s :=
    ConcreteCategory.congr_hom (representedModuleOpenAffineTensorIso U M hM W k).inv_hom_id s
  rw [← hs]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r m =>
      rw [representedModuleOpenAffineTensorIso_tmul U M hM W k (show Γ(V.left.left, ⊤) from r) m,
        representedModuleToExtensionOpenAffineApp_generator]
      change r • (extensionChartSection U M W k).hom (extensionOpenSection U M W m) = _
      rw [extensionChartSection_restrict]
      rw [show representedModuleOpenChartGenerator U M hM W k r (extensionOpenSection U M W m) =
        representedModuleOpenChartGenerator U M hM W' j r
          ((M.val.map i.op).hom (extensionOpenSection U M W m)) from
        representedModuleOpenChartGenerator_restrict U M hM i j r (extensionOpenSection U M W m)]
      rw [representedModuleToExtensionOpenAffineApp_generator]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

end AffineOpenComparison

section GlobalComparison
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}}

/-- The open charts used by the original extension adjunction. -/
def extensionOpenSite (U : Over S) : U.left.Opens ⥤ smallEtaleSite (ofOver U) :=
  (smallEtaleToOpensRingedHom U.left).base ⋙ (schemeEtaleRingedHom U).base

/-- Restrict an actual chart to an open of its source scheme. -/
def extensionRestrictedChart (U : Over S) (V : smallEtaleSite (ofOver U))
    (B : V.left.left.Opens) : smallEtaleSite (ofOver U) := by
  let g : Over.mk (B.ι ≫ V.left.hom) ⟶ V.left := Over.homMk B.ι rfl
  letI : AlgebraicGeometry.Etale g.left := inferInstanceAs (AlgebraicGeometry.Etale B.ι)
  exact smallEtaleSite.mk (ofOverMap g ≫ V.hom) (smallEtaleSite.etale_precomp g V.hom)

/-- The chart arrow underlying open restriction. -/
def extensionRestrictedChartMap (U : Over S) (V : smallEtaleSite (ofOver U))
    (B : V.left.left.Opens) : extensionRestrictedChart U V B ⟶ V :=
  MorphismProperty.CostructuredArrow.homMk (Over.homMk B.ι rfl) trivial rfl

/-- A chart lying over a base open has a specified arrow to that open chart. -/
def extensionRestrictedChartToOpen (U : Over S) (V : smallEtaleSite (ofOver U))
    (B : V.left.left.Opens) (W : U.left.Opens)
    (h : B ≤ representedChartHom U V ⁻¹ᵁ W) :
    extensionRestrictedChart U V B ⟶ (extensionOpenSite U).obj W := by
  let g : Over.mk (B.ι ≫ V.left.hom) ⟶ V.left := Over.homMk B.ι rfl
  let j : Over.mk (B.ι ≫ V.left.hom) ⟶ Over.mk (W.ι ≫ U.hom) :=
    Over.homMk ((representedChartHom U V).resLE W B h) (by
      change (representedChartHom U V).resLE W B h ≫ (W.ι ≫ U.hom) = B.ι ≫ V.left.hom
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
      exact congrArg (fun f ↦ B.ι ≫ f)
        (Over.w (yonedaEquiv V.hom : V.left ⟶ U)))
  refine MorphismProperty.CostructuredArrow.homMk j trivial ?_
  change yoneda.map j ≫ yoneda.map (Over.homMk W.ι rfl) = yoneda.map g ≫ V.hom
  have hv : yoneda.map (yonedaEquiv V.hom : V.left ⟶ U) = V.hom :=
    yonedaEquiv.symm_apply_apply V.hom
  rw [← hv, ← yoneda.map_comp, ← yoneda.map_comp]
  congr 1
  apply Over.OverMorphism.ext
  exact Scheme.Hom.resLE_comp_ι _ _

/-- Arrows to an open chart are unique: its structure map is an open immersion. -/
theorem extensionOpenSite_hom_ext (U : Over S) {V : smallEtaleSite (ofOver U)}
    (W : U.left.Opens) (a b : V ⟶ (extensionOpenSite U).obj W) : a = b := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Over.OverMorphism.ext
  apply (cancel_mono W.ι).mp
  exact (representedChartHom_overOpen U W a).trans
    (representedChartHom_overOpen U W b).symm

/-- Pointwise open neighbourhoods give a covering sieve in the original site.
The choices in this proof only certify a cover; they define no section map. -/
theorem extensionSieve_mem_of_openNeighbourhoods (U : Over S)
    (V : smallEtaleSite (ofOver U)) (R : Sieve V)
    (h : ∀ x : V.left.left, ∃ B : V.left.left.Opens,
      x ∈ B ∧ R (extensionRestrictedChartMap U V B)) :
    R ∈ smallEtaleTopology (ofOver U) V := by
  classical
  choose B hx hR using h
  let chart (x : V.left.left) := extensionRestrictedChart U V (B x)
  let arrow (x : V.left.left) := extensionRestrictedChartMap U V (B x)
  let cover : Scheme.Cover.{u} (Scheme.precoverage (@AlgebraicGeometry.Etale)) V.left.left :=
    Scheme.Cover.mkOfCovers V.left.left (fun x ↦ (B x).toScheme)
      (fun x ↦ (B x).ι) (fun x ↦ ⟨x, ⟨x, hx x⟩, rfl⟩) (fun _ ↦ inferInstance)
  letI : V.left.left.Over S := ⟨V.left.hom⟩
  letI (x : cover.I₀) : (cover.X x).Over S := ⟨(B x).ι ≫ V.left.hom⟩
  letI (x : cover.I₀) : (cover.f x).IsOver S := ⟨rfl⟩
  letI : cover.Over S := {
    over := fun x ↦ inferInstanceAs ((cover.X x).Over S)
    isOver_map := fun x ↦ inferInstanceAs ((cover.f x).IsOver S) }
  have hc : Presieve.ofArrows chart arrow ∈ smallEtalePrecoverage (ofOver U) V := by
    refine ⟨cover, inferInstance, ?_⟩
    rw [Presieve.map_ofArrows]
    rfl
  apply (smallEtaleTopology (ofOver U)).superset_covering _
    (Precoverage.generate_mem_toGrothendieck hc)
  apply (Sieve.generate_le_iff _ _).mpr
  rintro T a ⟨x⟩
  exact hR x

/-- Affine neighbourhoods can be chosen inside any prescribed base open. -/
theorem extensionAffineNeighbourhood (U : Over S) (V : smallEtaleSite (ofOver U))
    (O : U.left.Opens) (x : V.left.left) (hx : representedChartHom U V x ∈ O) :
    ∃ (W : U.left.Opens), IsAffine W.toScheme ∧ W ≤ O ∧
      ∃ (B : V.left.left.Opens), IsAffine B.toScheme ∧ x ∈ B ∧
        B ≤ representedChartHom U V ⁻¹ᵁ W := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWO⟩ :=
    U.left.isBasis_affineOpens.exists_subset_of_mem_open hx O.isOpen
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB, hBW⟩ :=
    V.left.left.isBasis_affineOpens.exists_subset_of_mem_open hxW
      (representedChartHom U V ⁻¹ᵁ W).isOpen
  exact ⟨W, hW, hWO, B, hB, hxB, hBW⟩

/-- Only affine opens are used for the base of the tensor computations. -/
def extensionAffineOpens (U : Over S) : ObjectProperty U.left.Opens :=
  fun W ↦ IsAffine W.toScheme

/-- An index for a local tensor computation, retaining both the affine base open
and the arrow of the actual affine chart to it. -/
abbrev extensionAffineCharts (U : Over S) :=
  Comma (affineEtaleInclusion (ofOver U))
    ((extensionAffineOpens U).ι ⋙ extensionOpenSite U)

/-- Forget the base-open label, retaining the original chart. -/
def extensionAffineChartsInclusion (U : Over S) :
    extensionAffineCharts U ⥤ smallEtaleSite (ofOver U) :=
  Comma.fst _ _ ⋙ affineEtaleInclusion (ofOver U)

/-- The square in a refinement of these indices commutes by uniqueness of
arrows to an open chart. -/
def extensionAffineChartsHom (U : Over S) (A B : extensionAffineCharts U)
    (a : A.left ⟶ B.left) (b : A.right ⟶ B.right) : A ⟶ B where
  left := a
  right := b
  w := extensionOpenSite_hom_ext U B.right.obj _ _

/-- Affine charts over affine base opens cover every actual chart. -/
instance extensionAffineChartsInclusion_isCoverDense (U : Over S) :
    (extensionAffineChartsInclusion U).IsCoverDense (smallEtaleTopology (ofOver U)) where
  is_cover V := by
    apply extensionSieve_mem_of_openNeighbourhoods U V
    intro x
    obtain ⟨W, hW, _, B, hB, hxB, hBW⟩ :=
      extensionAffineNeighbourhood U V ⊤ x (by trivial)
    let A : extensionAffineCharts U := {
      left := ⟨extensionRestrictedChart U V B, hB⟩
      right := ⟨W, hW⟩
      hom := extensionRestrictedChartToOpen U V B W hBW }
    exact ⟨B, hxB, Presieve.in_coverByImage (extensionAffineChartsInclusion U)
      (Y := A) (extensionRestrictedChartMap U V B)⟩

/-- Any chart arrow lifts after shrinking to affine base neighbourhoods in the
intersection of the two labels. This is the gluing condition for the indices. -/
instance extensionAffineChartsInclusion_isLocallyFull (U : Over S) :
    (extensionAffineChartsInclusion U).IsLocallyFull (smallEtaleTopology (ofOver U)) where
  functorPushforward_imageSieve_mem {A B} f := by
    apply extensionSieve_mem_of_openNeighbourhoods U A.left.obj
    intro x
    have hxA : representedChartHom U A.left.obj x ∈ A.right.obj := by
      have e : A.hom.left.left ≫ A.right.obj.ι = representedChartHom U A.left.obj :=
        representedChartHom_overOpen U A.right.obj A.hom
      exact congrArg (fun g : A.left.obj.left.left ⟶ U.left ↦ g x) e ▸
        (A.hom.left.left x).property
    have hxB : representedChartHom U A.left.obj x ∈ B.right.obj := by
      have e : (f ≫ B.hom).left.left ≫ B.right.obj.ι = representedChartHom U A.left.obj :=
        representedChartHom_overOpen U B.right.obj (f ≫ B.hom)
      exact congrArg (fun g : A.left.obj.left.left ⟶ U.left ↦ g x) e ▸
        ((f ≫ B.hom).left.left x).property
    obtain ⟨W, hW, hWAB, D, hD, hxD, hDW⟩ :=
      extensionAffineNeighbourhood U A.left.obj (A.right.obj ⊓ B.right.obj) x ⟨hxA, hxB⟩
    let C : extensionAffineCharts U := {
      left := ⟨extensionRestrictedChart U A.left.obj D, hD⟩
      right := ⟨W, hW⟩
      hom := extensionRestrictedChartToOpen U A.left.obj D W hDW }
    let a : C ⟶ A := extensionAffineChartsHom U C A
      (ObjectProperty.homMk (extensionRestrictedChartMap U A.left.obj D))
      (ObjectProperty.homMk (homOfLE (hWAB.trans inf_le_left)))
    let b : C ⟶ B := extensionAffineChartsHom U C B
      (ObjectProperty.homMk (extensionRestrictedChartMap U A.left.obj D ≫ f))
      (ObjectProperty.homMk (homOfLE (hWAB.trans inf_le_right)))
    refine ⟨D, hxD, C, a, 𝟙 _, ⟨b, rfl⟩, ?_⟩
    exact (Category.id_comp _).symm

set_option maxHeartbeats 800000 in
/-- Assemble a family of actual linear maps on affine charts over affine base
opens. The two displayed laws are refinement and restriction of the base open. -/
def extensionAffineLocalMapNatTrans (U : Over S)
    (P Q : PresheafOfModules.{u} (structureSheaf (ofOver U)).obj)
    (a : ∀ (W : U.left.Opens) [IsAffine W.toScheme]
      {V : smallEtaleSite (ofOver U)} [IsAffine V.left.left],
      (V ⟶ (extensionOpenSite U).obj W) →
        (P.obj (Opposite.op V) ⟶ Q.obj (Opposite.op V)))
    (hrefine : ∀ (W : U.left.Opens) [IsAffine W.toScheme]
      {V V' : smallEtaleSite (ofOver U)} [IsAffine V.left.left] [IsAffine V'.left.left]
      (j : V ⟶ (extensionOpenSite U).obj W) (i : V' ⟶ V) (x : P.obj (Opposite.op V)),
      (Q.map i.op).hom ((a W j).hom x) =
        (a W (i ≫ j)).hom ((P.map i.op).hom x))
    (hrestrict : ∀ {W' W : U.left.Opens} [IsAffine W.toScheme] [IsAffine W'.toScheme]
      (i : W' ⟶ W) {V : smallEtaleSite (ofOver U)} [IsAffine V.left.left]
      (j : V ⟶ (extensionOpenSite U).obj W') (x : P.obj (Opposite.op V)),
      (a W (j ≫ (extensionOpenSite U).map i)).hom x = (a W' j).hom x) :
    (extensionAffineChartsInclusion U).op ⋙ (P.presheaf ⋙ forget AddCommGrpCat) ⟶
      (extensionAffineChartsInclusion U).op ⋙ (Q.presheaf ⋙ forget AddCommGrpCat) where
  app V := by
    letI : IsAffine V.unop.right.obj.toScheme := V.unop.right.property
    exact TypeCat.ofHom (fun x ↦ (a V.unop.right.obj (V := V.unop.left.obj) V.unop.hom).hom x)
  naturality V W i := by
    letI : IsAffine V.unop.right.obj.toScheme := V.unop.right.property
    letI : IsAffine W.unop.right.obj.toScheme := W.unop.right.property
    ext x
    change (a W.unop.right.obj (V := W.unop.left.obj) W.unop.hom).hom
        ((P.map i.unop.left.hom.op).hom x) =
      (Q.map i.unop.left.hom.op).hom
        ((a V.unop.right.obj (V := V.unop.left.obj) V.unop.hom).hom x)
    symm
    let y := (P.map i.unop.left.hom.op).hom x
    have hw : i.unop.left.hom ≫ V.unop.hom =
        W.unop.hom ≫ (extensionOpenSite U).map i.unop.right.hom := i.unop.w
    have h := congrArg
      (fun j : W.unop.left.obj ⟶ (extensionOpenSite U).obj V.unop.right.obj ↦
        (a V.unop.right.obj (V := W.unop.left.obj) j).hom y) hw
    exact (hrefine V.unop.right.obj (V := V.unop.left.obj) (V' := W.unop.left.obj)
      V.unop.hom i.unop.left.hom x).trans
        (h.trans (hrestrict i.unop.right.hom (V := W.unop.left.obj) W.unop.hom y))

set_option maxHeartbeats 800000 in
/-- The local tensor maps with their established refinement and base-open laws. -/
def representedModuleToExtensionLocalNatTrans (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) :
    (extensionAffineChartsInclusion U).op ⋙
        ((representedModule U M hM).val.presheaf ⋙ forget AddCommGrpCat) ⟶
      (extensionAffineChartsInclusion U).op ⋙ (extensionUnderlyingTypeSheaf U M).obj :=
  extensionAffineLocalMapNatTrans U (representedModule U M hM).val ((extension U).obj M).val
    (@representedModuleToExtensionOpenAffineApp _ U M hM)
    (@representedModuleToExtensionOpenAffineApp_refine _ U M hM)
    (@representedModuleToExtensionOpenAffineApp_restrict _ U M hM)

/-- The global reverse section map is the unique sheaf amalgamation of the actual
local tensor maps. It makes no choice of an affine open containing a whole chart. -/
def representedModuleToExtensionUnderlying (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) :
    (representedModule U M hM).val.presheaf ⋙ forget AddCommGrpCat ⟶
      (extensionUnderlyingTypeSheaf U M).obj :=
  Functor.IsCoverDense.sheafHom (G := extensionAffineChartsInclusion U)
    (ℱ' := extensionUnderlyingTypeSheaf U M)
    (representedModuleToExtensionLocalNatTrans U M hM)

set_option maxHeartbeats 800000 in
/-- Gluing retains every prescribed local tensor component. -/
theorem representedModuleToExtensionUnderlying_apply (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (A : extensionAffineCharts U)
    (x : (representedModule U M hM).val.obj (Opposite.op A.left.obj)) :
    (representedModuleToExtensionUnderlying U M hM).app (Opposite.op A.left.obj) x =
      letI : IsAffine A.right.obj.toScheme := A.right.property
      (representedModuleToExtensionOpenAffineApp U M hM A.right.obj (V := A.left.obj) A.hom).hom x :=
  congrArg (fun k ↦ k.app (Opposite.op A) x)
    (Functor.IsCoverDense.sheafHom_restrict_eq (G := extensionAffineChartsInclusion U)
      (ℱ' := extensionUnderlyingTypeSheaf U M)
      (representedModuleToExtensionLocalNatTrans U M hM))

set_option maxHeartbeats 800000 in
/-- A local computation can be used with any explicit affine base open and chart. -/
theorem representedModuleToExtensionUnderlying_openAffine (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent) (W : U.left.Opens)
    [IsAffine W.toScheme] {V : smallEtaleSite (ofOver U)} [IsAffine V.left.left]
    (j : V ⟶ (extensionOpenSite U).obj W)
    (x : (representedModule U M hM).val.obj (Opposite.op V)) :
    (representedModuleToExtensionUnderlying U M hM).app (Opposite.op V) x =
      (representedModuleToExtensionOpenAffineApp U M hM W j).hom x :=
  representedModuleToExtensionUnderlying_apply U M hM
    ⟨⟨V, (show IsAffine V.left.left from inferInstance)⟩,
      ⟨W, (show IsAffine W.toScheme from inferInstance)⟩, j⟩ x

/-- The amalgamated function with its module carrier exposed. -/
def representedModuleToExtensionSection (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (V : (smallEtaleSite (ofOver U))ᵒᵖ)
    (x : (representedModule U M hM).val.obj V) : ((extension U).obj M).val.obj V :=
  (representedModuleToExtensionUnderlying U M hM).app V x

set_option maxHeartbeats 800000 in
theorem representedModuleToExtensionSection_apply (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (A : extensionAffineCharts U)
    (x : (representedModule U M hM).val.obj (Opposite.op A.left.obj)) :
    representedModuleToExtensionSection U M hM (Opposite.op A.left.obj) x =
      letI : IsAffine A.right.obj.toScheme := A.right.property
      (representedModuleToExtensionOpenAffineApp U M hM A.right.obj (V := A.left.obj) A.hom).hom x :=
  representedModuleToExtensionUnderlying_apply U M hM A x

theorem representedModuleToExtensionUnderlying_naturality (U : Over S)
    (M : U.left.Modules) (hM : M.IsQuasicoherent)
    {V W : (smallEtaleSite (ofOver U))ᵒᵖ} (i : V ⟶ W)
    (x : (representedModule U M hM).val.obj V) :
    (((extension U).obj M).val.map i).hom
        (representedModuleToExtensionSection U M hM V x) =
      representedModuleToExtensionSection U M hM W
        (((representedModule U M hM).val.map i).hom x) :=
  (NatTrans.naturality_apply (representedModuleToExtensionUnderlying U M hM) i x).symm

set_option maxHeartbeats 800000 in
/-- Additivity follows by the sheaf's local equality criterion. -/
theorem representedModuleToExtensionUnderlying_add (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (V : (smallEtaleSite (ofOver U))ᵒᵖ)
    (x y : (representedModule U M hM).val.obj V) :
    representedModuleToExtensionSection U M hM V (x + y) =
      representedModuleToExtensionSection U M hM V x +
        representedModuleToExtensionSection U M hM V y := by
  apply Functor.IsCoverDense.ext (extensionAffineChartsInclusion U)
    (extensionUnderlyingTypeSheaf U M) V.unop
  intro A i
  change A.left.obj ⟶ V.unop at i
  letI : IsAffine A.right.obj.toScheme := A.right.property
  letI : IsAffine ((affineEtaleInclusion (ofOver U)).obj A.left).left.left := A.left.property
  change (((extension U).obj M).val.map i.op).hom _ =
    (((extension U).obj M).val.map i.op).hom _
  rw [representedModuleToExtensionUnderlying_naturality, map_add,
    representedModuleToExtensionSection_apply U M hM A,
    (representedModuleToExtensionOpenAffineApp U M hM A.right.obj (V := A.left.obj) A.hom).hom.map_add,
    (((extension U).obj M).val.map i.op).hom.map_add,
    representedModuleToExtensionUnderlying_naturality,
    representedModuleToExtensionUnderlying_naturality,
    representedModuleToExtensionSection_apply U M hM A,
    representedModuleToExtensionSection_apply U M hM A]

set_option maxHeartbeats 800000 in
/-- Linearity is likewise checked on the same covering affine charts. -/
theorem representedModuleToExtensionUnderlying_smul (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (V : (smallEtaleSite (ofOver U))ᵒᵖ)
    (r : (structureSheaf (ofOver U)).obj.obj V)
    (x : (representedModule U M hM).val.obj V) :
    representedModuleToExtensionSection U M hM V (r • x) =
      r • representedModuleToExtensionSection U M hM V x := by
  apply Functor.IsCoverDense.ext (extensionAffineChartsInclusion U)
    (extensionUnderlyingTypeSheaf U M) V.unop
  intro A i
  change A.left.obj ⟶ V.unop at i
  letI : IsAffine A.right.obj.toScheme := A.right.property
  letI : IsAffine ((affineEtaleInclusion (ofOver U)).obj A.left).left.left := A.left.property
  change (((extension U).obj M).val.map i.op).hom _ =
    (((extension U).obj M).val.map i.op).hom _
  rw [representedModuleToExtensionUnderlying_naturality, PresheafOfModules.map_smul,
    representedModuleToExtensionSection_apply U M hM A, PresheafOfModules.map_smul,
    representedModuleToExtensionUnderlying_naturality,
    representedModuleToExtensionSection_apply U M hM A]
  exact (representedModuleToExtensionOpenAffineApp U M hM A.right.obj (V := A.left.obj) A.hom).hom.map_smul _ _

/-- The reverse comparison on an arbitrary represented scheme, assembled from
the original unit tensor pairing by actual sheaf amalgamation. -/
def representedModuleToExtension (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) : representedModule U M hM ⟶ (extension U).obj M where
  val := {
    app := fun V ↦ by
      let A := (representedModule U M hM).val.obj V
      let B := ((extension U).obj M).val.obj V
      exact @ModuleCat.ofHom ((structureSheaf (ofOver U)).obj.obj V) _ A B
        A.isAddCommGroup A.isModule B.isAddCommGroup B.isModule {
          toFun := representedModuleToExtensionSection U M hM V
          map_add' := representedModuleToExtensionUnderlying_add U M hM V
          map_smul' := representedModuleToExtensionUnderlying_smul U M hM V }
    naturality := by
      intro V W i
      ext x
      exact (representedModuleToExtensionUnderlying_naturality U M hM i x).symm }

set_option maxHeartbeats 800000 in
/-- The global morphism has the specified local tensor value. -/
theorem representedModuleToExtension_openAffine (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (W : U.left.Opens) [IsAffine W.toScheme]
    {V : smallEtaleSite (ofOver U)} [IsAffine V.left.left]
    (j : V ⟶ (extensionOpenSite U).obj W)
    (x : (representedModule U M hM).val.obj (Opposite.op V)) :
    ((representedModuleToExtension U M hM).val.app (Opposite.op V)).hom x =
      (representedModuleToExtensionOpenAffineApp U M hM W j).hom x :=
  representedModuleToExtensionUnderlying_openAffine U M hM W j x

/-- The affine generator formula survives the global amalgamation. -/
@[simp] theorem representedModuleToExtension_generator (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (W : U.left.Opens) [IsAffine W.toScheme]
    {V : smallEtaleSite (ofOver U)} [IsAffine V.left.left]
    (j : V ⟶ (extensionOpenSite U).obj W) (r : Γ(V.left.left, ⊤))
    (s : M.val.obj (Opposite.op W)) :
    ((representedModuleToExtension U M hM).val.app (Opposite.op V)).hom
        (representedModuleOpenChartGenerator U M hM W j r s) =
      r • (extensionChartSection U M W j).hom s := by
  rw [representedModuleToExtension_openAffine U M hM W j,
    representedModuleToExtensionOpenAffineApp_generator]

/-- The forward transpose also has the specified formula in the bare restriction
presentation, with no inverse of the extension unit. -/
theorem extensionToRepresentedModule_bareTranspose (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) :
    (extensionAdjunctionBare U).unit.app M ≫
        (restrictionBare U).map (extensionToRepresentedModule U M hM) =
      (representedModuleToSchemeIso U M hM).inv := by
  change ((extensionAdjunction U).unit.app M ≫
    (restrictionIsoBare U).hom.app ((extension U).obj M)) ≫ _ = _
  rw [Category.assoc, ← (restrictionIsoBare U).hom.naturality,
    ← Category.assoc, extensionToRepresentedModule_transpose]
  simp [representedModuleRestrictionIso]

set_option maxHeartbeats 1600000 in
/-- The forward comparison sends an original unit generator to the actual
represented pullback section. -/
theorem extensionToRepresentedModule_chartSection (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) (W : U.left.Opens)
    {V : smallEtaleSite (ofOver U)} (j : V ⟶ (extensionOpenSite U).obj W)
    (s : M.val.obj (Opposite.op W)) :
    ((extensionToRepresentedModule U M hM).val.app (Opposite.op V)).hom
        ((extensionChartSection U M W j).hom s) =
      (representedModuleMap U M j.op).hom
        (((representedModuleToSchemeIso U M hM).inv.val.app (Opposite.op W)).hom s) := by
  rw [extensionChartSection_apply,
    PresheafOfModules.naturality_apply (extensionToRepresentedModule U M hM).val]
  apply congrArg ((representedModuleMap U M j.op).hom)
  exact congrArg (fun f ↦ (f.val.app (Opposite.op W)).hom s)
    (extensionToRepresentedModule_bareTranspose U M hM)

/-- Equality of module morphisms can be checked on the covering labelled affine charts. -/
theorem extensionAffineCharts_hom_ext (U : Over S) {P Q : (ofOver U).Modules}
    {f g : P ⟶ Q}
    (h : ∀ A : extensionAffineCharts U,
      f.val.app (Opposite.op A.left.obj) = g.val.app (Opposite.op A.left.obj)) : f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  ext x
  letI : PreservesLimitsOfSize.{u, u + 1} (forget AddCommGrpCat.{u}) :=
    AddCommGrpCat.forget_preservesLimitsOfSize
  let F : Sheaf (smallEtaleTopology (ofOver U)) (Type u) :=
    ⟨Q.val.presheaf ⋙ forget AddCommGrpCat,
      Presheaf.isSheaf_comp_of_isSheaf _ _ (forget AddCommGrpCat.{u}) Q.isSheaf⟩
  apply Functor.IsCoverDense.ext (extensionAffineChartsInclusion U) F V.unop
  intro A i
  change A.left.obj ⟶ V.unop at i
  change (Q.val.map i.op).hom _ = (Q.val.map i.op).hom _
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
  change (f.val.app (Opposite.op A.left.obj)).hom _ = (g.val.app (Opposite.op A.left.obj)).hom _
  exact congrArg (fun k ↦ k.hom ((P.val.map i.op).hom x)) (h A)

set_option maxHeartbeats 1600000 in
/-- The forward comparison retracts the local unit tensor pairing on every
actual affine chart over an affine base open. -/
theorem extensionToRepresentedModule_openAffine_retraction
    (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent)
    (W : U.left.Opens) [IsAffine W.toScheme]
    {V : smallEtaleSite (ofOver U)} [IsAffine V.left.left]
    (j : V ⟶ (extensionOpenSite U).obj W)
    (x : (representedModule U M hM).val.obj (Opposite.op V)) :
    ((extensionToRepresentedModule U M hM).val.app (Opposite.op V)).hom
      ((representedModuleToExtensionOpenAffineApp U M hM W j).hom x) = x := by
  let t := (representedModuleOpenAffineTensorIso U M hM W j).inv.hom x
  have ht : (representedModuleOpenAffineTensorIso U M hM W j).hom.hom t = x :=
    ConcreteCategory.congr_hom (representedModuleOpenAffineTensorIso U M hM W j).inv_hom_id x
  rw [← ht]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r m =>
      rw [representedModuleOpenAffineTensorIso_tmul U M hM W j
          (show Γ(V.left.left, ⊤) from r) m,
        representedModuleToExtensionOpenAffineApp_generator, LinearMap.map_smul,
        extensionToRepresentedModule_chartSection, representedModuleOpenChartGenerator_eq_map]
      rfl
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

/-- On the represented side the two maps cancel on each affine chart, and hence globally. -/
theorem representedModuleToExtension_extensionToRepresentedModule
    (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent) :
    representedModuleToExtension U M hM ≫ extensionToRepresentedModule U M hM =
      𝟙 (representedModule U M hM) := by
  apply extensionAffineCharts_hom_ext U
  intro A
  letI : IsAffine A.right.obj.toScheme := A.right.property
  letI : IsAffine A.left.obj.left.left := A.left.property
  ext x
  change ((extensionToRepresentedModule U M hM).val.app (Opposite.op A.left.obj)).hom
      (((representedModuleToExtension U M hM).val.app (Opposite.op A.left.obj)).hom x) = x
  exact (congrArg ((extensionToRepresentedModule U M hM).val.app (Opposite.op A.left.obj)).hom
    (representedModuleToExtension_openAffine U M hM A.right.obj (V := A.left.obj) A.hom x)).trans
      (extensionToRepresentedModule_openAffine_retraction U M hM A.right.obj
        (V := A.left.obj) A.hom x)

/-- Morphisms of scheme modules are determined on affine opens. -/
theorem extensionSchemeHom_ext_affine (U : Over S) {M N : U.left.Modules}
    {f g : M ⟶ N}
    (h : ∀ (W : U.left.Opens) [IsAffine W.toScheme],
      f.val.app (Opposite.op W) = g.val.app (Opposite.op W)) : f = g := by
  letI : (extensionAffineOpens U).ι.IsCoverDense (Opens.grothendieckTopology U.left) :=
    (TopCat.Opens.coverDense_iff_isBasis _).mpr (by
      have hrange : Set.range (extensionAffineOpens U).ι.obj = U.left.affineOpens := by
        ext W
        exact ⟨fun ⟨A, hA⟩ ↦ hA ▸ A.property, fun hW ↦ ⟨⟨W, hW⟩, rfl⟩⟩
      rw [hrange]
      exact U.left.isBasis_affineOpens)
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  ext x
  letI : PreservesLimitsOfSize.{u, u} (forget AddCommGrpCat.{u}) :=
    AddCommGrpCat.forget_preservesLimitsOfSize
  let F : Sheaf (Opens.grothendieckTopology U.left) (Type u) :=
    ⟨N.val.presheaf ⋙ forget AddCommGrpCat,
      Presheaf.isSheaf_comp_of_isSheaf _ _ (forget AddCommGrpCat.{u}) N.isSheaf⟩
  apply Functor.IsCoverDense.ext (extensionAffineOpens U).ι F W.unop
  intro A i
  letI : IsAffine A.obj.toScheme := A.property
  change (N.val.map i.op).hom _ = (N.val.map i.op).hom _
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
  change (f.val.app (Opposite.op A.obj)).hom _ = (g.val.app (Opposite.op A.obj)).hom _
  exact congrArg (fun k ↦ k.hom ((M.val.map i.op).hom x)) (h A.obj)

set_option maxHeartbeats 1600000 in
/-- The reverse comparison has exactly the original unit as its transpose.
This identity is checked on affine opens and hence on all opens by sheaf locality. -/
theorem representedModuleToExtension_transpose (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) :
    (representedModuleToSchemeIso U M hM).inv ≫
        (restrictionBare U).map (representedModuleToExtension U M hM) =
      (extensionAdjunctionBare U).unit.app M := by
  apply extensionSchemeHom_ext_affine U
  intro W hW
  ext s
  let V := (extensionOpenSite U).obj W
  letI : IsAffine V.left.left := hW
  have hgen : representedModuleOpenChartGenerator U M hM W (𝟙 V) 1 s =
      (((representedModuleToSchemeIso U M hM).inv.val.app (Opposite.op W)).hom s) := by
    rw [representedModuleOpenChartGenerator_eq_map, one_smul]
    change ((representedModule U M hM).val.map (𝟙 (Opposite.op V))).hom _ = _
    rw [PresheafOfModules.map_id]
    rfl
  change ((representedModuleToExtension U M hM).val.app (Opposite.op V)).hom
      (((representedModuleToSchemeIso U M hM).inv.val.app (Opposite.op W)).hom s) =
    (((extensionAdjunctionBare U).unit.app M).val.app (Opposite.op W)).hom s
  calc
    _ = ((representedModuleToExtension U M hM).val.app (Opposite.op V)).hom
        (representedModuleOpenChartGenerator U M hM W (𝟙 V) 1 s) :=
      congrArg ((representedModuleToExtension U M hM).val.app (Opposite.op V)).hom hgen.symm
    _ = 1 • (extensionChartSection U M W (𝟙 V)).hom s :=
      representedModuleToExtension_generator U M hM W (𝟙 V) 1 s
    _ = _ := by
      rw [one_smul, extensionChartSection_apply]
      change (((extension U).obj M).val.map (𝟙 (Opposite.op V))).hom _ = _
      rw [PresheafOfModules.map_id]
      rfl

/-- On the original extension side cancellation is detected by its original
adjunction Hom equivalence, so all free-presheaf relations are retained. -/
theorem extensionToRepresentedModule_representedModuleToExtension
    (U : Over S) (M : U.left.Modules) (hM : M.IsQuasicoherent) :
    extensionToRepresentedModule U M hM ≫ representedModuleToExtension U M hM =
      𝟙 ((extension U).obj M) := by
  apply ((extensionAdjunctionBare U).homEquiv M ((extension U).obj M)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_comp, ← Category.assoc, extensionToRepresentedModule_bareTranspose,
    representedModuleToExtension_transpose, (restrictionBare U).map_id]
  exact (Category.comp_id _).symm

/-- The explicit two-sided comparison with the original extension object. -/
def extensionRepresentedModuleIso (U : Over S) (M : U.left.Modules)
    (hM : M.IsQuasicoherent) : (extension U).obj M ≅ representedModule U M hM where
  hom := extensionToRepresentedModule U M hM
  inv := representedModuleToExtension U M hM
  hom_inv_id := extensionToRepresentedModule_representedModuleToExtension U M hM
  inv_hom_id := representedModuleToExtension_extensionToRepresentedModule U M hM

end GlobalComparison

set_option backward.isDefEq.respectTransparency false

/-! A global section has a specified lift to the original extension of its
restriction. Only the top-open unit and restriction maps are used here. -/

/-- Restriction detects maps out of a globally generated module: each global
generator is determined by its value on the terminal top-open chart. -/
theorem restriction_hom_ext_of_generatingSections (U : Over S)
    {A B : (ofOver U).Modules} (σ : A.GeneratingSections) {f g : A ⟶ B}
    (h : (Modules.restrictToScheme U).map f = (Modules.restrictToScheme U).map g) :
    f = g := by
  apply (cancel_epi σ.π).mp
  apply (SheafOfModules.freeHomEquiv B).injective
  funext i
  rw [SheafOfModules.freeHomEquiv_comp_apply, SheafOfModules.freeHomEquiv_comp_apply]
  have hs : A.freeHomEquiv σ.π = σ.s := (A.freeHomEquiv).apply_symm_apply σ.s
  rw [hs]
  apply PresheafOfModules.sections_ext
  intro V
  let T := (ordinarySite U).obj ⊤
  let j := (ordinarySiteTopIsTerminal U).from V.unop
  have ht := congrArg (fun q ↦ (q.val.app (Opposite.op (⊤ : U.left.Opens))).hom
      ((sectionEquiv U A ⊤).symm ((σ.s i).1 (Opposite.op T)))) h
  change (f.val.app (Opposite.op T)).hom ((σ.s i).1 (Opposite.op T)) =
    (g.val.app (Opposite.op T)).hom ((σ.s i).1 (Opposite.op T)) at ht
  change (f.val.app V).hom ((σ.s i).1 V) = (g.val.app V).hom ((σ.s i).1 V)
  calc
    _ = (B.val.map j.op).hom ((f.val.app (Opposite.op T)).hom
        ((σ.s i).1 (Opposite.op T))) := by
      rw [← PresheafOfModules.naturality_apply, PresheafOfModules.sections_property]
    _ = (B.val.map j.op).hom ((g.val.app (Opposite.op T)).hom
        ((σ.s i).1 (Opposite.op T))) := congrArg (B.val.map j.op).hom ht
    _ = _ := by
      rw [← PresheafOfModules.naturality_apply, PresheafOfModules.sections_property]

/-- Lift a compatible section using the original unit at the top open, then
restrict along the unique arrows to that terminal chart. -/
def extensionSectionLift (U : Over S) (N : (ofOver U).Modules) (s : N.sections) :
    ((extension U).obj ((Modules.restrictToScheme U).obj N)).sections := by
  let E := (extension U).obj ((Modules.restrictToScheme U).obj N)
  let T := (ordinarySite U).obj ⊤
  let x : E.val.obj (Opposite.op T) :=
    sectionEquiv U E ⊤
      (((extensionAdjunction U).unit.app ((Modules.restrictToScheme U).obj N)).val.app
        (Opposite.op ⊤) |>.hom ((sectionEquiv U N ⊤).symm (s.1 (Opposite.op T))))
  refine PresheafOfModules.sectionsMk
    (fun V ↦ (E.val.map ((ordinarySiteTopIsTerminal U).from V.unop).op).hom x) ?_
  intro V W f
  have hj : ((ordinarySiteTopIsTerminal U).from V.unop).op ≫ f =
      ((ordinarySiteTopIsTerminal U).from W.unop).op :=
    congrArg Quiver.Hom.op ((ordinarySiteTopIsTerminal U).hom_ext
      (f.unop ≫ (ordinarySiteTopIsTerminal U).from V.unop)
      ((ordinarySiteTopIsTerminal U).from W.unop))
  rw [← PresheafOfModules.map_comp_apply, hj]

/-- The counit recovers the original compatible section from its specified lift. -/
theorem extensionSectionLift_counit (U : Over S) (N : (ofOver U).Modules)
    (s : N.sections) :
    SheafOfModules.sectionsMap ((extensionAdjunction U).counit.app N)
      (extensionSectionLift U N s) = s := by
  apply PresheafOfModules.sections_ext
  intro V
  let E := (extension U).obj ((Modules.restrictToScheme U).obj N)
  let T := (ordinarySite U).obj ⊤
  let j := (ordinarySiteTopIsTerminal U).from V.unop
  let x : E.val.obj (Opposite.op T) := sectionEquiv U E ⊤
    ((((extensionAdjunction U).unit.app ((Modules.restrictToScheme U).obj N)).val.app
      (Opposite.op ⊤)).hom ((sectionEquiv U N ⊤).symm (s.1 (Opposite.op T))))
  have h := congrArg (fun f ↦ (f.val.app (Opposite.op (⊤ : U.left.Opens))).hom
      ((sectionEquiv U N ⊤).symm (s.1 (Opposite.op T))))
    ((extensionAdjunction U).right_triangle_components N)
  change (((extensionAdjunction U).counit.app N).val.app (Opposite.op T)).hom x =
    s.1 (Opposite.op T) at h
  exact (PresheafOfModules.naturality_apply
    ((extensionAdjunction U).counit.app N).val j.op x).trans
      ((congrArg (N.val.map j.op).hom h).trans (s.2 j.op))

/-- Extension of a free sheaf, using the already proved coefficient comparison and
preservation of its actual coproduct. -/
def extensionFreeIso (U : Over S) (I : Type u) :
    (extension U).obj (SheafOfModules.free (R := U.left.ringCatSheaf) I) ≅
      SheafOfModules.free (R := structureSheaf (ofOver U)) I := by
  letI : (extension U).IsLeftAdjoint := (extensionAdjunction U).isLeftAdjoint
  exact (asIso (sigmaComparison (extension U)
      (fun _ : I ↦ SheafOfModules.unit U.left.ringCatSheaf))).symm ≪≫
    Sigma.mapIso (fun _ ↦ epsilonStarUnitIso U)

@[reassoc (attr := simp)]
theorem extension_map_ιFree_extensionFreeIso_hom (U : Over S) {I : Type u} (i : I) :
    (extension U).map (SheafOfModules.ιFree i) ≫ (extensionFreeIso U I).hom =
      epsilonStarUnitHom U ≫ SheafOfModules.ιFree i := by
  letI : (extension U).IsLeftAdjoint := (extensionAdjunction U).isLeftAdjoint
  simp [extensionFreeIso, SheafOfModules.ιFree]

/-- The free extension comparison is the transpose of the existing free restriction map. -/
theorem extensionFreeIso_transpose (U : Over S) (I : Type u) :
    (extensionAdjunction U).homEquiv _ _ (extensionFreeIso U I).hom =
      freeRestrictionComparison U I := by
  apply (SheafOfModules.freeHomEquiv _).injective
  funext i
  change SheafOfModules.unitHomEquiv _
      (SheafOfModules.ιFree i ≫ (extensionAdjunction U).homEquiv _ _
        (extensionFreeIso U I).hom) =
    SheafOfModules.unitHomEquiv _ (SheafOfModules.ιFree i ≫ freeRestrictionComparison U I)
  congr 1
  rw [← Adjunction.homEquiv_naturality_left,
    extension_map_ιFree_extensionFreeIso_hom,
    Adjunction.homEquiv_naturality_right, ιFree_freeRestrictionComparison]
  congr 1
  have ht := epsilonStarUnitHom_transpose U
  rw [adjunction, Adjunction.comp_homEquiv] at ht
  change (𝟙 _) ≫ (extensionAdjunction U).homEquiv _ _ (epsilonStarUnitHom U) = _ at ht
  simpa only [Category.id_comp, Scheme.Modules.toRingedSpace_map] using ht

/-- The actual chart extension generator is the free comparison followed by the
chart presentation map. -/
theorem extensionGenerator_eq_extensionFreeIso {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    extensionGenerator M U P =
      (extensionFreeIso U.left (chartPresentation M U P).generators.I).hom ≫
        (chartPresentation M U P).generators.π := by
  apply ((extensionAdjunction U.left).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, extensionFreeIso_transpose]
  exact ((extensionAdjunction U.left).homEquiv _ _).apply_symm_apply _

/-- The basis section in the actual extension of the free scheme module. The only
inverse used is that of the proved canonical free comparison. -/
def extensionFreeBasisSection (U : Over S) {I : Type u} (i : I) :
    ((extension U).obj (SheafOfModules.free (R := U.left.ringCatSheaf) I)).sections :=
  SheafOfModules.sectionsMap (extensionFreeIso U I).inv (SheafOfModules.freeSection i)

@[simp]
theorem extensionGenerator_extensionFreeBasisSection {X : AlgebraicSpace S}
    (M : X.Modules) (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) (i : (chartPresentation M U P).generators.I) :
    SheafOfModules.sectionsMap (extensionGenerator M U P)
      (extensionFreeBasisSection U.left i) = (chartPresentation M U P).generators.s i := by
  rw [extensionGenerator_eq_extensionFreeIso]
  change SheafOfModules.sectionsMap
    ((extensionFreeIso U.left _).inv ≫
      ((extensionFreeIso U.left _).hom ≫ (chartPresentation M U P).generators.π))
    (SheafOfModules.freeSection i) = _
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection _ i

/-- Every chart section is locally a finite linear combination of images of the
actual extended basis under the actual extension generator map. -/
theorem extensionGenerator_localFiniteExpressionOf {X : AlgebraicSpace S}
    (M : X.Modules) (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    SheafOfModules.Presentation.LocalFiniteExpressionOf (extensionGenerator M U P)
      (fun i ↦ extensionFreeBasisSection U.left i) := by
  intro V x
  simpa only [extensionGenerator_extensionFreeBasisSection] using
    (SheafOfModules.Presentation.localFiniteLinearExpression
      (chartPresentation M U P) (V := V) x)

/-- Restricting a finite expression in the actual chart generators restricts every
coefficient along the target structure sheaf map. -/
theorem extensionGenerator_linearCombination_restrict {X : AlgebraicSpace S}
    (M : X.Modules) (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation)
    {V W : smallEtaleSite (ofOver U.left)} (f : W ⟶ V)
    (t : Finset (chartPresentation M U P).generators.I)
    (a : (chartPresentation M U P).generators.I →
      (structureSheaf (ofOver U.left)).obj.obj (Opposite.op V)) :
    ((((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M).val.map
        f.op).hom
      (t.sum (fun i ↦
        ((((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M).val.obj
          (Opposite.op V)).smul (a i)).hom
            ((SheafOfModules.sectionsMap (extensionGenerator M U P)
              (extensionFreeBasisSection U.left i)).1 (Opposite.op V))))) =
      t.sum (fun i ↦
        ((((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M).val.obj
          (Opposite.op W)).smul
            (((structureSheaf (ofOver U.left)).obj.map f.op).hom (a i))).hom
              ((SheafOfModules.sectionsMap (extensionGenerator M U P)
                (extensionFreeBasisSection U.left i)).1 (Opposite.op W))) := by
  simpa only [extensionGenerator_extensionFreeBasisSection] using
    (SheafOfModules.Presentation.localFiniteLinearExpression_restrict
      (chartPresentation M U P) f t a)

/-- A concrete reverse map on the free generators of a chart presentation.
It takes no inverse map or relation-annihilation certificate as input. -/
def chartExtensionGeneratorLift {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    SheafOfModules.free (R := structureSheaf (ofOver U.left))
        (chartPresentation M U P).generators.I ⟶
      (extension U.left).obj ((Modules.restrictToScheme U.left).obj
        ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M)) :=
  SheafOfModules.freeHomEquiv _ |>.symm
    (fun i ↦ extensionSectionLift U.left _ ((chartPresentation M U P).generators.s i))

/-! The lift is evaluated on the actual free basis sections, rather than on an anonymous
presentation map.  Its counit value is exactly the chart presentation generator. -/
theorem chartExtensionGeneratorLift_on_generator {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) (i : (chartPresentation M U P).generators.I) :
    SheafOfModules.sectionsMap (chartExtensionGeneratorLift M U P)
        (SheafOfModules.freeSection
          (R := structureSheaf (ofOver U.left)) i) =
      extensionSectionLift U.left _ ((chartPresentation M U P).generators.s i) := by
  exact SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection _ i

theorem chartExtensionGeneratorLift_generator_counit {X : AlgebraicSpace S}
    (M : X.Modules) (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) (i : (chartPresentation M U P).generators.I) :
    SheafOfModules.sectionsMap
        ((extensionAdjunction U.left).counit.app
          ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M))
        (SheafOfModules.sectionsMap (chartExtensionGeneratorLift M U P)
          (SheafOfModules.freeSection
            (R := structureSheaf (ofOver U.left)) i)) =
      (chartPresentation M U P).generators.s i := by
  rw [chartExtensionGeneratorLift_on_generator, extensionSectionLift_counit]

/-- The existing small slice basis gives left exact sheafification in the original
coefficient universe: restriction, small-site sheafification, and comparison
inverse each preserve limits. This also supplies the chart-slice sheafification
needed to descend the counit from local presentations. -/
theorem smallEtaleOver_hasSheafify {S : Scheme.{u}} (X : AlgebraicSpace S)
    (V : smallEtaleSite X) :
    HasSheafify ((smallEtaleTopology X).over V) AddCommGrpCat.{u} := by
  let A := AtlasInput.scheme X
  let a := AtlasInput.map X
  letI : AlgebraicSpace.Etale a := AtlasInput.etale X
  let G := CostructuredArrow.toOver (PullbackFactory.SmallAtlas.inclusion A a) V
  let K := (smallEtaleTopology X).over V
  letI : G.IsCoverDense K :=
    PullbackFactory.SmallAtlas.over_coverDense A a (AtlasInput.locallySurjective X) V
  letI : PreservesFiniteLimits (CategoryTheory.SmallCoverDenseAdditive.sheafify G K) := by
    dsimp only [CategoryTheory.SmallCoverDenseAdditive.sheafify]
    infer_instance
  exact HasSheafify.mk' K AddCommGrpCat.{u}
    (CategoryTheory.SmallCoverDenseAdditive.adjunction G K)

/-- On quasi-coherent modules the specified counit is a monomorphism. Restriction
is faithful on QCoh, and its image of the counit is inverse to the proved unit
comparison; applying this to the quasi-coherent kernel detects its zero inclusion. -/
theorem extensionCounit_mono_of_quasicoherent (Z : Over S) (N : (ofOver Z).Modules)
    (hN : N.IsQuasicoherent) : Mono ((extensionAdjunction Z).counit.app N) := by
  letI : N.IsQuasicoherent := hN
  let R := Modules.restrictToScheme Z
  let E := (extension Z).obj (R.obj N)
  let c : E ⟶ N := (extensionAdjunction Z).counit.app N
  have hRN : (R.obj N).IsQuasicoherent :=
    Modules.restrictToScheme_isQuasicoherent Z N hN
  haveI : E.IsQuasicoherent :=
    CategoryTheory.ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent _)
      (extensionRepresentedModuleIso Z (R.obj N) hRN).symm
      (Modules.representedModule_isQuasicoherent Z (R.obj N) hRN)
  haveI : IsIso ((extensionAdjunction Z).unit.app (R.obj N)) := by
    letI : IsIso (extensionToRepresentedModule Z (R.obj N) hRN) :=
      (extensionRepresentedModuleIso Z (R.obj N) hRN).isIso_hom
    exact IsIso.of_isIso_fac_right (extensionToRepresentedModule_transpose Z (R.obj N) hRN)
  haveI : IsIso (R.map c) :=
    IsIso.of_isIso_fac_left ((extensionAdjunction Z).right_triangle_components N)
  have hRzero {A B : (ofOver Z).Modules} : R.map (0 : A ⟶ B) = 0 := by
    ext V x
    rfl
  have hι : R.map (kernel.ι c) = 0 := by
    apply (cancel_mono (R.map c)).mp
    rw [zero_comp, ← Functor.map_comp, kernel.condition, hRzero]
  have hzero : kernel.ι c = 0 := by
    let Kq : QCoh (ofOver Z) := ⟨kernel c, inferInstance⟩
    let Eq : QCoh (ofOver Z) := ⟨E, inferInstance⟩
    have hi : (⟨kernel.ι c⟩ : Kq ⟶ Eq) = ⟨0⟩ := by
      apply (QCoh.restrictToScheme Z).map_injective
      apply CategoryTheory.ObjectProperty.hom_ext
      change R.map (kernel.ι c) = R.map 0
      rw [hι, hRzero]
    exact congrArg (fun f : Kq ⟶ Eq ↦ f.hom) hi
  exact Preadditive.mono_of_kernel_zero hzero

/-- The counit is epic on quasi-coherent coefficients. Its cokernel is
quasi-coherent, so faithfulness of restriction detects its zero projection. -/
theorem extensionCounit_epi_of_quasicoherent (Z : Over S) (N : (ofOver Z).Modules)
    (hN : N.IsQuasicoherent) : Epi ((extensionAdjunction Z).counit.app N) := by
  letI : N.IsQuasicoherent := hN
  let R := Modules.restrictToScheme Z
  let E := (extension Z).obj (R.obj N)
  let c : E ⟶ N := (extensionAdjunction Z).counit.app N
  have hRN : (R.obj N).IsQuasicoherent :=
    Modules.restrictToScheme_isQuasicoherent Z N hN
  haveI : E.IsQuasicoherent :=
    CategoryTheory.ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent _)
      (extensionRepresentedModuleIso Z (R.obj N) hRN).symm
      (Modules.representedModule_isQuasicoherent Z (R.obj N) hRN)
  haveI : IsIso ((extensionAdjunction Z).unit.app (R.obj N)) := by
    letI : IsIso (extensionToRepresentedModule Z (R.obj N) hRN) :=
      (extensionRepresentedModuleIso Z (R.obj N) hRN).isIso_hom
    exact IsIso.of_isIso_fac_right (extensionToRepresentedModule_transpose Z (R.obj N) hRN)
  haveI : IsIso (R.map c) :=
    IsIso.of_isIso_fac_left ((extensionAdjunction Z).right_triangle_components N)
  have hRzero {A B : (ofOver Z).Modules} : R.map (0 : A ⟶ B) = 0 := by
    ext V x
    rfl
  have hπ : R.map (cokernel.π c) = 0 := by
    apply (cancel_epi (R.map c)).mp
    rw [comp_zero, ← Functor.map_comp, cokernel.condition, hRzero]
  have hzero : cokernel.π c = 0 := by
    let Nq : QCoh (ofOver Z) := ⟨N, inferInstance⟩
    let Cq : QCoh (ofOver Z) := ⟨cokernel c, inferInstance⟩
    have hq : (⟨cokernel.π c⟩ : Nq ⟶ Cq) = ⟨0⟩ := by
      apply (QCoh.restrictToScheme Z).map_injective
      apply CategoryTheory.ObjectProperty.hom_ext
      change R.map (cokernel.π c) = R.map 0
      rw [hπ, hRzero]
    exact congrArg (fun f : Nq ⟶ Cq ↦ f.hom) hq
  exact Preadditive.epi_of_cokernel_zero hzero

/-- The represented-module unit and faithful restriction detect both the
kernel and cokernel of the original counit. -/
theorem extensionCounit_isIso_of_quasicoherent (Z : Over S) (N : (ofOver Z).Modules)
    (hN : N.IsQuasicoherent) : IsIso ((extensionAdjunction Z).counit.app N) := by
  letI := extensionCounit_mono_of_quasicoherent Z N hN
  letI := extensionCounit_epi_of_quasicoherent Z N hN
  exact isIso_of_mono_of_epi _

/-! The actual extension map from the free chart sheaf is locally finite on the extension of the
restricted QCoh module.  This is the `LocalFiniteExpressionOf` form consumed by later descent
arguments and is stated for the concrete lift above. -/
set_option maxHeartbeats 400000 in
theorem chartExtensionGeneratorLift_localFiniteExpression {X : AlgebraicSpace S}
    (M : X.Modules) (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    SheafOfModules.Presentation.LocalFiniteExpressionOf
      (chartExtensionGeneratorLift M U P)
      (fun i ↦ SheafOfModules.freeSection
        (R := structureSheaf (ofOver U.left)) i) := by
  let N := (@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M
  let E := (extension U.left).obj ((Modules.restrictToScheme U.left).obj N)
  let c : E ⟶ N := (extensionAdjunction U.left).counit.app N
  letI : (SchemeEtaleModules.siteInverse U.left).IsEquivalence :=
    (SchemeEtaleModules.siteEquivalence U.left).symm.isEquivalence_functor
  letI : HasBinaryProducts (smallEtaleSite (ofOver U.left)) :=
    Adjunction.hasLimitsOfShape_of_equivalence (SchemeEtaleModules.siteInverse U.left)
  letI : ∀ V : smallEtaleSite (ofOver U.left),
      HasSheafify ((smallEtaleTopology (ofOver U.left)).over V) AddCommGrpCat.{u} :=
    smallEtaleOver_hasSheafify (ofOver U.left)
  haveI : N.IsQuasicoherent := (chartPresentation M U P).isQuasicoherent
  haveI : Mono c := extensionCounit_mono_of_quasicoherent U.left N inferInstance
  haveI : Mono c.val := by
    change Mono ((SheafOfModules.forget _).map c)
    infer_instance
  intro V x
  obtain ⟨s, hs, hlin⟩ := SheafOfModules.Presentation.localFiniteLinearExpression
    (chartPresentation M U P) ((c.val.app (Opposite.op V)).hom x)
  refine ⟨s, hs, ?_⟩
  intro W f hf
  obtain ⟨t, a, ha⟩ := hlin W f hf
  refine ⟨t, a, ?_⟩
  apply PresheafOfModules.injective_of_mono c.val (Opposite.op W)
  change (c.val.app (Opposite.op W)).hom ((E.val.map f.op).hom x) =
    (c.val.app (Opposite.op W)).hom
      (t.sum (fun i ↦ ((E.val.obj (Opposite.op W)).smul (a i)).hom
        ((SheafOfModules.sectionsMap (chartExtensionGeneratorLift M U P)
          (SheafOfModules.freeSection i)).val (Opposite.op W))))
  have hc := PresheafOfModules.naturality_apply c.val f.op x
  change (c.val.app (Opposite.op W)).hom ((E.val.map f.op).hom x) =
    (N.val.map f.op).hom ((c.val.app (Opposite.op V)).hom x) at hc
  rw [hc, ha, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change a i • (show N.val.obj (Opposite.op W) from
      ((chartPresentation M U P).generators.s i).val (Opposite.op W)) =
    (c.val.app (Opposite.op W)).hom
      (a i • (show E.val.obj (Opposite.op W) from
        (SheafOfModules.sectionsMap (chartExtensionGeneratorLift M U P)
          (SheafOfModules.freeSection i)).val (Opposite.op W)))
  rw [(c.val.app (Opposite.op W)).hom.map_smul]
  exact congrArg (fun y : N.val.obj (Opposite.op W) ↦ a i • y)
    (congrArg (fun z : N.sections ↦ z.val (Opposite.op W))
      (chartExtensionGeneratorLift_generator_counit M U P i)).symm

/-- The reverse generator map lies over the original presentation map. -/
@[reassoc]
theorem chartExtensionGeneratorLift_counit {X : AlgebraicSpace S} (M : X.Modules)
    (U : smallEtaleSite X)
    [HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u}]
    (P : (M.over U).Presentation) :
    chartExtensionGeneratorLift M U P ≫ (extensionAdjunction U.left).counit.app
      ((@Modules.restrictFunctor S (ofOver U.left) X U.hom U.prop).obj M) =
        (chartPresentation M U P).generators.π := by
  apply (SheafOfModules.freeHomEquiv _).injective
  funext i
  rw [SheafOfModules.freeHomEquiv_comp_apply]
  dsimp only [chartExtensionGeneratorLift]
  rw [Equiv.apply_symm_apply, extensionSectionLift_counit]
  exact congrFun ((SheafOfModules.freeHomEquiv _).apply_symm_apply
    (chartPresentation M U P).generators.s).symm i

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction

open Modules.RestrictToScheme
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}}

attribute [local instance] epsilonOpenRing_commRing epsilonChartRing_commRing

/-- Coefficient transport and any other source morphism preserve the actual unit
section on every refining chart. -/
theorem epsilonGeneratorAt_naturality (U : Over S) {M N : epsilonSource U}
    (f : M ⟶ N) (V : U.left.Opens) (T : smallEtaleSite (ofOver U))
    (j : T ⟶ (epsilon U).base.obj V) (m : M.val.obj (Opposite.op V)) :
    ((((epsilonPullback U).map f).val.app (Opposite.op T)).hom
      (epsilonGeneratorAt U M V T j m)) =
        epsilonGeneratorAt U N V T j ((f.val.app (Opposite.op V)).hom m) := by
  unfold epsilonGeneratorAt
  rw [PresheafOfModules.naturality_apply]
  exact congrArg (((epsilonPullback U).obj N).val.map j.op).hom
    (congrArg (fun g ↦ (g.val.app (Opposite.op V)).hom m)
      ((epsilonAdjunction U).unit.naturality f)).symm

/-- On an affine open and an affine étale chart above it, the canonical tensor
comparison surjects onto sections of the actual sheafified inverse image.
Quasi-coherence is imposed on the scheme module obtained by the specified open
coefficient equivalence. No finiteness hypothesis on that module is needed.

The represented-module comparison is constructed above from the original unit
and affine pullback tensors, with both cancellation laws proved before the
extension unit/counit isomorphism certificates. We use its explicit inverse and
the affine tensor computation, then transport the original unit back to `M`. -/
theorem epsilonTensorComparison_surjective_affine (U : Over S)
    (M : epsilonSource U)
    (hM : ((opensModuleEquivalence U).inverse.obj M).IsQuasicoherent)
    (V : U.left.Opens) [IsAffine V.toScheme]
    (T : smallEtaleSite (ofOver U)) [IsAffine T.left.left]
    (j : T ⟶ (epsilon U).base.obj V) :
    Function.Surjective (epsilonTensorComparison U M V T j) := by
  let N := (opensModuleEquivalence U).inverse.obj M
  let e := (opensModuleEquivalence U).counitIso.app M
  let q := (epsilonPullback U).map e.hom
  let p := representedModuleToExtension U N hM
  let a := representedModuleOpenAffineTensorIso U N hM V j
  have h : ∀ t, ∃ z, epsilonTensorComparison U M V T j z =
      (q.val.app (Opposite.op T)).hom
        ((p.val.app (Opposite.op T)).hom (a.hom.hom t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
        refine ⟨0, ?_⟩
        rw [(epsilonTensorComparison U M V T j).hom.map_zero, a.hom.hom.map_zero,
          (p.val.app (Opposite.op T)).hom.map_zero,
          (q.val.app (Opposite.op T)).hom.map_zero]
    | tmul r m =>
        let s := extensionOpenSection U N V m
        refine ⟨r ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T j] s, ?_⟩
        dsimp only [a, p]
        rw [epsilonTensorComparison_tmul,
          representedModuleOpenAffineTensorIso_tmul U N hM V j
            (show Γ(T.left.left, ⊤) from r) m,
          representedModuleToExtension_generator U N hM V j
            (show Γ(T.left.left, ⊤) from r) (extensionOpenSection U N V m),
          (q.val.app (Opposite.op T)).hom.map_smul]
        apply congrArg (fun x ↦ r • x)
        change epsilonGeneratorAt U M V T j s =
          (q.val.app (Opposite.op T)).hom
            (epsilonGeneratorAt U ((opensModuleEquivalence U).functor.obj N) V T j s)
        exact (epsilonGeneratorAt_naturality U e.hom V T j s).symm
    | add t₁ t₂ ht₁ ht₂ =>
        obtain ⟨z₁, hz₁⟩ := ht₁
        obtain ⟨z₂, hz₂⟩ := ht₂
        refine ⟨z₁ + z₂, ?_⟩
        rw [(epsilonTensorComparison U M V T j).hom.map_add, a.hom.hom.map_add,
          (p.val.app (Opposite.op T)).hom.map_add,
          (q.val.app (Opposite.op T)).hom.map_add]
        exact congrArg₂ (· + ·) hz₁ hz₂
  intro y
  let y' := (((epsilonPullback U).map e.inv).val.app (Opposite.op T)).hom y
  let x := ((extensionToRepresentedModule U N hM).val.app (Opposite.op T)).hom y'
  obtain ⟨z, hz⟩ := h (a.inv.hom x)
  have ha : a.hom.hom (a.inv.hom x) = x :=
    ConcreteCategory.congr_hom a.inv_hom_id x
  rw [ha] at hz
  have hp : (p.val.app (Opposite.op T)).hom x = y' :=
    congrArg (fun f ↦ (f.val.app (Opposite.op T)).hom y')
      (extensionToRepresentedModule_representedModuleToExtension U N hM)
  have he : (q.val.app (Opposite.op T)).hom y' = y :=
    congrArg (fun f ↦ (f.val.app (Opposite.op T)).hom y)
      ((epsilonPullback U).mapIso e).inv_hom_id
  exact ⟨z, hz.trans ((congrArg (q.val.app (Opposite.op T)).hom hp).trans he)⟩

/-- Explicit transport of sections from the open subscheme to the original
coefficient presentation. Both directions use the native restriction isomorphism. -/
def epsilonOpenSectionIso (U : Over S) (M : epsilonSource U) (V : U.left.Opens) :
    Scheme.Modules.PullbackSections.sectionModule
      ((Scheme.Modules.restrictFunctor V.ι).obj ((opensModuleEquivalence U).inverse.obj M)) ≅
        M.val.obj (Opposite.op V) := by
  let N := (opensModuleEquivalence U).inverse.obj M
  let A := Scheme.Modules.PullbackSections.sectionModule
    ((Scheme.Modules.restrictFunctor V.ι).obj N)
  let B := M.val.obj (Opposite.op V)
  letI : Module (epsilonOpenRing U V) B := B.isModule
  letI : Module (epsilonOpenRing U V) A := A.isModule
  let f : A ⟶ B := @ModuleCat.ofHom _ _ A B A.isAddCommGroup A.isModule
    B.isAddCommGroup B.isModule
    { toFun := extensionOpenSection U N V
      map_add' := (extensionOpenSection U N V).map_add
      map_smul' := by
        intro r m
        rw [extensionOpenSection_smul]
        exact congrArg (fun a : epsilonOpenRing U V ↦
          @SMul.smul (epsilonOpenRing U V) B (inferInstanceAs (SMul (epsilonOpenRing U V) B))
            a (extensionOpenSection U N V m))
          (opensCoefficientIso_hom_inv_apply U V r) }
  let d := extensionOpenSectionAddIso U N V
  refine
    { hom := f
      inv := @ModuleCat.ofHom _ _ B A B.isAddCommGroup B.isModule A.isAddCommGroup A.isModule
        { toFun := fun x ↦ d.inv.hom x
          map_add' := fun x y ↦ d.inv.hom.map_add x y
          map_smul' := ?_ }
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · intro r m
    apply (ConcreteCategory.bijective_of_isIso d.hom).1
    have hb : ∀ z : B, f.hom (d.inv.hom z) = z := fun z ↦ d.inv_hom_id_apply z
    have h := f.hom.map_smul r (d.inv.hom m)
    rw [hb] at h
    exact (hb (r • m)).trans h.symm
  · ext x
    change d.inv (d.hom x) = x
    exact d.hom_inv_id_apply x
  · ext x
    change d.hom (d.inv x) = x
    exact d.inv_hom_id_apply x

/-- Tensor transport uses only the explicit open-section isomorphism. -/
def epsilonOpenTensorIso (U : Over S) (M : epsilonSource U) (V : U.left.Opens)
    (T : smallEtaleSite (ofOver U)) (j : T ⟶ (epsilon U).base.obj V) :=
  (ModuleCat.extendScalars (epsilonSectionRingMap U V T j)).mapIso
    (epsilonOpenSectionIso U M V)

set_option maxHeartbeats 1600000 in
/-- The transported tensor comparison agrees with the represented-module
calculation as an entire module morphism. -/
theorem epsilonOpenTensorIso_comparison (U : Over S) (M : epsilonSource U)
    (hM : ((opensModuleEquivalence U).inverse.obj M).IsQuasicoherent)
    (V : U.left.Opens) [IsAffine V.toScheme]
    (T : smallEtaleSite (ofOver U)) [IsAffine T.left.left]
    (j : T ⟶ (epsilon U).base.obj V) :
    (epsilonOpenTensorIso U M V T j).hom ≫ epsilonTensorComparison U M V T j =
      (representedModuleOpenAffineTensorIso U
        ((opensModuleEquivalence U).inverse.obj M) hM V j).hom ≫
      (representedModuleToExtension U ((opensModuleEquivalence U).inverse.obj M) hM).val.app
        (Opposite.op T) ≫
      ((epsilonPullback U).map ((opensModuleEquivalence U).counitIso.app M).hom).val.app
        (Opposite.op T) := by
  let N := (opensModuleEquivalence U).inverse.obj M
  let e := (opensModuleEquivalence U).counitIso.app M
  apply ModuleCat.hom_ext
  ext t
  change epsilonTensorComparison U M V T j
    (((ModuleCat.extendScalars (epsilonSectionRingMap U V T j)).map
      (epsilonOpenSectionIso U M V).hom).hom t) =
    (((epsilonPullback U).map e.hom).val.app (Opposite.op T)).hom
      (((representedModuleToExtension U N hM).val.app (Opposite.op T)).hom
        ((representedModuleOpenAffineTensorIso U N hM V j).hom.hom t))
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [((ModuleCat.extendScalars (epsilonSectionRingMap U V T j)).map
        (epsilonOpenSectionIso U M V).hom).hom.map_zero,
      (epsilonTensorComparison U M V T j).hom.map_zero,
      (representedModuleOpenAffineTensorIso U N hM V j).hom.hom.map_zero,
      ((representedModuleToExtension U N hM).val.app (Opposite.op T)).hom.map_zero,
      (((epsilonPullback U).map e.hom).val.app (Opposite.op T)).hom.map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul r m =>
    change epsilonTensorComparison U M V T j
      (((ModuleCat.extendScalars (epsilonSectionRingMap U V T j)).map
        (epsilonOpenSectionIso U M V).hom).hom _) = _
    rw [ModuleCat.ExtendScalars.map_tmul]
    change epsilonTensorComparison U M V T j
      (r ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T j]
        extensionOpenSection U N V m) = _
    rw [epsilonTensorComparison_tmul]
    erw [representedModuleOpenAffineTensorIso_tmul U N hM V j
      (show Γ(T.left.left, ⊤) from r) m]
    rw [representedModuleToExtension_generator U N hM V j, map_smul]
    exact congrArg (fun x ↦ r • x)
      (epsilonGeneratorAt_naturality U e.hom V T j
        (extensionOpenSection U N V m)).symm

set_option maxHeartbeats 1600000 in
/-- Injectivity follows from the explicit section transport and the two already
proved represented-module cancellation laws, before the final extension IsIso results. -/
theorem epsilonTensorComparison_injective_affine (U : Over S)
    (M : epsilonSource U)
    (hM : ((opensModuleEquivalence U).inverse.obj M).IsQuasicoherent)
    (V : U.left.Opens) [IsAffine V.toScheme]
    (T : smallEtaleSite (ofOver U)) [IsAffine T.left.left]
    (j : T ⟶ (epsilon U).base.obj V) :
    Function.Injective (epsilonTensorComparison U M V T j) := by
  let N := (opensModuleEquivalence U).inverse.obj M
  let b := epsilonOpenTensorIso U M V T j
  let a := representedModuleOpenAffineTensorIso U N hM V j
  let p := representedModuleToExtension U N hM
  let q := (epsilonPullback U).mapIso ((opensModuleEquivalence U).counitIso.app M)
  have hp : Function.Injective (p.val.app (Opposite.op T)).hom := by
    intro x y h
    have h' := congrArg
      ((extensionToRepresentedModule U N hM).val.app (Opposite.op T)).hom h
    have hl : ∀ z, ((extensionToRepresentedModule U N hM).val.app (Opposite.op T)).hom
        ((p.val.app (Opposite.op T)).hom z) = z := fun z ↦
      congrArg (fun f ↦ (f.val.app (Opposite.op T)).hom z)
        (representedModuleToExtension_extensionToRepresentedModule U N hM)
    simpa only [hl] using h'
  intro x y h
  have hc := epsilonOpenTensorIso_comparison U M hM V T j
  have hx := ConcreteCategory.congr_hom hc (b.inv.hom x)
  have hy := ConcreteCategory.congr_hom hc (b.inv.hom y)
  change epsilonTensorComparison U M V T j (b.hom.hom (b.inv.hom x)) =
    (q.hom.val.app (Opposite.op T)).hom
      ((p.val.app (Opposite.op T)).hom (a.hom.hom (b.inv.hom x))) at hx
  change epsilonTensorComparison U M V T j (b.hom.hom (b.inv.hom y)) =
    (q.hom.val.app (Opposite.op T)).hom
      ((p.val.app (Opposite.op T)).hom (a.hom.hom (b.inv.hom y))) at hy
  have hbz : ∀ z, b.hom.hom (b.inv.hom z) = z := fun z ↦
    ConcreteCategory.congr_hom b.inv_hom_id z
  rw [hbz] at hx hy
  have hq := hx.symm.trans (h.trans hy)
  have hq' := congrArg (q.inv.val.app (Opposite.op T)).hom hq
  have hqz : ∀ z, (q.inv.val.app (Opposite.op T)).hom
      ((q.hom.val.app (Opposite.op T)).hom z) = z := fun z ↦
    congrArg (fun f ↦ (f.val.app (Opposite.op T)).hom z) q.hom_inv_id
  have hxy := hp (by simpa only [hqz] using hq')
  have hb := (ConcreteCategory.bijective_of_isIso a.hom).1 hxy
  have := congrArg b.hom.hom hb
  simpa only [hbz] using this

/-- The affine tensor comparison is a genuine bijection. -/
theorem epsilonTensorComparison_bijective_affine (U : Over S)
    (M : epsilonSource U)
    (hM : ((opensModuleEquivalence U).inverse.obj M).IsQuasicoherent)
    (V : U.left.Opens) [IsAffine V.toScheme]
    (T : smallEtaleSite (ofOver U)) [IsAffine T.left.left]
    (j : T ⟶ (epsilon U).base.obj V) :
    Function.Bijective (epsilonTensorComparison U M V T j) :=
  ⟨epsilonTensorComparison_injective_affine U M hM V T j,
    epsilonTensorComparison_surjective_affine U M hM V T j⟩

theorem epsilonTensorComparison_isIso_affine (U : Over S)
    (M : epsilonSource U)
    (hM : ((opensModuleEquivalence U).inverse.obj M).IsQuasicoherent)
    (V : U.left.Opens) [IsAffine V.toScheme]
    (T : smallEtaleSite (ofOver U)) [IsAffine T.left.left]
    (j : T ⟶ (epsilon U).base.obj V) :
    IsIso (epsilonTensorComparison U M V T j) := by
  exact (ConcreteCategory.isIso_iff_bijective _).2
    (epsilonTensorComparison_bijective_affine U M hM V T j)

/-- The specified local tensor isomorphism, whose forward map is the actual
  sheafified comparison above. -/
noncomputable def epsilonTensorIso (U : Over S)
    (M : epsilonSource U)
    (hM : ((opensModuleEquivalence U).inverse.obj M).IsQuasicoherent)
    (V : U.left.Opens) [IsAffine V.toScheme]
    (T : smallEtaleSite (ofOver U)) [IsAffine T.left.left]
    (j : T ⟶ (epsilon U).base.obj V) :
    (ModuleCat.extendScalars (epsilonSectionRingMap U V T j)).obj
      (M.val.obj (Opposite.op V)) ≅
        ((epsilonPullback U).obj M).val.obj (Opposite.op T) :=
  by
    letI hIso : IsIso (epsilonTensorComparison U M V T j) :=
      epsilonTensorComparison_isIso_affine U M hM V T j
    exact asIso (epsilonTensorComparison U M V T j)

@[simp] theorem epsilonTensorIso_hom (U : Over S)
    (M : epsilonSource U)
    (hM : ((opensModuleEquivalence U).inverse.obj M).IsQuasicoherent)
    (V : U.left.Opens) [IsAffine V.toScheme]
    (T : smallEtaleSite (ofOver U)) [IsAffine T.left.left]
    (j : T ⟶ (epsilon U).base.obj V) :
    (epsilonTensorIso U M hM V T j).hom = epsilonTensorComparison U M V T j := by
  simp [epsilonTensorIso]

theorem epsilonTensorIso_hom_inv_id (U : Over S)
    (M : epsilonSource U)
    (hM : ((opensModuleEquivalence U).inverse.obj M).IsQuasicoherent)
    (V : U.left.Opens) [IsAffine V.toScheme]
    (T : smallEtaleSite (ofOver U)) [IsAffine T.left.left]
    (j : T ⟶ (epsilon U).base.obj V) :
    (epsilonTensorIso U M hM V T j).hom ≫
        (epsilonTensorIso U M hM V T j).inv = 𝟙 _ :=
  (epsilonTensorIso U M hM V T j).hom_inv_id

theorem epsilonTensorIso_inv_hom_id (U : Over S)
    (M : epsilonSource U)
    (hM : ((opensModuleEquivalence U).inverse.obj M).IsQuasicoherent)
    (V : U.left.Opens) [IsAffine V.toScheme]
    (T : smallEtaleSite (ofOver U)) [IsAffine T.left.left]
    (j : T ⟶ (epsilon U).base.obj V) :
    (epsilonTensorIso U M hM V T j).inv ≫
        (epsilonTensorIso U M hM V T j).hom = 𝟙 _ :=
  (epsilonTensorIso U M hM V T j).inv_hom_id

@[simp] theorem epsilonTensorIso_tmul (U : Over S)
    (M : epsilonSource U)
    (hM : ((opensModuleEquivalence U).inverse.obj M).IsQuasicoherent)
    (V : U.left.Opens) [IsAffine V.toScheme]
    (T : smallEtaleSite (ofOver U)) [IsAffine T.left.left]
    (j : T ⟶ (epsilon U).base.obj V)
    (a : (structureSheaf (ofOver U)).obj.obj (Opposite.op T))
    (m : M.val.obj (Opposite.op V)) :
    (epsilonTensorIso U M hM V T j).hom.hom
      (a ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T j] m) =
        a • epsilonGeneratorAt U M V T j m :=
  by rw [epsilonTensorIso_hom]
     exact epsilonTensorComparison_tmul U M V T j a m

@[simp] theorem epsilonTensorIso_one_tmul (U : Over S)
    (M : epsilonSource U)
    (hM : ((opensModuleEquivalence U).inverse.obj M).IsQuasicoherent)
    (V : U.left.Opens) [IsAffine V.toScheme]
    (T : smallEtaleSite (ofOver U)) [IsAffine T.left.left]
    (j : T ⟶ (epsilon U).base.obj V) (m : M.val.obj (Opposite.op V)) :
    (epsilonTensorIso U M hM V T j).hom.hom
      ((1 : (structureSheaf (ofOver U)).obj.obj (Opposite.op T))
        ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T j] m) =
      epsilonGeneratorAt U M V T j m :=
  by rw [epsilonTensorIso_hom]
     exact epsilonTensorComparison_one_tmul U M V T j m

/-- The affine local isomorphisms commute with refinement as entire morphisms. -/
theorem epsilonTensorIso_restrict (U : Over S) (M : epsilonSource U)
    (hM : ((opensModuleEquivalence U).inverse.obj M).IsQuasicoherent)
    (V : U.left.Opens) [IsAffine V.toScheme]
    (T T' : smallEtaleSite (ofOver U)) [IsAffine T.left.left] [IsAffine T'.left.left]
    (j : T ⟶ (epsilon U).base.obj V) (f : T' ⟶ T) :
    (epsilonTensorIso U M hM V T j).hom ≫ ((epsilonPullback U).obj M).val.map f.op =
      epsilonTensorRestriction U M V T T' j f ≫
        (ModuleCat.restrictScalars (((structureSheaf (ofOver U)).obj.map f.op).hom)).map
          (epsilonTensorIso U M hM V T' (f ≫ j)).hom := by
  simp only [epsilonTensorIso_hom]
  exact epsilonTensorComparison_restrict U M V T T' j f

/-- Under the affine tensor identification, the actual counit evaluates
`a ⊗ m` as `a` times the restriction of `m`. -/
theorem epsilonCounit_tensorIso_tmul (U : Over S) (M : (ofOver U).Modules)
    (hM : ((opensModuleEquivalence U).inverse.obj
      ((epsilon U).modulePushforward.obj M)).IsQuasicoherent)
    (V : U.left.Opens) [IsAffine V.toScheme]
    (T : smallEtaleSite (ofOver U)) [IsAffine T.left.left]
    (j : T ⟶ (epsilon U).base.obj V)
    (a : (structureSheaf (ofOver U)).obj.obj (Opposite.op T))
    (m : ((epsilon U).modulePushforward.obj M).val.obj (Opposite.op V)) :
    ((((epsilonAdjunction U).counit.app M).val.app (Opposite.op T)).hom
      ((epsilonTensorIso U ((epsilon U).modulePushforward.obj M) hM V T j).hom.hom
        (a ⊗ₜ[epsilonOpenRing U V, epsilonSectionRingMap U V T j] m))) =
      a • (M.val.map j.op).hom m := by
  rw [epsilonTensorIso_hom]
  exact epsilonCounit_tensorComparison_tmul U M V T j a m

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction
