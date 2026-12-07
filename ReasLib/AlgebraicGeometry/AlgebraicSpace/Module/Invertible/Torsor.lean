module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Invertible.LaurentAlgebra
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.StructureModule.Carrier
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Symmetric
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Universal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertiblePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.SectionTensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Qcqs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RepresentableConditions

/-! # The multiplicative torsor of an invertible module -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.ConcreteCategory CategoryTheory.Functor
open CategoryTheory.MonoidalCategory.InvertiblePower
open Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.IdealSubobject
open SheafOfModules.RingedSite SheafOfModules.RingedSite.ModuleSheafification
open RingedSite.ToposHom IsLocalRing TopologicalSpace
open scoped DirectSum TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem torsor_modulePushforward_forget_inv {Y : AlgebraicSpace S} (h : Y ⟶ X) (M : Y.Modules) :
    (ModulePushforward.forgetIso (ringedToposHom h)).inv.app M = 𝟙 _ := by
  simp [ModulePushforward.forgetIso, ModulePushforward.scalarForgetIso,
    MorphismOfTopoiIn.moduleDirectImageForgetIso,
    Sheaf.InternalModule.fromInternalUnderlyingIso,
    Sheaf.InternalModule.toInternalForgetIso, Sheaf.InternalModule.fromToIso,
    Sheaf.InternalModule.Comparison.fromToAppIso,
    Sheaf.InternalModule.Comparison.fromToHom,
    Sheaf.InternalModule.Comparison.fromToInv]
  rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem torsor_commRingPushforward_forget_hom {Y : AlgebraicSpace S} (h : Y ⟶ X) :
    (commRingPushforwardForgetTypeIso h).hom.app (commStructureSheaf Y) = 𝟙 _ := by
  simp [commRingPushforwardForgetTypeIso, commRingPushforwardUnderlyingIso,
    commRingPushforwardForgetIso, ringPushforwardForgetIso,
    EtaleRingedTopos.forgetIso, MorphismOfTopoiIn.ringDirectImageForgetIso,
    Sheaf.InternalRing.fromInternalForgetIso, Sheaf.InternalRing.toInternalForgetIso]
  rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem torsor_directStructureMap_eq {Y : AlgebraicSpace S} (h : Y ⟶ X) :
    (ringedToposHom h).directStructureMap = structureSheafMap h := by
  have hs := toRingedToposHom_directStructureMap h
    (A := commStructureSheaf X) (B := commStructureSheaf Y) (structureSheafMap h)
  change
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
        (ringedToposHom h).directStructureMap ≫
      (ringPushforwardForgetIso h).hom.app (structureSheaf Y) =
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map (structureSheafMap h) ≫
      (ringPushforwardForgetIso h).hom.app (structureSheaf Y) at hs
  have hs' := (cancel_mono ((ringPushforwardForgetIso h).hom.app (structureSheaf Y))).mp hs
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply RingCat.hom_ext
  apply RingHom.ext
  intro r
  exact congrArg (fun k ↦ k.hom.app U r) hs'

/-- The canonical `G_m`-torsor of an invertible `𝒪_X`-module. -/
noncomputable def gmTorsor (L : X.Modules) [isInvertibleObject L] : AlgebraicSpace S :=
  relativeSpec (invertibleLaurentAlgebra L)

/-- The structure morphism `q : T ⟶ X` of the `G_m`-torsor of `L`. -/
noncomputable def gmTorsorπ (L : X.Modules) [isInvertibleObject L] : gmTorsor L ⟶ X :=
  relativeSpecπ (invertibleLaurentAlgebra L)

/-- The `G_m`-torsor is the relative spectrum of the tensor-power algebra. -/
theorem gmTorsor_def (L : X.Modules) [isInvertibleObject L] :
    gmTorsor L = relativeSpec (invertibleLaurentAlgebra L) :=
  rfl

/-- The structure morphism of the `G_m`-torsor is the relative-spectrum projection. -/
theorem gmTorsorπ_def (L : X.Modules) [isInvertibleObject L] :
    gmTorsorπ L = relativeSpecπ (invertibleLaurentAlgebra L) :=
  rfl

/-- The Laurent algebra maps to the structure sheaf of its own relative spectrum by the universal counit. -/
noncomputable def invertibleLaurentToPushforward (L : X.Modules) [isInvertibleObject L] :
    invertibleLaurentSheaf L ⟶
      (commRingPushforward (gmTorsorπ L)).obj (commStructureSheaf (gmTorsor L)) :=
  (relativeSpecUniversalAlgebraMap (invertibleLaurentAlgebra L)).right

/-- The commutative pushforward `q_* 𝒪_T`, regarded as an `𝒪_X`-module by restriction
of scalars along `q^♯`. -/
noncomputable def gmTorsorπ_commPushforwardModule (L : X.Modules)
    [isInvertibleObject L] : X.Modules :=
  ofComm
    ((restrictionAlong (commStructureSheafMap (gmTorsorπ L))).obj
      (unitModule (smallEtaleTopology X)
        ((commRingPushforward (gmTorsorπ L)).obj
          (commStructureSheaf (gmTorsor L)))))

/-- Component of the tautological comparison `⨁_n L^{⊗ n} ⟶ q_* 𝒪_T` at an étale
object, as a morphism of `𝒪_X`-modules. -/
noncomputable def gmTorsorπ_laurentToPushforwardApp (L : X.Modules)
    [isInvertibleObject L] (U : (smallEtaleSite X)ᵒᵖ) :
    (invertibleLaurentModule L).val.obj U ⟶
      (gmTorsorπ_commPushforwardModule L).val.obj U :=
  @ModuleCat.ofHom ((structureSheaf X).obj.obj U) _
    ((invertibleLaurentModule L).val.obj U)
    ((gmTorsorπ_commPushforwardModule L).val.obj U)
    ((invertibleLaurentModule L).val.obj U).isAddCommGroup
    ((invertibleLaurentModule L).val.obj U).isModule
    ((gmTorsorπ_commPushforwardModule L).val.obj U).isAddCommGroup
    ((gmTorsorπ_commPushforwardModule L).val.obj U).isModule
    { toFun := fun x =>
        ((InducedCategory.Hom.hom
            (invertibleLaurentToPushforward L)).app U).hom x
      map_add' := by
        intro x y
        exact map_add ((InducedCategory.Hom.hom (invertibleLaurentToPushforward L)).app U).hom x y
      map_smul' := by
        intro r x
        let f : (invertibleLaurentSheaf L).obj.obj U →+*
            ((commRingPushforward (gmTorsorπ L)).obj
              (commStructureSheaf (gmTorsor L))).obj.obj U :=
          ((InducedCategory.Hom.hom (invertibleLaurentToPushforward L)).app U).hom
        let a : (invertibleLaurentSheaf L).obj.obj U := x
        let r' : (invertibleLaurentSheaf L).obj.obj U :=
          ((InducedCategory.Hom.hom (invertibleLaurentStructureMap L)).app U).hom r
        let r'' : ((commRingPushforward (gmTorsorπ L)).obj
            (commStructureSheaf (gmTorsor L))).obj.obj U :=
          ((InducedCategory.Hom.hom (commStructureSheafMap (gmTorsorπ L))).app U).hom r
        change f (r' * a) = r'' * f a
        have hw := congrArg (fun g ↦ ((InducedCategory.Hom.hom g).app U).hom r)
          (relativeSpecUniversalAlgebraMap (invertibleLaurentAlgebra L)).w
        change f r' = r'' at hw
        rw [map_mul, hw] }

/-- Underlying module morphism of the tautological comparison `⨁_n L^{⊗ n} ⟶ q_* 𝒪_T`
in the commutative pushforward presentation. -/
noncomputable def gmTorsorπ_laurentToCommPushforward (L : X.Modules)
    [isInvertibleObject L] :
    invertibleLaurentModule L ⟶ gmTorsorπ_commPushforwardModule L where
  val :=
    { app := fun U => gmTorsorπ_laurentToPushforwardApp L U
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact congrArg (fun f ↦ f.hom x)
          ((InducedCategory.Hom.hom (invertibleLaurentToPushforward L)).naturality i) }

/-- The structure module `𝒪_T` in the commutative étale presentation. -/
noncomputable def gmTorsorStructureModule (L : X.Modules)
    [isInvertibleObject L] : (gmTorsor L).Modules :=
  ofComm
    ((restrictionAlong (𝟙 (commStructureSheaf (gmTorsor L)))).obj
      (unitModule (smallEtaleTopology (gmTorsor L))
        (commStructureSheaf (gmTorsor L))))

/-- Type-valued comparison of the commutative pushforward unit with the module
pushforward of `gmTorsorStructureModule`. -/
noncomputable def gmTorsorπ_commPushforwardToModulePushforwardUnderlying
    (L : X.Modules) [isInvertibleObject L] :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj
        (gmTorsorπ_commPushforwardModule L) ⟶
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj
        ((pushforward (gmTorsorπ L)).obj (gmTorsorStructureModule L)) :=
  ConormalAlgebra.restrictionUnitCarrierToForget (commStructureSheafMap (gmTorsorπ L)) ≫
    (commRingPushforwardForgetTypeIso (gmTorsorπ L)).hom.app
      (commStructureSheaf (gmTorsor L)) ≫
    (typePushforward (gmTorsorπ L)).map
      (ConormalAlgebra.forgetToRestrictionUnitCarrier (𝟙 (commStructureSheaf (gmTorsor L)))) ≫
    (ModulePushforward.forgetIso (ringedToposHom (gmTorsorπ L))).inv.app
      (gmTorsorStructureModule L)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison of the two presentations of `q_* 𝒪_T` preserves addition. -/
theorem gmTorsorπ_commPushforwardToModulePushforwardUnderlying_add
    (L : X.Modules) [isInvertibleObject L] (U : (smallEtaleSite X)ᵒᵖ)
    (x y : (gmTorsorπ_commPushforwardModule L).val.obj U) :
    Sheaf.InternalModule.underlyingApp (structureSheaf X)
      (gmTorsorπ_commPushforwardToModulePushforwardUnderlying L) U (x + y) =
    Sheaf.InternalModule.underlyingApp (structureSheaf X)
        (gmTorsorπ_commPushforwardToModulePushforwardUnderlying L) U x +
      Sheaf.InternalModule.underlyingApp (structureSheaf X)
        (gmTorsorπ_commPushforwardToModulePushforwardUnderlying L) U y := by
  have hc : ConormalAlgebra.forgetToRestrictionUnitCarrier
      (𝟙 (commStructureSheaf (gmTorsor L))) = 𝟙 _ := by rfl
  unfold Sheaf.InternalModule.underlyingApp
    gmTorsorπ_commPushforwardToModulePushforwardUnderlying
  simp only [hc, torsor_modulePushforward_forget_inv,
    torsor_commRingPushforward_forget_hom, CategoryTheory.Functor.map_id]
  rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison of the two presentations of `q_* 𝒪_T` preserves scalars. -/
theorem gmTorsorπ_commPushforwardToModulePushforwardUnderlying_smul
    (L : X.Modules) [isInvertibleObject L] (U : (smallEtaleSite X)ᵒᵖ)
    (r : (structureSheaf X).obj.obj U)
    (x : (gmTorsorπ_commPushforwardModule L).val.obj U) :
    Sheaf.InternalModule.underlyingApp (structureSheaf X)
      (gmTorsorπ_commPushforwardToModulePushforwardUnderlying L) U (r • x) =
    r • Sheaf.InternalModule.underlyingApp (structureSheaf X)
      (gmTorsorπ_commPushforwardToModulePushforwardUnderlying L) U x := by
  let h := gmTorsorπ L
  have hc : ConormalAlgebra.forgetToRestrictionUnitCarrier
      (𝟙 (commStructureSheaf (gmTorsor L))) = 𝟙 _ := by rfl
  unfold Sheaf.InternalModule.underlyingApp
    gmTorsorπ_commPushforwardToModulePushforwardUnderlying
  simp only [hc, torsor_modulePushforward_forget_inv,
    torsor_commRingPushforward_forget_hom, CategoryTheory.Functor.map_id]
  let a : ((ringPushforward h).obj (structureSheaf (gmTorsor L))).obj.obj U := x
  let b : ((ringPushforward h).obj (structureSheaf (gmTorsor L))).obj.obj U :=
    ((ringedToposHom h).directStructureMap.hom.app U).hom r
  change ((structureSheafMap h).hom.app U).hom r * a = b * a
  have hv := congrArg (fun k ↦ (k.hom.app U).hom r) (torsor_directStructureMap_eq h)
  change b = ((structureSheafMap h).hom.app U).hom r at hv
  rw [hv]

/-- Module comparison `q_* 𝒪_T` from the commutative presentation to module
pushforward of `gmTorsorStructureModule`. -/
noncomputable def gmTorsorπ_commPushforwardToModulePushforward (L : X.Modules)
    [isInvertibleObject L] :
    gmTorsorπ_commPushforwardModule L ⟶
      (pushforward (gmTorsorπ L)).obj (gmTorsorStructureModule L) :=
  Sheaf.InternalModule.homOfUnderlying (structureSheaf X)
    (gmTorsorπ_commPushforwardToModulePushforwardUnderlying L)
    (gmTorsorπ_commPushforwardToModulePushforwardUnderlying_add L)
    (gmTorsorπ_commPushforwardToModulePushforwardUnderlying_smul L)

/-- Underlying module morphism of the tautological comparison `⨁_n L^{⊗ n} ⟶ q_* 𝒪_T`. -/
noncomputable def gmTorsorπ_laurentToPushforward (L : X.Modules)
    [isInvertibleObject L] :
    invertibleLaurentModule L ⟶
      (pushforward (gmTorsorπ L)).obj (gmTorsorStructureModule L) :=
  gmTorsorπ_laurentToCommPushforward L ≫
    gmTorsorπ_commPushforwardToModulePushforward L

/-- Identify the commutative structure module of `T` with the tensor unit of
`T.Modules`. -/
noncomputable def gmTorsorStructureModuleToTensorUnit (L : X.Modules)
    [isInvertibleObject L] :
    gmTorsorStructureModule L ⟶ 𝟙_ (gmTorsor L).Modules :=
  Sheaf.InternalModule.homOfUnderlying (structureSheaf (gmTorsor L))
    (ConormalAlgebra.restrictionUnitCarrierToForget (𝟙 (commStructureSheaf (gmTorsor L))) ≫
      forgetToStructureUnitCarrier (gmTorsor L) ≫
      (Sheaf.InternalModule.ToInternal.underlying
          (structureSheaf (gmTorsor L))).map
        (structureModuleIsoTensorUnit (gmTorsor L)).hom)
    (fun U x y ↦ by
      change ((structureModuleIsoTensorUnit (gmTorsor L)).hom.val.app U).hom (x + y) = _
      exact map_add _ x y)
    (fun U r x ↦ by
      change ((structureModuleIsoTensorUnit (gmTorsor L)).hom.val.app U).hom (r • x) = _
      exact map_smul _ r x)

/-- Reverse comparison of the commutative structure module of `T` with the
tensor unit of `T.Modules`. -/
noncomputable def tensorUnitToGmTorsorStructureModule (L : X.Modules)
    [isInvertibleObject L] :
    𝟙_ (gmTorsor L).Modules ⟶ gmTorsorStructureModule L :=
  Sheaf.InternalModule.homOfUnderlying (structureSheaf (gmTorsor L))
    ((Sheaf.InternalModule.ToInternal.underlying
          (structureSheaf (gmTorsor L))).map
        (structureModuleIsoTensorUnit (gmTorsor L)).inv ≫
      structureUnitCarrierToForget (gmTorsor L) ≫
      ConormalAlgebra.forgetToRestrictionUnitCarrier (𝟙 (commStructureSheaf (gmTorsor L))))
    (fun U x y ↦ by
      change ((structureModuleIsoTensorUnit (gmTorsor L)).inv.val.app U).hom (x + y) = _
      exact map_add _ x y)
    (fun U r x ↦ by
      change ((structureModuleIsoTensorUnit (gmTorsor L)).inv.val.app U).hom (r • x) = _
      exact map_smul _ r x)

/-- Canonical isomorphism of the commutative structure module of `T` with the
tensor unit `𝒪_T`. -/
noncomputable def gmTorsorStructureModuleIsoTensorUnit (L : X.Modules)
    [isInvertibleObject L] :
    gmTorsorStructureModule L ≅ 𝟙_ (gmTorsor L).Modules where
  hom := gmTorsorStructureModuleToTensorUnit L
  inv := tensorUnitToGmTorsorStructureModule L
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun f ↦ (f.val.app U).hom x)
      (structureModuleIsoTensorUnit (gmTorsor L)).hom_inv_id
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun f ↦ (f.val.app U).hom x)
      (structureModuleIsoTensorUnit (gmTorsor L)).inv_hom_id

/-- The forward map of `gmTorsorStructureModuleIsoTensorUnit` is the
structure-module comparison. -/
theorem gmTorsorStructureModuleIsoTensorUnit_hom (L : X.Modules)
    [isInvertibleObject L] :
    (gmTorsorStructureModuleIsoTensorUnit L).hom =
      gmTorsorStructureModuleToTensorUnit L :=
  rfl

/-- The inverse of `gmTorsorStructureModuleIsoTensorUnit` is the reverse
structure-module comparison. -/
theorem gmTorsorStructureModuleIsoTensorUnit_inv (L : X.Modules)
    [isInvertibleObject L] :
    (gmTorsorStructureModuleIsoTensorUnit L).inv =
      tensorUnitToGmTorsorStructureModule L :=
  rfl

/-- The adjunct of degree-one insertion, as a morphism `q^* L ⟶ 𝒪_T`. -/
noncomputable def gmTorsorTrivHom (L : X.Modules) [isInvertibleObject L] :
    (pullback (gmTorsorπ L)).obj L ⟶ gmTorsorStructureModule L :=
  ((pullbackPushforwardAdjunction (gmTorsorπ L)).homEquiv
      L (gmTorsorStructureModule L)).symm
    (degreeIncludeOne L ≫ gmTorsorπ_laurentToPushforward L)

/-- The adjunct of degree-minus-one insertion, as a morphism
`q^* L^{⊗ -1} ⟶ 𝒪_T`. -/
noncomputable def gmTorsorDegreeNegOneHom (L : X.Modules)
    [isInvertibleObject L] :
    (pullback (gmTorsorπ L)).obj (obj L (-1)) ⟶ gmTorsorStructureModule L :=
  ((pullbackPushforwardAdjunction (gmTorsorπ L)).homEquiv
      (obj L (-1)) (gmTorsorStructureModule L)).symm
    (degreeInclude L (-1) ≫ gmTorsorπ_laurentToPushforward L)

/-- The reverse comparison `𝒪_T ⟶ q^* L` obtained by pulling back the
evaluation coevaluation of `L^{⊗ -1}` and contracting the resulting tensor
factor against `gmTorsorDegreeNegOneHom`. -/
noncomputable def gmTorsorTrivInv (L : X.Modules) [isInvertibleObject L] :
    𝟙_ (gmTorsor L).Modules ⟶ (pullback (gmTorsorπ L)).obj L :=
  (PullbackTensor.unitIso (gmTorsorπ L)).inv ≫
    (pullback (gmTorsorπ L)).map (evaluationIso L).inv ≫
      RelativeProj.pullbackTensorOplax (gmTorsorπ L) L (obj L (-1)) ≫
        ((pullback (gmTorsorπ L)).obj L ◁
          (gmTorsorDegreeNegOneHom L ≫
            (gmTorsorStructureModuleIsoTensorUnit L).hom)) ≫
          (ρ_ ((pullback (gmTorsorπ L)).obj L)).hom

/-- The tautological trivialization `α : q^* L ≅ 𝒪_T`. -/
noncomputable def gmTorsorTriv (L : X.Modules) [isInvertibleObject L] :
    (pullback (gmTorsorπ L)).obj L ≅ 𝟙_ (gmTorsor L).Modules where
  hom := gmTorsorTrivHom L ≫ (gmTorsorStructureModuleIsoTensorUnit L).hom
  inv := gmTorsorTrivInv L
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The forward map of `gmTorsorTriv` is the adjunct of degree-one insertion,
composed with the canonical identification of the commutative structure module
with `𝒪_T`. -/
theorem gmTorsorTriv_hom (L : X.Modules) [isInvertibleObject L] :
    (gmTorsorTriv L).hom =
      gmTorsorTrivHom L ≫ (gmTorsorStructureModuleIsoTensorUnit L).hom :=
  rfl

/-- The structure morphism of the `G_m`-torsor of an invertible module is
surjective. -/
instance instSurjective_gmTorsorπ (L : X.Modules) [isInvertibleObject L] :
    Surjective (gmTorsorπ L) :=
  sorry

/-- The structure morphism of the `G_m`-torsor of an invertible module is
smooth. -/
instance instSmooth_gmTorsorπ (L : X.Modules) [isInvertibleObject L] :
    Smooth (gmTorsorπ L) :=
  sorry

/-- The structure morphism of the `G_m`-torsor of an invertible module is affine. -/
instance instAffine_gmTorsorπ (L : X.Modules) [isInvertibleObject L] :
    Affine (gmTorsorπ L) :=
  instAffine_relativeSpecπ (invertibleLaurentAlgebra L)

/-- The structure morphism of the `G_m`-torsor of an invertible module has
relative dimension `1`. -/
instance instRelativeDimension_gmTorsorπ (L : X.Modules) [isInvertibleObject L] :
    RelativeDimension (gmTorsorπ L) 1 :=
  sorry

/-- The structure morphism of the `G_m`-torsor of an invertible module is flat. -/
instance instFlat_gmTorsorπ (L : X.Modules) [isInvertibleObject L] :
    Flat (gmTorsorπ L) := by
  constructor
  intro U V a b h ha hb w
  letI := Smooth.of_etale (f := gmTorsorπ L) a b h ha hb w
  infer_instance

/-- The structure morphism of the `G_m`-torsor of an invertible module is locally
of finite type. -/
instance instLocallyOfFiniteType_gmTorsorπ (L : X.Modules)
    [isInvertibleObject L] :
    LocallyOfFiniteType (gmTorsorπ L) := by
  constructor
  intro U V a b h ha hb w
  letI := Smooth.of_etale (f := gmTorsorπ L) a b h ha hb w
  infer_instance

/-- The structure morphism of the `G_m`-torsor of an invertible module is
quasi-separated. -/
instance instQuasiSeparated_gmTorsorπ (L : X.Modules) [isInvertibleObject L] :
    QuasiSeparated (gmTorsorπ L) :=
  Affine.quasiSeparated (gmTorsorπ L)

/-- Composition of the `G_m`-torsor projection with a quasi-separated morphism
remains quasi-separated. -/
instance instQuasiSeparated_gmTorsorπ_comp {B : AlgebraicSpace S}
    (f : X ⟶ B) (L : X.Modules) [isInvertibleObject L] [QuasiSeparated f] :
    QuasiSeparated (gmTorsorπ L ≫ f) :=
  quasiSeparated_comp (gmTorsorπ L) f

/-- Composition of the `G_m`-torsor projection with a locally finite type
morphism remains locally of finite type. -/
instance instLocallyOfFiniteType_gmTorsorπ_comp {B : AlgebraicSpace S}
    (f : X ⟶ B) (L : X.Modules) [isInvertibleObject L]
    [LocallyOfFiniteType f] :
    LocallyOfFiniteType (gmTorsorπ L ≫ f) :=
  locallyOfFiniteType_comp (gmTorsorπ L) f

/-- Composition of the `G_m`-torsor projection with a flat morphism remains
flat. -/
instance instFlat_gmTorsorπ_comp {B : AlgebraicSpace S} (f : X ⟶ B)
    (L : X.Modules) [isInvertibleObject L] [Flat f] :
    Flat (gmTorsorπ L ≫ f) :=
  flat_comp (gmTorsorπ L) f

/-- The `G_m`-torsor of an invertible module on a decent algebraic space is
decent. -/
instance instIsDecent_gmTorsor (L : X.Modules) [isInvertibleObject L]
    [IsDecent X] : IsDecent (gmTorsor L) :=
  IsDecent.of_relativelyRepresentable (gmTorsorπ L)
    (relativeSpecπ_relativelyRepresentable (invertibleLaurentAlgebra L))

/-- Inverse image of an integral closed subspace along the `G_m`-torsor remains
integral. -/
theorem isIntegral_inverseImage_gmTorsorπ (L : X.Modules)
    [isInvertibleObject L] (Z : ClosedSubspace X) [IsIntegral Z.X] :
    IsIntegral (Z.inverseImageSubspace (gmTorsorπ L)).X := sorry

/-- An actual Laurent algebra map gives an underlying map into the direct image of the unit module. -/
noncomputable def laurentAlgebraToUnitUnderlying {Y : AlgebraicSpace S}
    (h : Y ⟶ X) (L : X.Modules) [isInvertibleObject L]
    (α : (invertibleLaurentAlgebra L).obj ⟶ Under.mk (commStructureSheafMap h)) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj (invertibleLaurentModule L) ⟶
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj
        ((pushforward h).obj (𝟙_ Y.Modules)) :=
  ConormalAlgebra.restrictionUnitCarrierToForget (invertibleLaurentStructureMap L) ≫
    ((sheafCompose (smallEtaleTopology X) (forget₂ CommRingCat.{u} RingCat.{u})) ⋙
      sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map α.right ≫
    (commRingPushforwardForgetTypeIso h).hom.app (commStructureSheaf Y) ≫
    (typePushforward h).map
      (forgetToStructureUnitCarrier Y ≫
        (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
          (structureModuleIsoTensorUnit Y).hom) ≫
    (ModulePushforward.forgetIso (ringedToposHom h)).inv.app (𝟙_ Y.Modules)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Laurent algebra evaluation, followed by the unit-module comparison, preserves addition. -/
theorem laurentAlgebraToUnitUnderlying_add {Y : AlgebraicSpace S} (h : Y ⟶ X)
    (L : X.Modules) [isInvertibleObject L]
    (α : (invertibleLaurentAlgebra L).obj ⟶ Under.mk (commStructureSheafMap h))
    (U : (smallEtaleSite X)ᵒᵖ) (x y : (invertibleLaurentModule L).val.obj U) :
    Sheaf.InternalModule.underlyingApp (structureSheaf X) (laurentAlgebraToUnitUnderlying h L α) U (x + y) =
    Sheaf.InternalModule.underlyingApp (structureSheaf X) (laurentAlgebraToUnitUnderlying h L α) U x +
    Sheaf.InternalModule.underlyingApp (structureSheaf X) (laurentAlgebraToUnitUnderlying h L α) U y := by
  let g : ofComm ((restrictionAlong (𝟙 (commStructureSheaf Y))).obj
      (unitModule (smallEtaleTopology Y) (commStructureSheaf Y))) ⟶ 𝟙_ Y.Modules :=
    Sheaf.InternalModule.homOfUnderlying (structureSheaf Y)
      (ConormalAlgebra.restrictionUnitCarrierToForget (𝟙 (commStructureSheaf Y)) ≫
        forgetToStructureUnitCarrier Y ≫
        (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
          (structureModuleIsoTensorUnit Y).hom)
      (fun V a b ↦ by
        change ((structureModuleIsoTensorUnit Y).hom.val.app V).hom (a + b) = _
        exact map_add _ a b)
      (fun V r a ↦ by
        change ((structureModuleIsoTensorUnit Y).hom.val.app V).hom (r • a) = _
        exact map_smul _ r a)
  have hc : ConormalAlgebra.restrictionUnitCarrierToForget
      (invertibleLaurentStructureMap L) = 𝟙 _ := by rfl
  unfold Sheaf.InternalModule.underlyingApp laurentAlgebraToUnitUnderlying
  simp only [hc, torsor_modulePushforward_forget_inv, torsor_commRingPushforward_forget_hom]
  change (((pushforward h).map g).val.app U).hom
      (((InducedCategory.Hom.hom α.right).app U).hom (x + y)) =
    (((pushforward h).map g).val.app U).hom
        (((InducedCategory.Hom.hom α.right).app U).hom x) +
      (((pushforward h).map g).val.app U).hom
        (((InducedCategory.Hom.hom α.right).app U).hom y)
  rw [_root_.map_add, _root_.map_add]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Laurent algebra evaluation, followed by the unit-module comparison, preserves scalars. -/
theorem laurentAlgebraToUnitUnderlying_smul {Y : AlgebraicSpace S} (h : Y ⟶ X)
    (L : X.Modules) [isInvertibleObject L]
    (α : (invertibleLaurentAlgebra L).obj ⟶ Under.mk (commStructureSheafMap h))
    (U : (smallEtaleSite X)ᵒᵖ) (r : (structureSheaf X).obj.obj U)
    (x : (invertibleLaurentModule L).val.obj U) :
    Sheaf.InternalModule.underlyingApp (structureSheaf X) (laurentAlgebraToUnitUnderlying h L α) U (r • x) =
    r • Sheaf.InternalModule.underlyingApp (structureSheaf X) (laurentAlgebraToUnitUnderlying h L α) U x := by
  let M : Y.Modules := ofComm ((restrictionAlong (𝟙 (commStructureSheaf Y))).obj
    (unitModule (smallEtaleTopology Y) (commStructureSheaf Y)))
  let g : M ⟶ 𝟙_ Y.Modules :=
    Sheaf.InternalModule.homOfUnderlying (structureSheaf Y)
      (ConormalAlgebra.restrictionUnitCarrierToForget (𝟙 (commStructureSheaf Y)) ≫
        forgetToStructureUnitCarrier Y ≫
        (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
          (structureModuleIsoTensorUnit Y).hom)
      (fun V a b ↦ by
        change ((structureModuleIsoTensorUnit Y).hom.val.app V).hom (a + b) = _
        exact map_add _ a b)
      (fun V r a ↦ by
        change ((structureModuleIsoTensorUnit Y).hom.val.app V).hom (r • a) = _
        exact map_smul _ r a)
  let f : (invertibleLaurentSheaf L).obj.obj U →+*
      ((commRingPushforward h).obj (commStructureSheaf Y)).obj.obj U :=
    ((InducedCategory.Hom.hom α.right).app U).hom
  let a : (invertibleLaurentSheaf L).obj.obj U := x
  let r' : (invertibleLaurentSheaf L).obj.obj U :=
    ((InducedCategory.Hom.hom (invertibleLaurentStructureMap L)).app U).hom r
  let r'' : ((commRingPushforward h).obj (commStructureSheaf Y)).obj.obj U :=
    ((InducedCategory.Hom.hom (commStructureSheafMap h)).app U).hom r
  let b : ((commRingPushforward h).obj (commStructureSheaf Y)).obj.obj U :=
    ((ringedToposHom h).directStructureMap.hom.app U).hom r
  have hw := congrArg (fun k ↦ ((InducedCategory.Hom.hom k).app U).hom r) α.w
  change f r' = r'' at hw
  have he := congrArg (fun k ↦ (k.hom.app U).hom r) (torsor_directStructureMap_eq h)
  change b = r'' at he
  have hz : f (r' * a) =
      @SMul.smul ((structureSheaf X).obj.obj U) (((pushforward h).obj M).val.obj U)
        (((pushforward h).obj M).val.obj U).isModule.toSMul r (f a) := by
    change f (r' * a) = b * f a
    rw [_root_.map_mul, hw, he]
  have hc : ConormalAlgebra.restrictionUnitCarrierToForget
      (invertibleLaurentStructureMap L) = 𝟙 _ := by rfl
  unfold Sheaf.InternalModule.underlyingApp laurentAlgebraToUnitUnderlying
  simp only [hc, torsor_modulePushforward_forget_inv, torsor_commRingPushforward_forget_hom]
  change (((pushforward h).map g).val.app U).hom (f (r' * a)) =
    r • (((pushforward h).map g).val.app U).hom (f a)
  rw [hz]
  exact (((pushforward h).map g).val.app U).hom.map_smul r (f a)

/-- The module map carried by an actual Laurent algebra map. -/
noncomputable def laurentAlgebraToUnitPushforward {Y : AlgebraicSpace S}
    (h : Y ⟶ X) (L : X.Modules) [isInvertibleObject L]
    (α : (invertibleLaurentAlgebra L).obj ⟶ Under.mk (commStructureSheafMap h)) :
    invertibleLaurentModule L ⟶ (pushforward h).obj (𝟙_ Y.Modules) :=
  Sheaf.InternalModule.homOfUnderlying (structureSheaf X)
    (laurentAlgebraToUnitUnderlying h L α) (laurentAlgebraToUnitUnderlying_add h L α)
    (laurentAlgebraToUnitUnderlying_smul h L α)

/-- Adjunction sends degree-one evaluation of an algebra map to its frame homomorphism. -/
noncomputable def laurentAlgebraFrameHom {Y : AlgebraicSpace S}
    (h : Y ⟶ X) (L : X.Modules) [isInvertibleObject L]
    (α : (invertibleLaurentAlgebra L).obj ⟶ Under.mk (commStructureSheafMap h)) :
    (pullback h).obj L ⟶ 𝟙_ Y.Modules :=
  ((pullbackPushforwardAdjunction h).homEquiv L (𝟙_ Y.Modules)).symm
    (degreeIncludeOne L ≫ laurentAlgebraToUnitPushforward h L α)

/-- Section values of actual algebra maps whose degree-one adjunct is the supplied frame. -/
def IsFrameClassifyingSection {Y : AlgebraicSpace S} (h : Y ⟶ X)
    (L : X.Modules) [isInvertibleObject L] (frame : (pullback h).obj L ≅ 𝟙_ Y.Modules)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (invertibleLaurentSheaf L).obj.obj U)
    (s : ((commRingPushforward h).obj (commStructureSheaf Y)).obj.obj U) : Prop :=
  ∃ α : (invertibleLaurentAlgebra L).obj ⟶ Under.mk (commStructureSheafMap h),
    laurentAlgebraFrameHom h L α = frame.hom ∧
      ((InducedCategory.Hom.hom α.right).app U).hom a = s

/-- Evaluate a Laurent section at a representing algebra map when one exists, and return zero otherwise. -/
noncomputable def frameClassifyingSection {Y : AlgebraicSpace S} (h : Y ⟶ X)
    (L : X.Modules) [isInvertibleObject L] (frame : (pullback h).obj L ≅ 𝟙_ Y.Modules)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (invertibleLaurentSheaf L).obj.obj U) :
    ((commRingPushforward h).obj (commStructureSheaf Y)).obj.obj U := by
  classical
  exact if hs : ∃ s, IsFrameClassifyingSection h L frame U a s then Classical.choose hs else 0

/-- Local Laurent evaluation at the actual frame glues uniquely, so its section family is in range. -/
theorem frameClassifyingSection_inRange {Y : AlgebraicSpace S} (h : Y ⟶ X)
    (L : X.Modules) [isInvertibleObject L] (frame : (pullback h).obj L ≅ 𝟙_ Y.Modules)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (invertibleLaurentSheaf L).obj.obj U) :
    ∃ s, IsFrameClassifyingSection h L frame U a s := sorry

/-- The selected value is supplied by an actual algebra map with the specified degree-one frame. -/
theorem frameClassifyingSection_spec {Y : AlgebraicSpace S} (h : Y ⟶ X)
    (L : X.Modules) [isInvertibleObject L] (frame : (pullback h).obj L ≅ 𝟙_ Y.Modules)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (invertibleLaurentSheaf L).obj.obj U) :
    IsFrameClassifyingSection h L frame U a (frameClassifyingSection h L frame U a) := by
  classical
  unfold frameClassifyingSection
  split_ifs with hs
  · exact Classical.choose_spec hs
  · exact False.elim (hs (frameClassifyingSection_inRange h L frame U a))

/-- Two evaluations represented by algebra maps with the same degree-one frame agree. -/
theorem frameClassifyingSection_unique {Y : AlgebraicSpace S} (h : Y ⟶ X)
    (L : X.Modules) [isInvertibleObject L] (frame : (pullback h).obj L ≅ 𝟙_ Y.Modules)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (invertibleLaurentSheaf L).obj.obj U)
    (s t : ((commRingPushforward h).obj (commStructureSheaf Y)).obj.obj U)
    (hs : IsFrameClassifyingSection h L frame U a s)
    (ht : IsFrameClassifyingSection h L frame U a t) : s = t := sorry

/-- Evaluation of the selected section agrees with every algebra map inducing the supplied frame. -/
theorem frameClassifyingSection_of_map {Y : AlgebraicSpace S} (h : Y ⟶ X)
    (L : X.Modules) [isInvertibleObject L] (frame : (pullback h).obj L ≅ 𝟙_ Y.Modules)
    (α : (invertibleLaurentAlgebra L).obj ⟶ Under.mk (commStructureSheafMap h))
    (hα : laurentAlgebraFrameHom h L α = frame.hom)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (invertibleLaurentSheaf L).obj.obj U) :
    frameClassifyingSection h L frame U a =
      ((InducedCategory.Hom.hom α.right).app U).hom a := by
  exact frameClassifyingSection_unique h L frame U a _ _
    (frameClassifyingSection_spec h L frame U a) ⟨α, hα, rfl⟩


/-- The section ring map classified by the supplied frame, evaluating every Laurent degree. -/
noncomputable def frameClassifyingRingHom {Y : AlgebraicSpace S} (h : Y ⟶ X)
    (L : X.Modules) [isInvertibleObject L] (frame : (pullback h).obj L ≅ 𝟙_ Y.Modules)
    (U : (smallEtaleSite X)ᵒᵖ) :
    (invertibleLaurentSheaf L).obj.obj U →+*
      ((commRingPushforward h).obj (commStructureSheaf Y)).obj.obj U where
  toFun := frameClassifyingSection h L frame U
  map_one' := by
    obtain ⟨s, α, hα, hs⟩ := frameClassifyingSection_inRange h L frame U 1
    simp only [frameClassifyingSection_of_map h L frame α hα U]
    exact map_one ((InducedCategory.Hom.hom α.right).app U).hom
  map_mul' := by
    intro x y
    obtain ⟨s, α, hα, hs⟩ := frameClassifyingSection_inRange h L frame U 0
    simp only [frameClassifyingSection_of_map h L frame α hα U]
    exact map_mul ((InducedCategory.Hom.hom α.right).app U).hom x y
  map_zero' := by
    obtain ⟨s, α, hα, hs⟩ := frameClassifyingSection_inRange h L frame U 0
    simp only [frameClassifyingSection_of_map h L frame α hα U]
    exact map_zero ((InducedCategory.Hom.hom α.right).app U).hom
  map_add' := by
    intro x y
    obtain ⟨s, α, hα, hs⟩ := frameClassifyingSection_inRange h L frame U 0
    simp only [frameClassifyingSection_of_map h L frame α hα U]
    exact map_add ((InducedCategory.Hom.hom α.right).app U).hom x y

/-- A frame, rather than a base morphism alone, determines its Laurent algebra homomorphism. -/
noncomputable def invertibleLaurentClassifyingMap {Y : AlgebraicSpace S} (h : Y ⟶ X)
    (L : X.Modules) [isInvertibleObject L] (frame : (pullback h).obj L ≅ 𝟙_ Y.Modules) :
    (invertibleLaurentAlgebra L).obj ⟶ Under.mk (commStructureSheafMap h) :=
  Under.homMk
    ⟨{ app := fun U ↦ @CommRingCat.ofHom ((invertibleLaurentSheaf L).obj.obj U)
         (((commRingPushforward h).obj (commStructureSheaf Y)).obj.obj U)
         (inferInstanceAs (CommRing ((invertibleLaurentSheaf L).obj.obj U)))
         (inferInstanceAs (CommRing (((commRingPushforward h).obj (commStructureSheaf Y)).obj.obj U)))
         (frameClassifyingRingHom h L frame U)
       naturality := by
         intro U V i
         apply CommRingCat.hom_ext
         apply RingHom.ext
         intro a
         obtain ⟨s, α, hα, hs⟩ := frameClassifyingSection_inRange h L frame U 0
         change frameClassifyingSection h L frame V
             (((invertibleLaurentSheaf L).obj.map i).hom a) =
           (((commRingPushforward h).obj (commStructureSheaf Y)).obj.map i).hom
             (frameClassifyingSection h L frame U a)
         rw [frameClassifyingSection_of_map h L frame α hα V,
           frameClassifyingSection_of_map h L frame α hα U]
         exact congrArg (fun f ↦ f.hom a) ((InducedCategory.Hom.hom α.right).naturality i) }⟩ (by
      apply InducedCategory.hom_ext
      apply NatTrans.ext
      funext U
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      obtain ⟨s, α, hα, hs⟩ := frameClassifyingSection_inRange h L frame U 0
      change frameClassifyingSection h L frame U
        (((InducedCategory.Hom.hom (invertibleLaurentStructureMap L)).app U).hom r) = _
      rw [frameClassifyingSection_of_map h L frame α hα U]
      exact congrArg (fun f ↦ ((InducedCategory.Hom.hom f).app U).hom r) α.w)

/-- Pull an actual frame back along a test morphism, retaining the canonical composition and unit comparisons. -/
noncomputable def pullbackFrame {Y Z : AlgebraicSpace S} (h : Y ⟶ X) (t : Z ⟶ Y)
    (L : X.Modules) [isInvertibleObject L] (frame : (pullback h).obj L ≅ 𝟙_ Y.Modules) :
    (pullback (t ≫ h)).obj L ≅ 𝟙_ Z.Modules :=
  (pullbackCompIso t h).symm.app L ≪≫ (pullback t).mapIso frame ≪≫ PullbackTensor.unitIso t

/-- The morphism to the torsor classified by an actual trivialization of the pulled-back line. -/
noncomputable def gmTorsorLift {Y : AlgebraicSpace S} (h : Y ⟶ X)
    (L : X.Modules) [isInvertibleObject L] (frame : (pullback h).obj L ≅ 𝟙_ Y.Modules) :
    Y ⟶ gmTorsor L where
  app T := TypeCat.ofHom fun y ↦
    let t : ofOver T.unop ⟶ Y := yonedaEquiv.symm y
    relativeSpectrumPairMk (t ≫ h)
      (invertibleLaurentClassifyingMap (t ≫ h) L (pullbackFrame h t L frame))
  naturality := sorry

/-- The lift classified by a frame lies over its given base morphism. -/
theorem gmTorsorLift_comp_π {Y : AlgebraicSpace S} (h : Y ⟶ X)
    (L : X.Modules) [isInvertibleObject L] (frame : (pullback h).obj L ≅ 𝟙_ Y.Modules) :
    gmTorsorLift h L frame ≫ gmTorsorπ L = h := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro y
  change yonedaEquiv (yonedaEquiv.symm y ≫ h) = h.app T y
  rw [yonedaEquiv_comp, yonedaEquiv.apply_symm_apply]

/-- Pulling the tautological trivialization back along the classified lift recovers the frame. -/
theorem gmTorsorLift_triv {Y : AlgebraicSpace S} (h : Y ⟶ X)
    (L : X.Modules) [isInvertibleObject L] (frame : (pullback h).obj L ≅ 𝟙_ Y.Modules) :
    frame.hom =
      eqToHom (congrArg (fun f ↦ (pullback f).obj L)
        (gmTorsorLift_comp_π h L frame).symm) ≫
      (pullbackCompIso (gmTorsorLift h L frame) (gmTorsorπ L)).inv.app L ≫
      (pullback (gmTorsorLift h L frame)).map (gmTorsorTriv L).hom ≫
      (PullbackTensor.unitIso (gmTorsorLift h L frame)).hom := sorry

end AlgebraicGeometry.AlgebraicSpace.Modules
