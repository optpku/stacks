module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal

/-! # Adjunction calculations for the restriction/pullback unit square -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open Sheaf.InternalModule

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

variable {S : Scheme.{u}} {T Z : Over S} (t : T ⟶ Z)

/-- The specified coefficient comparison sends the scheme unit section to the
unit section of the actual étale structure module. -/
theorem unitMap_one (U : Over S) (V : U.left.Opens) :
    sectionEquiv U (SheafOfModules.unit (structureSheaf (ofOver U))) V
      ((unitMap U).val.app (Opposite.op V)
        (1 : U.left.ringCatSheaf.obj.obj (Opposite.op V))) =
      (1 : (structureSheaf (ofOver U)).obj.obj (Opposite.op (siteObject U V))) := by
  change (toPresentationStructureMap (ofOver U)).hom.app _
    ((SmallEtale.openChartStructureMap (tautologicalChart U)).hom.app (Opposite.op V)
      (1 : U.left.ringCatSheaf.obj.obj (Opposite.op V))) = 1
  simp only [map_one]

/-- Evaluating the geometric structure map along any small étale chart preserves one. -/
theorem structureUnderlying_evaluation_one {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (b : smallEtaleSite Y) (U : smallEtaleSite X)
    (a : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj b) :
    EtaleTopos.extensionEvaluation X (EtaleRingedTopos.structureTypes X) a
      ((EtaleRingedTopos.structureUnderlying f).hom.app (op b) (1 : (structureSheaf Y).obj.obj (op b))) =
        (1 : (structureSheaf X).obj.obj (op U)) := by
  have h := EtaleRingedTopos.structureMap_map_one f (op b)
  rw [EtaleRingedTopos.forgetIso_eq_refl] at h
  change (EtaleRingedTopos.structureUnderlying f).hom.app (op b) (1 : (structureSheaf Y).obj.obj (op b)) = _ at h
  rw [h]
  let F := (EtaleRingedTopos.topos f).pushforward
  letI := LeftExactAdjunction.pushforwardPreservesFiniteProducts (EtaleRingedTopos.topos f)
  letI := Functor.Monoidal.ofChosenFiniteProducts F
  change EtaleTopos.extensionEvaluation X (EtaleRingedTopos.structureTypes X) a
    ((F.map (Sheaf.InternalRing.one (structureSheaf X))).hom.app (op b)
      ((Functor.LaxMonoidal.ε F).hom.app (op b) PUnit.unit)) = _
  exact ConcreteCategory.congr_hom
    (EtaleTopos.extensionEvaluation_naturality X (Sheaf.InternalRing.one (structureSheaf X)) a)
    ((Functor.LaxMonoidal.ε F).hom.app (op b) PUnit.unit)

/-- The specified comparison transposes to the actual algebraic-space unit,
followed by the represented-scheme direct-image comparison. -/
theorem pullbackComparison_homEquiv (M : (ofOver Z).Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _
      (pullbackComparison t M) =
    (restrictToScheme Z).map ((pullbackPushforwardAdjunction (ofOverMap t)).unit.app M) ≫
      pushforwardComparisonApp t ((pullback (ofOverMap t)).obj M) := by
  exact Equiv.apply_symm_apply _ _

/-- Transposition after a specified map out of the restricted pullback. -/
theorem pullbackComparison_comp_homEquiv (M : (ofOver Z).Modules)
    {N : T.left.Modules}
    (a : (restrictToScheme T).obj ((pullback (ofOverMap t)).obj M) ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _
      (pullbackComparison t M ≫ a) =
    (restrictToScheme Z).map ((pullbackPushforwardAdjunction (ofOverMap t)).unit.app M) ≫
      pushforwardComparisonApp t ((pullback (ofOverMap t)).obj M) ≫
        (Scheme.Modules.pushforward t.left).map a := by
  rw [Adjunction.homEquiv_naturality_right, pullbackComparison_homEquiv]
  simp only [Category.assoc]

/-- Naturality of the comparison defined by the fixed adjunctions. -/
theorem pullbackComparison_naturality {M N : (ofOver Z).Modules} (a : M ⟶ N) :
    (Scheme.Modules.pullback t.left).map ((restrictToScheme Z).map a) ≫
        pullbackComparison t N =
      pullbackComparison t M ≫ (restrictToScheme T).map ((pullback (ofOverMap t)).map a) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, pullbackComparison_homEquiv,
    pullbackComparison_comp_homEquiv]
  have h := (pushforwardComparison t).naturality ((pullback (ofOverMap t)).map a)
  dsimp only [Functor.comp_map, pushforwardComparison] at h
  have hu := (pullbackPushforwardAdjunction (ofOverMap t)).unit.naturality a
  dsimp only [Functor.id_map, Functor.comp_map] at hu
  change (restrictToScheme Z).map a ≫
      ((restrictToScheme Z).map ((pullbackPushforwardAdjunction (ofOverMap t)).unit.app N) ≫
        pushforwardComparisonApp t ((pullback (ofOverMap t)).obj N)) = _
  rw [← Category.assoc, ← (restrictToScheme Z).map_comp,
    hu,
    (restrictToScheme Z).map_comp, Category.assoc, h]

/-- On structure modules the transpose is the specified structure-sheaf
map, followed by the actual direct-image comparison. No inverse comparison is used. -/
theorem pullbackComparison_structure_homEquiv :
    (Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _
      (pullbackComparison t (SheafOfModules.unit (structureSheaf (ofOver Z))) ≫
        (restrictToScheme T).map (IdealSubobject.pullbackUnit (ofOverMap t))) =
    (restrictToScheme Z).map (IdealSubobject.unitToPushforward (ofOverMap t)) ≫
      pushforwardComparisonApp t (SheafOfModules.unit (structureSheaf (ofOver T))) := by
  rw [pullbackComparison_comp_homEquiv]
  have hn := (pushforwardComparison t).naturality
    (IdealSubobject.pullbackUnit (ofOverMap t))
  dsimp only [Functor.comp_map, pushforwardComparison] at hn
  rw [← hn, ← Category.assoc, ← (restrictToScheme Z).map_comp]
  have hu :
      (pullbackPushforwardAdjunction (ofOverMap t)).unit.app
          (SheafOfModules.unit (structureSheaf (ofOver Z))) ≫
        (pushforward (ofOverMap t)).map (IdealSubobject.pullbackUnit (ofOverMap t)) =
      IdealSubobject.unitToPushforward (ofOverMap t) := by
    exact Equiv.apply_symm_apply
      ((pullbackPushforwardAdjunction (ofOverMap t)).homEquiv _ _)
      (IdealSubobject.unitToPushforward (ofOverMap t))
  rw [hu]

/-- The direct-image unit square on structure modules.  Its equality on every
open and every section is the geometric calculation in `BaseChange`. -/
theorem unitMap_pushforwardComparison :
    unitMap Z ≫ (restrictToScheme Z).map
        (IdealSubobject.unitToPushforward (ofOverMap t)) ≫
      pushforwardComparisonApp t (SheafOfModules.unit (structureSheaf (ofOver T))) =
    SheafOfModules.unitToPushforwardObjUnit
        (RingedSpace.Hom.toRingCatSheafHom t.left.toLRSHom.toShHom) ≫
      (Scheme.Modules.pushforward t.left).map (unitMap T) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change pushforwardSection t (SheafOfModules.unit (structureSheaf (ofOver T))) V.unop
      (((restrictToScheme Z).map
        (IdealSubobject.unitToPushforward (ofOverMap t))).val.app V
          ((unitMap Z).val.app V r)) =
    (unitMap T).val.app (op (t.left ⁻¹ᵁ V.unop)) (t.left.app V.unop r)
  exact pushforwardSection_unitToPushforward t V.unop r

/-- The public unit square is equivalent, under the fixed scheme adjunction,
to the actual direct-image square.  The scheme monoidal comparison is normalized
by its specified structure-module identifications. -/
theorem pullbackComparison_map_unit_iff :
    (Scheme.Modules.pullback t.left).map (unitMap Z) ≫
        pullbackComparison t (SheafOfModules.unit (structureSheaf (ofOver Z))) ≫
        (restrictToScheme T).map (IdealSubobject.pullbackUnit (ofOverMap t)) =
      (Scheme.Modules.pullback t.left).map
          (RingedSpace.unitIsoTensorUnit Z.left.toRingedSpace).hom ≫
        (Scheme.Modules.pullbackUnitIso t.left).hom ≫
        (RingedSpace.unitIsoTensorUnit T.left.toRingedSpace).inv ≫ unitMap T ↔
    unitMap Z ≫ (restrictToScheme Z).map
        (IdealSubobject.unitToPushforward (ofOverMap t)) ≫
      pushforwardComparisonApp t (SheafOfModules.unit (structureSheaf (ofOver T))) =
    SheafOfModules.unitToPushforwardObjUnit
        (RingedSpace.Hom.toRingCatSheafHom t.left.toLRSHom.toShHom) ≫
      (Scheme.Modules.pushforward t.left).map (unitMap T) := by
  rw [← Category.assoc _ _ (unitMap T), ← Category.assoc _ _ (unitMap T)]
  rw [Scheme.Modules.pullbackUnitIso_hom_structure]
  rw [← ((Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _).injective.eq_iff]
  rw [Adjunction.homEquiv_naturality_left, pullbackComparison_structure_homEquiv,
    Adjunction.homEquiv_naturality_right,
    Scheme.Modules.pullbackObjUnitToUnit_homEquiv t.left]

/-- Restriction/pullback comparison preserves the specified unit maps for every
scheme morphism.  No flatness or quasi-coherence hypothesis is needed. -/
theorem pullbackComparison_map_structureUnit :
    (Scheme.Modules.pullback t.left).map (unitMap Z) ≫
        pullbackComparison t (SheafOfModules.unit (structureSheaf (ofOver Z))) ≫
        (restrictToScheme T).map (IdealSubobject.pullbackUnit (ofOverMap t)) =
      (Scheme.Modules.pullback t.left).map
          (RingedSpace.unitIsoTensorUnit Z.left.toRingedSpace).hom ≫
        (Scheme.Modules.pullbackUnitIso t.left).hom ≫
        (RingedSpace.unitIsoTensorUnit T.left.toRingedSpace).inv ≫ unitMap T :=
  (pullbackComparison_map_unit_iff t).2 (unitMap_pushforwardComparison t)

set_option maxHeartbeats 800000 in
/-- The pullback comparison preserves the tensor unit.  The left hand path
first uses the scheme pullback unit comparison; the right hand path first uses
`pullbackComparison`, then the algebraic-space pullback unit comparison and
the restriction unit comparison. -/
theorem pullbackComparison_map_unit  :
    (Scheme.Modules.pullbackUnitIso t.left).hom ≫
      (AlgebraicGeometry.AlgebraicSpace.Modules.restrictMonoidalUnitIso T).inv =
    (Scheme.Modules.pullback t.left).map
        (AlgebraicGeometry.AlgebraicSpace.Modules.restrictMonoidalUnitIso Z).inv ≫
      pullbackComparison t (𝟙_ ((ofOver Z).Modules)) ≫
      (AlgebraicGeometry.AlgebraicSpace.Modules.restrictToScheme T).map
        (PullbackTensor.unitIso (ofOverMap t)).hom := by
  have h := congrArg (fun a ↦
    (Scheme.Modules.pullback t.left).map
        (RingedSpace.unitIsoTensorUnit Z.left.toRingedSpace).inv ≫ a ≫
      (restrictToScheme T).map (structureModuleIsoTensorUnit (ofOver T)).hom)
    (pullbackComparison_map_structureUnit t)
  change (Scheme.Modules.pullbackUnitIso t.left).hom ≫
      (RingedSpace.unitIsoTensorUnit T.left.toRingedSpace).inv ≫ unitMap T ≫
        (restrictToScheme T).map (structureModuleIsoTensorUnit (ofOver T)).hom =
    (Scheme.Modules.pullback t.left).map
      ((RingedSpace.unitIsoTensorUnit Z.left.toRingedSpace).inv ≫ unitMap Z ≫
        (restrictToScheme Z).map (structureModuleIsoTensorUnit (ofOver Z)).hom) ≫
      pullbackComparison t (𝟙_ ((ofOver Z).Modules)) ≫
      (restrictToScheme T).map
        ((pullback (ofOverMap t)).map (structureModuleIsoTensorUnit (ofOver Z)).inv ≫
          IdealSubobject.pullbackUnit (ofOverMap t) ≫
            (structureModuleIsoTensorUnit (ofOver T)).hom)
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc _ (pullbackComparison t _) _, pullbackComparison_naturality]
  have hc :
      (restrictToScheme T).map
          ((pullback (ofOverMap t)).map (structureModuleIsoTensorUnit (ofOver Z)).hom) ≫
        (restrictToScheme T).map
          ((pullback (ofOverMap t)).map (structureModuleIsoTensorUnit (ofOver Z)).inv) =
        𝟙 _ := by
    rw [← (restrictToScheme T).map_comp, ← (pullback (ofOverMap t)).map_comp,
      Iso.hom_inv_id]
    rw [(pullback (ofOverMap t)).map_id, (restrictToScheme T).map_id]
  simp only [Category.assoc]
  rw [← Category.assoc _
    ((restrictToScheme T).map ((pullback (ofOverMap t)).map
      (structureModuleIsoTensorUnit (ofOver Z)).inv)) _, hc, Category.id_comp]
  simp only [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id] at h
  rw [(Scheme.Modules.pullback t.left).map_id, Category.id_comp] at h
  rw [(Scheme.Modules.pullback t.left).map_comp
    (RingedSpace.unitIsoTensorUnit Z.left.toRingedSpace).inv (unitMap Z)] at h
  simpa only [Category.assoc] using h.symm

/-- The transpose of the tensor path uses the actual direct-image tensor
comparison. All coefficient and restriction comparisons remain explicit. -/
theorem pullbackComparison_tensor_homEquiv (M N : (ofOver Z).Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _
      ((Scheme.Modules.pullback t.left).map (restrictTensorLax M N) ≫
        pullbackComparison t (M ⊗ N) ≫
        (restrictToScheme T).map (PullbackTensor.tensorIso (ofOverMap t) M N).hom) =
    restrictTensorLax M N ≫
      (restrictToScheme Z).map
        (((pullbackPushforwardAdjunction (ofOverMap t)).unit.app M ⊗ₘ
          (pullbackPushforwardAdjunction (ofOverMap t)).unit.app N) ≫
          DirectTensorComparison.pushforwardTensor (ofOverMap t)
            ((pullback (ofOverMap t)).obj M) ((pullback (ofOverMap t)).obj N)) ≫
      pushforwardComparisonApp t
        (((pullback (ofOverMap t)).obj M) ⊗ ((pullback (ofOverMap t)).obj N)) := by
  rw [Adjunction.homEquiv_naturality_left, pullbackComparison_comp_homEquiv]
  have hn := (pushforwardComparison t).naturality
    (PullbackTensor.tensorIso (ofOverMap t) M N).hom
  dsimp only [Functor.comp_map, pushforwardComparison] at hn
  rw [← hn, ← Category.assoc ((restrictToScheme Z).map _),
    ← (restrictToScheme Z).map_comp]
  have he := DirectTensorComparison.pullbackTensor_homEquiv (ofOverMap t) M N
  change (pullbackPushforwardAdjunction (ofOverMap t)).unit.app (M ⊗ N) ≫
      (pushforward (ofOverMap t)).map
        (PullbackTensor.tensorIso (ofOverMap t) M N).hom = _ at he
  rw [he]

section DirectTensorSquare

set_option maxRecDepth 4000

open SheafOfModules.RingedSite
open TopologicalSpace

set_option maxHeartbeats 1600000 in
/-- On the inverse-image-open graph the actual direct-image tensorator
pairs the two evaluated sections. -/
theorem pushforwardSection_directTensor_tensorSection
    (M N : (ofOver T).Modules) (V : Z.left.Opensᵒᵖ)
    (x : ((Modules.restrictToScheme Z).obj ((Modules.pushforward (ofOverMap t)).obj M)).val.obj V)
    (y : ((Modules.restrictToScheme Z).obj ((Modules.pushforward (ofOverMap t)).obj N)).val.obj V) :
    pushforwardSection t (M ⊗ N) V.unop
      (toRestrictSection _ (((DirectTensorComparison.pushforwardTensor (ofOverMap t) M N).val.app
        (op (siteObject Z V.unop))).hom (RelativeProj.moduleTensorSection _ _
          (ofRestrictSection _ x) (ofRestrictSection _ y)))) =
    toRestrictSection _ (RelativeProj.moduleTensorSection M N
      (ofRestrictSection M (pushforwardSection t M V.unop x))
      (ofRestrictSection N (pushforwardSection t N V.unop y))) := by
  exact AlgebraicGeometry.AlgebraicSpace.Modules.DirectTensorComparison.pushforwardTensor_evaluation
    (ofOverMap t) M N
    (siteObject Z V.unop) (preimageGraphOver t V.unop)
    (ofRestrictSection _ x) (ofRestrictSection _ y)

set_option maxHeartbeats 1600000 in
/-- The scheme direct-image comparison preserves the specified tensor maps. -/
theorem pushforwardComparison_directTensor (t : T ⟶ Z) (M N : (ofOver T).Modules) :
    restrictTensorLax ((Modules.pushforward (ofOverMap t)).obj M)
        ((Modules.pushforward (ofOverMap t)).obj N) ≫
      (Modules.restrictToScheme Z).map (DirectTensorComparison.pushforwardTensor (ofOverMap t) M N) ≫
      pushforwardComparisonApp t (M ⊗ N) =
    (pushforwardComparisonApp t M ⊗ₘ pushforwardComparisonApp t N) ≫
      ModuleSheafification.pushforwardTensorComparison
        (RingedSpace.Hom.toRingCatSheafHom t.left.toLRSHom.toShHom)
        ((Modules.restrictToScheme T).obj M) ((Modules.restrictToScheme T).obj N) ≫
      (Scheme.Modules.pushforward t.left).map (restrictTensorLax M N) := by
  apply tensorSection_hom_ext Z.left.sheaf
  intro V x y
  change ((pushforwardComparisonApp t (M ⊗ N)).val.app V).hom
      ((((Modules.restrictToScheme Z).map
        (DirectTensorComparison.pushforwardTensor (ofOverMap t) M N)).val.app V).hom
        ((restrictTensorLax _ _).val.app V (tensorSection Z.left.sheaf V x y))) = _
  rw [restrictTensorLax_tensorSection]
  change pushforwardSection t (M ⊗ N) V.unop
      (toRestrictSection _ (((DirectTensorComparison.pushforwardTensor (ofOverMap t) M N).val.app
        (op (siteObject Z V.unop))).hom (RelativeProj.moduleTensorSection _ _
          (ofRestrictSection _ x) (ofRestrictSection _ y)))) = _
  rw [pushforwardSection_directTensor_tensorSection]
  have hn := tensorSection_naturality Z.left.sheaf
    (pushforwardComparisonApp t M) (pushforwardComparisonApp t N) V x y
  have hp := ModuleSheafification.pushforwardTensorComparison_tensorSection
    (O := Z.left.sheaf) (O' := T.left.sheaf)
    (RingedSpace.Hom.toRingCatSheafHom t.left.toLRSHom.toShHom)
    ((Modules.restrictToScheme T).obj M) ((Modules.restrictToScheme T).obj N) V
    ((pushforwardComparisonApp t M).val.app V x) ((pushforwardComparisonApp t N).val.app V y)
  change _ = (restrictTensorLax M N).val.app ((Opens.map t.left.toLRSHom.toShHom.hom.base).op.obj V)
    ((ModuleSheafification.pushforwardTensorComparison
        (RingedSpace.Hom.toRingCatSheafHom t.left.toLRSHom.toShHom)
        ((Modules.restrictToScheme T).obj M) ((Modules.restrictToScheme T).obj N)).val.app V
      ((pushforwardComparisonApp t M ⊗ₘ pushforwardComparisonApp t N).val.app V
        (tensorSection Z.left.sheaf V x y)))
  rw [hn, hp, restrictTensorLax_tensorSection]
  rfl

set_option maxHeartbeats 1600000 in
/-- Naturality of the scheme direct-image tensor comparison, checked on
pure local tensors before using the sheaf tensor universal property. -/
theorem schemePushforwardTensor_naturality_for_transpose {X Y : Scheme.{u}} (p : X ⟶ Y)
    {A B C D : X.Modules} (a : A ⟶ B) (b : C ⟶ D) :
    ModuleSheafification.pushforwardTensorComparison
        (RingedSpace.Hom.toRingCatSheafHom p.toLRSHom.toShHom) A C ≫
      (Scheme.Modules.pushforward p).map (a ⊗ₘ b) =
    ((Scheme.Modules.pushforward p).map a ⊗ₘ (Scheme.Modules.pushforward p).map b) ≫
      ModuleSheafification.pushforwardTensorComparison
        (RingedSpace.Hom.toRingCatSheafHom p.toLRSHom.toShHom) B D := by
  apply tensorSection_hom_ext Y.sheaf
  intro V x y
  change (a ⊗ₘ b).val.app ((Opens.map p.toLRSHom.toShHom.hom.base).op.obj V)
      ((ModuleSheafification.pushforwardTensorComparison
        (RingedSpace.Hom.toRingCatSheafHom p.toLRSHom.toShHom) A C).val.app V
          (tensorSection Y.sheaf V x y)) = _
  have h₀ := ModuleSheafification.pushforwardTensorComparison_tensorSection
    (O := Y.sheaf) (O' := X.sheaf)
    (RingedSpace.Hom.toRingCatSheafHom p.toLRSHom.toShHom) A C V x y
  rw [h₀]
  change _ = (ModuleSheafification.pushforwardTensorComparison
      (RingedSpace.Hom.toRingCatSheafHom p.toLRSHom.toShHom) B D).val.app V
    (((Scheme.Modules.pushforward p).map a ⊗ₘ (Scheme.Modules.pushforward p).map b).val.app V
      (tensorSection Y.sheaf V x y))
  rw [tensorSection_naturality Y.sheaf
    ((Scheme.Modules.pushforward p).map a) ((Scheme.Modules.pushforward p).map b) V x y]
  have h₁ := ModuleSheafification.pushforwardTensorComparison_tensorSection
    (O := Y.sheaf) (O' := X.sheaf)
    (RingedSpace.Hom.toRingCatSheafHom p.toLRSHom.toShHom) B D V
    (((Scheme.Modules.pushforward p).map a).val.app V x)
    (((Scheme.Modules.pushforward p).map b).val.app V y)
  rw [h₁]
  exact tensorSection_naturality X.sheaf a b
    ((Opens.map p.toLRSHom.toShHom.hom.base).op.obj V) x y

end DirectTensorSquare

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- The actual direct-image tensor square implies the public pullback square.
The hypothesis records precisely the remaining sectionwise compatibility; it
uses neither the alternative `RelativeProj` tensorator nor inverse cancellation. -/
theorem pullbackComparison_map_tensor_of_pushforward
    (h : ∀ P Q : (ofOver T).Modules,
      restrictTensorLax ((pushforward (ofOverMap t)).obj P)
          ((pushforward (ofOverMap t)).obj Q) ≫
        (restrictToScheme Z).map
          (DirectTensorComparison.pushforwardTensor (ofOverMap t) P Q) ≫
        pushforwardComparisonApp t (P ⊗ Q) =
      (pushforwardComparisonApp t P ⊗ₘ pushforwardComparisonApp t Q) ≫
        SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
          (RingedSpace.Hom.toRingCatSheafHom t.left.toLRSHom.toShHom)
          ((restrictToScheme T).obj P) ((restrictToScheme T).obj Q) ≫
        (Scheme.Modules.pushforward t.left).map (restrictTensorLax P Q))
    (M N : (ofOver Z).Modules) :
    (Scheme.Modules.pullback t.left).map
        (AlgebraicGeometry.AlgebraicSpace.Modules.restrictTensorLax M N) ≫
      pullbackComparison t (M ⊗ N) ≫
      (AlgebraicGeometry.AlgebraicSpace.Modules.restrictToScheme T).map
        (PullbackTensor.tensorIso (ofOverMap t) M N).hom =
    (Scheme.Modules.pullbackTensorIso t.left
        ((AlgebraicGeometry.AlgebraicSpace.Modules.restrictToScheme Z).obj M)
        ((AlgebraicGeometry.AlgebraicSpace.Modules.restrictToScheme Z).obj N)).hom ≫
      (pullbackComparison t M ⊗ₘ pullbackComparison t N) ≫
      AlgebraicGeometry.AlgebraicSpace.Modules.restrictTensorLax
        ((pullback (ofOverMap t)).obj M) ((pullback (ofOverMap t)).obj N) := by
  let L := Scheme.Modules.pullback t.left
  let R := Scheme.Modules.pushforward t.left
  let E := pullback (ofOverMap t)
  let D := restrictToScheme Z
  let adj := Scheme.Modules.pullbackPushforwardAdjunction t.left
  let eadj := pullbackPushforwardAdjunction (ofOverMap t)
  let a : M ⟶ (pushforward (ofOverMap t)).obj (E.obj M) := eadj.unit.app M
  let b : N ⟶ (pushforward (ofOverMap t)).obj (E.obj N) := eadj.unit.app N
  have hs : adj.homEquiv _ _
      (Scheme.Modules.pullbackTensorIso t.left (D.obj M) (D.obj N)).hom =
      (adj.unit.app (D.obj M) ⊗ₘ adj.unit.app (D.obj N)) ≫
        SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
          (RingedSpace.Hom.toRingCatSheafHom t.left.toLRSHom.toShHom)
          (L.obj (D.obj M)) (L.obj (D.obj N)) := by
    rw [show (Scheme.Modules.pullbackTensorIso t.left (D.obj M) (D.obj N)).hom =
      _ from RingedSpace.Hom.pullbackTensorIso_hom_eq_adjunctionTranspose
        t.left.toLRSHom.toShHom (D.obj M) (D.obj N)]
    exact (adj.homEquiv _ _).apply_symm_apply _
  apply (adj.homEquiv _ _).injective
  rw [pullbackComparison_tensor_homEquiv]
  rw [adj.homEquiv_naturality_right, hs]
  simp only [Functor.map_comp]
  simp only [← Category.assoc]
  rw [← restrictTensorLax_naturality a b]
  simp only [Category.assoc]
  rw [h]
  have hn := congrArg (fun k ↦ k ≫ R.map (restrictTensorLax (E.obj M) (E.obj N)))
    (schemePushforwardTensor_naturality_for_transpose t.left
      (pullbackComparison t M) (pullbackComparison t N))
  simp only [Category.assoc] at hn
  rw [hn]
  simp only [← Category.assoc]
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  have hu (K : (ofOver Z).Modules) :
      adj.unit.app (D.obj K) ≫ R.map (pullbackComparison t K) =
        D.map (eadj.unit.app K) ≫ pushforwardComparisonApp t (E.obj K) :=
    pullbackComparison_homEquiv t K
  rw [hu M, hu N]

/-- The pullback comparison preserves tensor products.  The left hand path
first uses restriction's tensor comparison and then the pullback comparison;
the right hand path first uses the scheme pullback tensor comparison, then the
two factor comparisons, and finally restriction's tensor comparison. -/
theorem pullbackComparison_map_tensor 
    (M N : (ofOver Z).Modules) :
    (Scheme.Modules.pullback t.left).map
        (AlgebraicGeometry.AlgebraicSpace.Modules.restrictTensorLax M N) ≫
      pullbackComparison t (M ⊗ N) ≫
      (AlgebraicGeometry.AlgebraicSpace.Modules.restrictToScheme T).map
        (PullbackTensor.tensorIso (ofOverMap t) M N).hom =
    (Scheme.Modules.pullbackTensorIso t.left
        ((AlgebraicGeometry.AlgebraicSpace.Modules.restrictToScheme Z).obj M)
        ((AlgebraicGeometry.AlgebraicSpace.Modules.restrictToScheme Z).obj N)).hom ≫
      (pullbackComparison t M ⊗ₘ pullbackComparison t N) ≫
      AlgebraicGeometry.AlgebraicSpace.Modules.restrictTensorLax
        ((pullback (ofOverMap t)).obj M) ((pullback (ofOverMap t)).obj N) := by
  exact pullbackComparison_map_tensor_of_pushforward t
    (fun P Q ↦ pushforwardComparison_directTensor t P Q) M N

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
