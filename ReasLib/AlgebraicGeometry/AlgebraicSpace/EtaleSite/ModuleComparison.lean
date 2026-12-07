module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.BigRelocalization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Relocalization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.InverseImage.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Module comparisons between big and small étale sites

Canonical coefficient restriction identifies the big étale structure sheaf on small charts.
Module pullback on the small site is constructed from geometric direct image and compared
with big-site pullback followed by relocalization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open RingedSite.Hom RingedSite.Cocontinuous

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale

variable {S : Scheme.{u}}

/-- The coefficient map for the dense inclusion of small étale charts. -/
def smallChartStructureMap (X : AlgebraicSpace S) :
    structureSheaf X ⟶
      ((smallEtaleToSpaces X).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleTopology X) (spacesEtaleTopology X)).obj (spacesStructureSheaf X) :=
  (EtaleRingedTopos.ringExtensionRestrictionIso X).inv.app (structureSheaf X)

section SmallChartModules

set_option backward.isDefEq.respectTransparency false

/-- Restriction of modules to the dense scheme charts, with the canonical coefficient map. -/
abbrev smallChartModuleRestriction (X : AlgebraicSpace S) :=
  SheafOfModules.pushforward.{u + 1} (smallChartStructureMap X)

/-- Glue the underlying additive morphism from its values on the dense scheme charts. -/
def smallChartModuleLiftUnderlying (X : AlgebraicSpace S)
    {M N : SheafOfModules.{u + 1} (spacesStructureSheaf X)}
    (h : (smallChartModuleRestriction X).obj M ⟶
      (smallChartModuleRestriction X).obj N) : M.val.presheaf ⟶ N.val.presheaf :=
  Functor.IsCoverDense.sheafHom
    (G := smallEtaleToSpaces X) (ℱ := M.val.presheaf)
    (ℱ' := (SheafOfModules.toSheaf _).obj N)
    ((SheafOfModules.toSheaf _).map h).hom

/-- The glued additive morphism is linear: this can be tested on the dense charts,
where the coefficient map is the explicit inverse of `ringExtensionRestrictionIso`. -/
theorem smallChartModuleLiftUnderlying_smul (X : AlgebraicSpace S)
    {M N : SheafOfModules.{u + 1} (spacesStructureSheaf X)}
    (h : (smallChartModuleRestriction X).obj M ⟶
      (smallChartModuleRestriction X).obj N)
    (U : (spacesEtaleSite X)ᵒᵖ) (r : (spacesStructureSheaf X).obj.obj U)
    (m : M.val.obj U) :
    (smallChartModuleLiftUnderlying X h).app U (r • m) =
      r • (smallChartModuleLiftUnderlying X h).app U m := by
  let φ := smallChartModuleLiftUnderlying X h
  have restrict (V : smallEtaleSite X)
      (z : M.val.obj (op ((smallEtaleToSpaces X).obj V))) :
      φ.app (op ((smallEtaleToSpaces X).obj V)) z = h.val.app (op V) z :=
    congrArg (fun k => k.app (op V) z)
      (Functor.IsCoverDense.sheafHom_restrict_eq
        (G := smallEtaleToSpaces X) (ℱ := M.val.presheaf)
        (ℱ' := (SheafOfModules.toSheaf _).obj N)
        ((SheafOfModules.toSheaf _).map h).hom)
  let Ntypes := (sheafCompose (spacesEtaleTopology X)
    (forget AddCommGrpCat.{u + 1})).obj ((SheafOfModules.toSheaf _).obj N)
  apply Functor.IsCoverDense.ext (smallEtaleToSpaces X) Ntypes U.unop
  intro V a
  have natural (z : M.val.obj U) :
      N.val.map a.op (φ.app U z) =
        φ.app (op ((smallEtaleToSpaces X).obj V)) (M.val.map a.op z) :=
    (CategoryTheory.congr_fun (φ.naturality a.op) z).symm
  change N.val.map a.op (φ.app U (r • m)) = N.val.map a.op (r • φ.app U m)
  rw [natural, N.val.map_smul, natural, M.val.map_smul, restrict, restrict]
  let s := (spacesStructureSheaf X).obj.map a.op r
  let r₀ := ((EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app
    (structureSheaf X)).hom.app (op V) s
  have hr : (smallChartStructureMap X).hom.app (op V) r₀ = s := by
    exact CategoryTheory.congr_fun
      (NatTrans.congr_app (congrArg (fun h => h.hom)
        (((EtaleRingedTopos.ringExtensionRestrictionIso X).app
          (structureSheaf X)).hom_inv_id)) (op V)) s
  have hs := (h.val.app (op V)).hom.map_smul r₀ (M.val.map a.op m)
  change h.val.app (op V) ((smallChartStructureMap X).hom.app (op V) r₀ •
      M.val.map a.op m) =
    (smallChartStructureMap X).hom.app (op V) r₀ •
      (show N.val.obj (op ((smallEtaleToSpaces X).obj V)) from
        h.val.app (op V) (M.val.map a.op m)) at hs
  simpa only [hr] using hs

/-- The canonical extension of a module morphism is additive sheaf gluing, with its
linearity checked separately. No morphism is selected from a fullness assertion. -/
def smallChartModuleLift (X : AlgebraicSpace S)
    {M N : SheafOfModules.{u + 1} (spacesStructureSheaf X)}
    (h : (smallChartModuleRestriction X).obj M ⟶
      (smallChartModuleRestriction X).obj N) : M ⟶ N :=
  ⟨PresheafOfModules.homMk (smallChartModuleLiftUnderlying X h)
    (smallChartModuleLiftUnderlying_smul X h)⟩

/-- Restricting the glued module morphism recovers the chartwise morphism. -/
@[simp]
theorem smallChartModuleRestriction_map_lift (X : AlgebraicSpace S)
    {M N : SheafOfModules.{u + 1} (spacesStructureSheaf X)}
    (h : (smallChartModuleRestriction X).obj M ⟶
      (smallChartModuleRestriction X).obj N) :
    (smallChartModuleRestriction X).map (smallChartModuleLift X h) = h := by
  ext U m
  exact congrArg (fun k => k.app U m)
    (Functor.IsCoverDense.sheafHom_restrict_eq
      (G := smallEtaleToSpaces X) (ℱ := M.val.presheaf)
      (ℱ' := (SheafOfModules.toSheaf _).obj N)
      ((SheafOfModules.toSheaf _).map h).hom)

/-- Gluing the restriction of a module morphism recovers that morphism. -/
@[simp]
theorem smallChartModuleLift_map (X : AlgebraicSpace S)
    {M N : SheafOfModules.{u + 1} (spacesStructureSheaf X)} (h : M ⟶ N) :
    smallChartModuleLift X ((smallChartModuleRestriction X).map h) = h := by
  ext U m
  exact congrArg (fun k => k.app U m)
    (Functor.IsCoverDense.sheafHom_eq (smallEtaleToSpaces X)
      (ℱ' := (SheafOfModules.toSheaf _).obj N)
      ((SheafOfModules.toSheaf _).map h).hom)

/-- Fully faithful module restriction, with the explicit chart-gluing preimage. -/
def smallChartModuleRestrictionFullyFaithful (X : AlgebraicSpace S) :
    (smallChartModuleRestriction X).FullyFaithful where
  preimage := smallChartModuleLift X
  map_preimage := smallChartModuleRestriction_map_lift X
  preimage_map := smallChartModuleLift_map X

/-- The inverse of the module presentation counit is the glued adjunction unit.
In particular it does not use `inv`, `asIso`, or a chosen equivalence. -/
def smallChartModuleCounitInv (X : AlgebraicSpace S)
    [(smallChartModuleRestriction X).IsRightAdjoint]
    (M : SheafOfModules.{u + 1} (spacesStructureSheaf X)) :
    M ⟶ (SheafOfModules.pullback.{u + 1} (smallChartStructureMap X)).obj
      ((smallChartModuleRestriction X).obj M) :=
  smallChartModuleLift X
    ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1}
      (smallChartStructureMap X)).unit.app ((smallChartModuleRestriction X).obj M))

/-- The presentation counit followed by its explicit inverse is the identity. -/
theorem smallChartModuleCounit_hom_inv_id (X : AlgebraicSpace S)
    [(smallChartModuleRestriction X).IsRightAdjoint]
    (M : SheafOfModules.{u + 1} (spacesStructureSheaf X)) :
    (SheafOfModules.pullbackPushforwardAdjunction.{u + 1}
        (smallChartStructureMap X)).counit.app M ≫
      smallChartModuleCounitInv X M = 𝟙 _ := by
  let R := smallChartModuleRestriction X
  let a := SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (smallChartStructureMap X)
  letI := (smallChartModuleRestrictionFullyFaithful X).full
  letI := (smallChartModuleRestrictionFullyFaithful X).faithful
  change a.counit.app M ≫ smallChartModuleLift X (a.unit.app (R.obj M)) = _
  rw [← a.counit_naturality (smallChartModuleLift X (a.unit.app (R.obj M)))]
  simp only [smallChartModuleRestriction_map_lift]
  exact a.left_triangle_components (R.obj M)

/-- The explicit inverse followed by the presentation counit is the identity. -/
theorem smallChartModuleCounit_inv_hom_id (X : AlgebraicSpace S)
    [(smallChartModuleRestriction X).IsRightAdjoint]
    (M : SheafOfModules.{u + 1} (spacesStructureSheaf X)) :
    smallChartModuleCounitInv X M ≫
      (SheafOfModules.pullbackPushforwardAdjunction.{u + 1}
        (smallChartStructureMap X)).counit.app M = 𝟙 M := by
  apply (smallChartModuleRestrictionFullyFaithful X).map_injective
  simp only [Functor.map_comp, smallChartModuleCounitInv,
    smallChartModuleRestriction_map_lift]
  exact (SheafOfModules.pullbackPushforwardAdjunction.{u + 1}
    (smallChartStructureMap X)).right_triangle_components M

/-- The module presentation counit, bundled with its constructed inverse. -/
def smallChartModuleCounitIso (X : AlgebraicSpace S)
    [(smallChartModuleRestriction X).IsRightAdjoint] :
    smallChartModuleRestriction X ⋙
      SheafOfModules.pullback.{u + 1} (smallChartStructureMap X) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M =>
      { hom := (SheafOfModules.pullbackPushforwardAdjunction.{u + 1}
          (smallChartStructureMap X)).counit.app M
        inv := smallChartModuleCounitInv X M
        hom_inv_id := smallChartModuleCounit_hom_inv_id X M
        inv_hom_id := smallChartModuleCounit_inv_hom_id X M })
    (fun h => (SheafOfModules.pullbackPushforwardAdjunction.{u + 1}
      (smallChartStructureMap X)).counit.naturality h)

end SmallChartModules

/-- The small-chart coefficient map to the restriction of the big étale structure sheaf,
obtained by restricting the spaces-étale coefficient comparison. -/
def smallToBigStructureSheafMap {X Y : AlgebraicSpace S} (f : Y ⟶ X) :
    structureSheaf Y ⟶
      ((relocalizationFunctor f).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleTopology Y) (overEtaleTopology X)).obj (Big.structureSheaf X) :=
  smallChartStructureMap Y ≫
    ((smallEtaleToSpaces Y).sheafPushforwardContinuous RingCat.{u}
      (smallEtaleTopology Y) (spacesEtaleTopology Y)).map
        (SpacesToBig.relocalizationStructureSheafMap f) ≫
    (Functor.sheafPushforwardContinuousComp (smallEtaleToSpaces Y)
      (SpacesToBig.relocalizationFunctor f) RingCat.{u}
      (smallEtaleTopology Y) (spacesEtaleTopology Y) (overEtaleTopology X)).hom.app
        (Big.structureSheaf X)

/-- On a small chart, the coefficient map first extends sections to the spaces-étale
structure sheaf and then applies its canonical comparison with global sections. -/
theorem smallToBigStructureSheafMap_app {X Y : AlgebraicSpace S} (f : Y ⟶ X)
    (U : (smallEtaleSite Y)ᵒᵖ) :
    (smallToBigStructureSheafMap f).hom.app U =
      (smallChartStructureMap Y).hom.app U ≫
        (SpacesToBig.relocalizationStructureSheafMap f).hom.app
          ((smallEtaleToSpaces Y).op.obj U) := rfl

/-- The canonical coefficient comparison on small charts is invertible. -/
instance smallToBigStructureSheafMap_isIso {X Y : AlgebraicSpace S} (f : Y ⟶ X) :
    IsIso (smallToBigStructureSheafMap f) := by
  exact Iso.isIso_hom
    (((EtaleRingedTopos.ringExtensionRestrictionIso Y).app (structureSheaf Y)).symm ≪≫
      ((smallEtaleToSpaces Y).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleTopology Y) (spacesEtaleTopology Y)).mapIso
          (@asIso _ _ _ _ (SpacesToBig.relocalizationStructureSheafMap f)
            (SpacesToBig.relocalizationStructureSheafMap_isIso f)) ≪≫
      (Functor.sheafPushforwardContinuousComp (smallEtaleToSpaces Y)
        (SpacesToBig.relocalizationFunctor f) RingCat.{u}
        (smallEtaleTopology Y) (spacesEtaleTopology Y) (overEtaleTopology X)).app
          (Big.structureSheaf X))

/-- Underlying module inverse image `i_f^*` with coefficients `𝒪_Y`, via `i_f^♯`. -/
noncomputable def relocalizationModuleFunctor {X Y : AlgebraicSpace S} (f : Y ⟶ X) :
    RingedSite.ModuleCat.{u + 1} (Big.ringedSite X) ⥤
      RingedSite.ModuleCat.{u + 1} (ringedSite Y) :=
  moduleInverseImage (relocalizationFunctor f) (Big.structureSheaf X) ⋙
    SheafOfModules.restrictScalars.{u + 1} (smallToBigStructureSheafMap f)

/-- Restriction of modules from the big spaces étale site need not preserve injectives.
Here `X` is `Spec ℤ`, viewed as an algebraic space over itself. This is the
spaces-site version of the counterexample in Stacks 0DG8: multiplication by two
is monic on the small-site structure sheaf, whereas its pullback to the big site
is not monic, as detected on `Spec 𝔽₂`. Embedding the big structure sheaf in an
injective module then gives an injective whose restriction is not injective.

This statement concerns the actual coefficient restriction functor, rather than
an independently chosen scheme-site model of restriction. -/
theorem specInteger_relocalizationModuleFunctor_not_preservesInjective :
    ¬ (relocalizationModuleFunctor
      (𝟙 (ofOver (Over.mk (𝟙 (Spec (CommRingCat.of ℤ))))))).PreservesInjectiveObjects := by
  sorry

/-- Restriction of module morphisms is additive on every chart. -/
instance relocalizationModuleFunctor_additive {X Y : AlgebraicSpace S} (f : Y ⟶ X) :
    (relocalizationModuleFunctor f).Additive where
  map_add := by
    intros
    ext U m
    rfl

/-- `relocalizationModuleFunctor f` preserves finite limits. -/
instance relocalizationModuleFunctor_preservesFiniteLimits {X Y : AlgebraicSpace S}
    (f : Y ⟶ X) :
    PreservesFiniteLimits (relocalizationModuleFunctor f) :=
  sorry

/-- `relocalizationModuleFunctor f` preserves finite colimits. -/
instance relocalizationModuleFunctor_preservesFiniteColimits {X Y : AlgebraicSpace S}
    (f : Y ⟶ X) :
    PreservesFiniteColimits (relocalizationModuleFunctor f) :=
  sorry

/-- Derived inverse image `i_f^* : D((Spaces/X)_étale, 𝒪) ⥤ D(Y_étale, 𝒪_Y)`. -/
noncomputable def relocalizationModuleDerived {X Y : AlgebraicSpace S} (f : Y ⟶ X)
    [UnivLE.{u + 1, u + 1}] :
    ModuleDerived.{u + 1} (Big.ringedSite X) ⥤
      ModuleDerived.{u + 1} (ringedSite Y) :=
  @ExactFunctor.mapDerivedCategory
    (RingedSite.ModuleCat.{u + 1} (Big.ringedSite X)) _ _
    (moduleCat_hasDerivedCategory (Big.ringedSite X))
    (RingedSite.ModuleCat.{u + 1} (ringedSite Y)) _ _
    (moduleCat_hasDerivedCategory (ringedSite Y))
    (ExactFunctor.of (relocalizationModuleFunctor f))

/-- Module direct image of π_X is restriction to the small étale charts. -/
abbrev etalePiModulePushforward (X : AlgebraicSpace S) :=
  SheafOfModules.pushforward.{u + 1} (smallToBigStructureSheafMap (𝟙 X))

/-- Module pullback of π_X, as the left adjoint to its actual restriction functor. -/
abbrev etalePiModulePullback (X : AlgebraicSpace S)
    [(etalePiModulePushforward X).IsRightAdjoint] :=
  SheafOfModules.pullback.{u + 1} (smallToBigStructureSheafMap (𝟙 X))

/-- Independently defined small-site module direct image: extend to spaces-étale charts,
then evaluate on the geometric base change of each target chart. -/
def etaleSmallModulePushforward {X Y : AlgebraicSpace S} (f : Y ⟶ X)
    [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y)).IsRightAdjoint] :
    RingedSite.ModuleCat.{u + 1} (ringedSite Y) ⥤
      RingedSite.ModuleCat.{u + 1} (ringedSite X) :=
  SheafOfModules.pullback.{u + 1} (smallChartStructureMap Y) ⋙
    (spacesRingedHom f).modulePushforward.{u + 1} ⋙
      SheafOfModules.pushforward.{u + 1} (smallChartStructureMap X)

/-- The small-site module pullback is the left adjoint to the independent small direct image. -/
abbrev etaleSmallModulePullback {X Y : AlgebraicSpace S} (f : Y ⟶ X)
    [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y)).IsRightAdjoint]
    [(etaleSmallModulePushforward f).IsRightAdjoint] :=
  (etaleSmallModulePushforward f).leftAdjoint

/-- Module pullback is additive. -/
instance etalePiModulePullback_additive (X : AlgebraicSpace S)
    [(etalePiModulePushforward X).IsRightAdjoint] :
    (etalePiModulePullback X).Additive := sorry

/-- Small-site module pullback is additive. -/
instance etaleSmallModulePullback_additive {X Y : AlgebraicSpace S} (f : Y ⟶ X)
    [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y)).IsRightAdjoint]
    [(etaleSmallModulePushforward f).IsRightAdjoint] :
    (etaleSmallModulePullback f).Additive := sorry

/-- The homotopy model for π_X module pullback, in coefficient universe u + 1. -/
abbrev etalePiModuleToDerived (X : AlgebraicSpace S)
    [UnivLE.{u + 1, u + 1}] [(etalePiModulePushforward X).IsRightAdjoint] :=
  (etalePiModulePullback X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    moduleLocalization.{u + 1} (Big.ringedSite X)

/-- The unbounded total left derived module pullback of π_X. -/
abbrev etalePiModulePullbackDerived (X : AlgebraicSpace S)
    [UnivLE.{u + 1, u + 1}] [(etalePiModulePushforward X).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor (etalePiModuleToDerived X)
      (ModuleQis.{u + 1} (ringedSite X))] :
    ModuleDerived.{u + 1} (ringedSite X) ⥤
      ModuleDerived.{u + 1} (Big.ringedSite X) :=
  Functor.totalLeftDerived (etalePiModuleToDerived X)
    (moduleLocalization.{u + 1} (ringedSite X)) (ModuleQis.{u + 1} (ringedSite X))

/-- The independent small-site pullback homotopy model, in coefficient universe u + 1. -/
abbrev etaleSmallModuleToDerived {X Y : AlgebraicSpace S} (f : Y ⟶ X)
    [UnivLE.{u + 1, u + 1}]
    [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y)).IsRightAdjoint]
    [(etaleSmallModulePushforward f).IsRightAdjoint] :=
  (etaleSmallModulePullback f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    moduleLocalization.{u + 1} (ringedSite Y)

/-- The total left derived module pullback on the small étale site. -/
abbrev etaleSmallModulePullbackDerived {X Y : AlgebraicSpace S} (f : Y ⟶ X)
    [UnivLE.{u + 1, u + 1}]
    [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y)).IsRightAdjoint]
    [(etaleSmallModulePushforward f).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor (etaleSmallModuleToDerived f)
      (ModuleQis.{u + 1} (ringedSite X))] :
    ModuleDerived.{u + 1} (ringedSite X) ⥤ ModuleDerived.{u + 1} (ringedSite Y) :=
  Functor.totalLeftDerived (etaleSmallModuleToDerived f)
    (moduleLocalization.{u + 1} (ringedSite X)) (ModuleQis.{u + 1} (ringedSite X))

/-- Derived small-site module pullback agrees with big-site pullback followed by relocalization. -/
theorem etaleSmallModulePullbackDerived_comp {X Y : AlgebraicSpace S} (f : Y ⟶ X)
    [UnivLE.{u + 1, u + 1}] [(etalePiModulePushforward X).IsRightAdjoint]
    [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y)).IsRightAdjoint]
    [(etaleSmallModulePushforward f).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor (etalePiModuleToDerived X)
      (ModuleQis.{u + 1} (ringedSite X))]
    [Functor.HasLeftDerivedFunctor (etaleSmallModuleToDerived f)
      (ModuleQis.{u + 1} (ringedSite X))] :
    IsIsomorphic (etaleSmallModulePullbackDerived f)
      (etalePiModulePullbackDerived X ⋙ relocalizationModuleDerived f) := sorry

end AlgebraicGeometry.AlgebraicSpace.Etale
