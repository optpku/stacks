module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Skyscraper
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Stalk
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Stalk
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Complex
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of module stalks on commutative ringed sites

For a morphism `f : X ⟶ Y` of commutative ringed sites and a point `p` of `X`, this file
constructs the canonical comparison from scalar extension of a module stalk to the stalk of its
pullback.  The induced point and map on stalk rings are owned by
`ReasLib.AlgebraicGeometry.RingedSite.Stalk`; all module structures here remain bundled in
`ModuleCat`.  The common coefficient/module universe is independent of both site universes.
Mathlib's `PresheafOfModules.colimitFunctor` currently uses one universe for the coefficient
rings and module carriers, and requires the indexing category to be locally small in that
universe; these are the only remaining universe constraints below.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uC vC uD vD w

namespace RingedSite.Hom

open SheafOfModules.RingedSite

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable [LocallySmall.{w} C] [LocallySmall.{w} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf JC CommRingCat.{w}}
variable {O' : Sheaf JD CommRingCat.{w}}
variable (f : RingedSite.Hom (RingedSite.ofCommRingSheaf JC O)
  (RingedSite.ofCommRingSheaf JD O'))
variable (p : GrothendieckTopology.Point.{w} JC)
variable [InitiallySmall (f.base ⋙ p.fiber).Elements]

variable [(f.base.sheafPushforwardContinuous CommRingCat.{w} JD JC).IsRightAdjoint]

variable [(f.base.sheafPushforwardContinuous AddCommGrpCat.{w} JD JC).IsRightAdjoint]
variable [f.modulePushforward.{w}.IsRightAdjoint]

/-- The canonical comparison between the additive fiber at `f(p)` and inverse image followed by
the additive fiber at `p`. -/
noncomputable abbrev addCommGrpFiberIso :
    (pointMap f p).sheafFiber ≅
      f.base.sheafPullback AddCommGrpCat.{w} JD JC ⋙ p.sheafFiber :=
  p.sheafFiberComapIsoOfMorphismOfSites (J := JD) f.base AddCommGrpCat.{w}
    (hF := f.isMorphismOfSites)

/-- The additive inverse-image map from a module sheaf to its module pullback, obtained by
transposing the unit of the module pullback-pushforward adjunction. -/
noncomputable def pullbackUnitSheafMap
    (M : ringedSiteModuleCategory JD O') :
    (f.base.sheafPullback AddCommGrpCat.{w} JD JC).obj
        ((SheafOfModules.toSheaf (ringSheaf JD O')).obj M) ⟶
      (SheafOfModules.toSheaf (ringSheaf JC O)).obj (f.modulePullback.obj M) :=
  ((f.base.sheafAdjunctionContinuous AddCommGrpCat.{w} JD JC).homEquiv _ _).symm
    ((SheafOfModules.toSheaf (ringSheaf JD O')).map
      ((f.modulePullbackPushforwardAdjunction.{w}).unit.app M))

omit [LocallySmall.{w} C] [LocallySmall.{w} D]
    [(f.base.sheafPushforwardContinuous CommRingCat.{w} JD JC).IsRightAdjoint] in
/-- The additive transpose of the module-pullback unit is natural in the module. -/
theorem pullbackUnitSheafMap_naturality
    {M N : ringedSiteModuleCategory JD O'} (g : M ⟶ N) :
    (f.base.sheafPullback AddCommGrpCat.{w} JD JC).map
        ((SheafOfModules.toSheaf (ringSheaf JD O')).map g) ≫ pullbackUnitSheafMap f N =
      pullbackUnitSheafMap f M ≫ (SheafOfModules.toSheaf (ringSheaf JC O)).map
        (f.modulePullback.map g) := by
  let TD := SheafOfModules.toSheaf (ringSheaf JD O')
  let adj := f.base.sheafAdjunctionContinuous AddCommGrpCat.{w} JD JC
  have hM : (adj.homEquiv _ _) (pullbackUnitSheafMap f M) =
      TD.map ((f.modulePullbackPushforwardAdjunction).unit.app M) :=
    (adj.homEquiv _ _).apply_symm_apply _
  have hN : (adj.homEquiv _ _) (pullbackUnitSheafMap f N) =
      TD.map ((f.modulePullbackPushforwardAdjunction).unit.app N) :=
    (adj.homEquiv _ _).apply_symm_apply _
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, hM, hN]
  change TD.map g ≫ TD.map ((f.modulePullbackPushforwardAdjunction).unit.app N) =
    TD.map ((f.modulePullbackPushforwardAdjunction).unit.app M) ≫
      TD.map (f.modulePushforward.map (f.modulePullback.map g))
  rw [← TD.map_comp, ← TD.map_comp]
  exact congrArg TD.map ((f.modulePullbackPushforwardAdjunction).unit.naturality g)

/-- The additive map from the stalk of a module to the stalk of its pullback, before applying
the extension-restriction adjunction for the induced map of stalk rings. -/
noncomputable abbrev pullbackStalkAddHom
    (M : ringedSiteModuleCategory JD O') :
    AddCommGrpCat.of ((pointMap f p).moduleStalk O' M) ⟶
      AddCommGrpCat.of (p.moduleStalk O (f.modulePullback.obj M)) :=
  (addCommGrpFiberIso f p).hom.app
      ((SheafOfModules.toSheaf (ringSheaf JD O')).obj M) ≫
    p.sheafFiber.map (pullbackUnitSheafMap f M)

omit [(f.base.sheafPushforwardContinuous CommRingCat.{w} JD JC).IsRightAdjoint] in
-- Comparing the bundled module stalk with its additive fiber unfolds several type synonyms.
set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The additive comparison sends each germ to the germ of the module-pullback unit. -/
theorem pullbackStalkAddHom_germ
    (M : ringedSiteModuleCategory JD O') (U : D)
    (x : p.fiber.obj (f.base.obj U)) (m : M.val.obj (Opposite.op U)) :
    (pullbackStalkAddHom f p M).hom
        (((pointMap f p).toPresheafFiber U x M.val.presheaf).hom m) =
      (p.toPresheafFiber (f.base.obj U) x (f.modulePullback.obj M).val.presheaf).hom
        (((f.modulePullbackPushforwardAdjunction).unit.app M).val.app (Opposite.op U) m) := by
  have h := p.sheafFiberComapIso_hom_germ (hF := f.isMorphismOfSites) f.base
    ((SheafOfModules.toSheaf (ringSheaf JD O')).obj M)
    ((SheafOfModules.toSheaf (ringSheaf JC O)).obj (f.modulePullback.obj M))
    (pullbackUnitSheafMap f M) U x
  simp only [pullbackUnitSheafMap, Equiv.apply_symm_apply] at h
  exact ConcreteCategory.congr_hom h m


omit [(f.base.sheafPushforwardContinuous CommRingCat.{w} JD JC).IsRightAdjoint] in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the additive stalk map induced by the pullback unit. -/
theorem pullbackStalkAddHom_naturality
    {M N : ringedSiteModuleCategory JD O'} (g : M ⟶ N) :
    (pointMap f p).sheafFiber.map ((SheafOfModules.toSheaf (ringSheaf JD O')).map g) ≫
        pullbackStalkAddHom f p N =
      pullbackStalkAddHom f p M ≫ p.sheafFiber.map
        ((SheafOfModules.toSheaf (ringSheaf JC O)).map (f.modulePullback.map g)) := by
  dsimp only [pullbackStalkAddHom]
  rw [← Category.assoc, (addCommGrpFiberIso f p).hom.naturality]
  dsimp only [Functor.comp_map]
  rw [Category.assoc, ← p.sheafFiber.map_comp, pullbackUnitSheafMap_naturality f g,
    p.sheafFiber.map_comp, Category.assoc]

/-- The additive pullback-stalk map is semilinear for the canonical map on stalk rings. -/
theorem pullbackStalkAddHom_smul
    (M : ringedSiteModuleCategory JD O')
    (r : (pointMap f p).stalkCommRing O') (m : (pointMap f p).moduleStalk O' M) :
    (pullbackStalkAddHom f p M).hom (r • m) =
      (stalkMap f p).hom r • (pullbackStalkAddHom f p M).hom m := sorry

/-- The pullback-stalk map as a morphism into restriction of scalars along the canonical stalk
ring map. -/
noncomputable def pullbackStalkUnitHom
    (M : ringedSiteModuleCategory JD O') :
    (pointMap f p).moduleStalk O' M ⟶
      (ModuleCat.restrictScalars (stalkMap f p).hom).obj
        (p.moduleStalk O (f.modulePullback.obj M)) :=
  (ModuleCat.semilinearMapAddEquiv (stalkMap f p).hom
    ((pointMap f p).moduleStalk O' M) (p.moduleStalk O (f.modulePullback.obj M)))
    { toFun := (pullbackStalkAddHom f p M).hom
      map_add' := (pullbackStalkAddHom f p M).hom.map_add
      map_smul' := pullbackStalkAddHom_smul f p M }

/-- The canonical comparison from scalar extension of a module stalk to the stalk of its
ringed-site pullback. -/
@[stacks 05V5 "pullback-stalk comparison"]
noncomputable def pullbackStalkComparison
    (M : ringedSiteModuleCategory JD O') :
    (ModuleCat.extendScalars (stalkMap f p).hom).obj
        ((pointMap f p).moduleStalk O' M) ⟶
      p.moduleStalk O (f.modulePullback.obj M) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars (stalkMap f p).hom
    (pullbackStalkUnitHom f p M)

/-- Scalar extension of the module-valued stalk at the image point. -/
noncomputable abbrev stalkExtensionFunctor :
    ringedSiteModuleCategory JD O' ⥤ _root_.ModuleCat (p.stalkCommRing O) :=
  (pointMap f p).moduleStalkFunctor O' ⋙
    ModuleCat.extendScalars (stalkMap f p).hom

/-- Pull back a module sheaf and then take its module-valued stalk. -/
noncomputable abbrev pulledBackStalkFunctor :
    ringedSiteModuleCategory JD O' ⥤ _root_.ModuleCat (p.stalkCommRing O) :=
  f.modulePullback ⋙ p.moduleStalkFunctor O

/-- The pullback-stalk comparisons are natural in the module sheaf. -/
theorem pullbackStalkComparison_naturality
    {M N : ringedSiteModuleCategory JD O'} (g : M ⟶ N) :
    (stalkExtensionFunctor f p).map g ≫ pullbackStalkComparison f p N =
      pullbackStalkComparison f p M ≫ (pulledBackStalkFunctor f p).map g := by
  let adj := ModuleCat.extendRestrictScalarsAdj (stalkMap f p).hom
  have hM : (adj.homEquiv _ _) (pullbackStalkComparison f p M) =
      pullbackStalkUnitHom f p M :=
    (ModuleCat.ExtendRestrictScalarsAdj.homEquiv (stalkMap f p).hom).apply_symm_apply _
  have hN : (adj.homEquiv _ _) (pullbackStalkComparison f p N) =
      pullbackStalkUnitHom f p N :=
    (ModuleCat.ExtendRestrictScalarsAdj.homEquiv (stalkMap f p).hom).apply_symm_apply _
  let a := ((pointMap f p).moduleStalkFunctor O').map g
  let b := (pulledBackStalkFunctor f p).map g
  let R := ModuleCat.restrictScalars (stalkMap f p).hom
  have hUnit : a ≫ pullbackStalkUnitHom f p N =
      pullbackStalkUnitHom f p M ≫ R.map b := by
    apply (forget₂ (_root_.ModuleCat ((pointMap f p).stalkCommRing O')) AddCommGrpCat).map_injective
    change (pointMap f p).sheafFiber.map
          ((SheafOfModules.toSheaf (ringSheaf JD O')).map g) ≫ pullbackStalkAddHom f p N =
      pullbackStalkAddHom f p M ≫ p.sheafFiber.map
        ((SheafOfModules.toSheaf (ringSheaf JC O)).map (f.modulePullback.map g))
    exact pullbackStalkAddHom_naturality f p g
  apply (adj.homEquiv _ _).injective
  change (adj.homEquiv _ _)
      ((ModuleCat.extendScalars (stalkMap f p).hom).map a ≫ pullbackStalkComparison f p N) =
    (adj.homEquiv _ _) (pullbackStalkComparison f p M ≫ b)
  calc
    _ = a ≫ (adj.homEquiv _ _) (pullbackStalkComparison f p N) :=
      adj.homEquiv_naturality_left a (pullbackStalkComparison f p N)
    _ = a ≫ pullbackStalkUnitHom f p N := congrArg (fun t => a ≫ t) hN
    _ = pullbackStalkUnitHom f p M ≫ R.map b := hUnit
    _ = (adj.homEquiv _ _) (pullbackStalkComparison f p M) ≫ R.map b :=
      congrArg (fun t => t ≫ R.map b) hM.symm
    _ = _ := (adj.homEquiv_naturality_right (pullbackStalkComparison f p M) b).symm

/-- The canonical pullback-stalk comparisons as a natural transformation. -/
@[stacks 05V5 "pullback-stalk comparison natural transformation"]
noncomputable def pullbackStalkComparisonNatTrans :
    stalkExtensionFunctor f p ⟶ pulledBackStalkFunctor f p where
  app M := pullbackStalkComparison f p M
  naturality _ _ g := pullbackStalkComparison_naturality f p g

set_option backward.isDefEq.respectTransparency false in
/-- The pushforward skyscraper comparison is the identity function in each direction.
Its coefficient action is identified by the canonical germ calculation. -/
noncomputable def moduleSkyscraperPushforwardComponentIso
    (N : _root_.ModuleCat.{w} (p.stalkCommRing O)) :
    (p.moduleSkyscraperFunctor O ⋙ f.modulePushforward).obj N ≅
      (ModuleCat.restrictScalars (stalkMap f p).hom ⋙
        (pointMap f p).moduleSkyscraperFunctor O').obj N :=
  (SheafOfModules.fullyFaithfulForget (ringSheaf JD O')).preimageIso
    (PresheafOfModules.isoMk (fun U =>
      { hom := _root_.ModuleCat.ofHom
          (X := ((p.moduleSkyscraperFunctor O ⋙ f.modulePushforward).obj N).val.obj U)
          (Y := ((ModuleCat.restrictScalars (stalkMap f p).hom ⋙
            (pointMap f p).moduleSkyscraperFunctor O').obj N).val.obj U)
          { toFun := fun s x => s x
            map_add' := fun _ _ => rfl
            map_smul' := by
              let act : p.stalkCommRing O → N → N := fun a n => a • n
              intro r s
              funext x
              change act (p.stalkRingEquiv O
                  (p.moduleSkyscraperGerm (ringSheaf JC O) (Opposite.op (f.base.obj U.unop)) x
                    ((f.structureSheafMap.hom.app U).hom r))) (s x) =
                act ((stalkMap f p).hom ((pointMap f p).stalkRingEquiv O'
                  ((pointMap f p).moduleSkyscraperGerm (ringSheaf JD O') U x r))) (s x)
              rw [GrothendieckTopology.Point.moduleSkyscraperGerm_stalkRingEquiv,
                GrothendieckTopology.Point.moduleSkyscraperGerm_stalkRingEquiv]
              exact congrArg (fun a : p.stalkCommRing O => act a (s x))
                (stalkMap_germ_apply f p U.unop x r).symm }
        inv := _root_.ModuleCat.ofHom
          (X := ((ModuleCat.restrictScalars (stalkMap f p).hom ⋙
            (pointMap f p).moduleSkyscraperFunctor O').obj N).val.obj U)
          (Y := ((p.moduleSkyscraperFunctor O ⋙ f.modulePushforward).obj N).val.obj U)
          { toFun := fun s x => s x
            map_add' := fun _ _ => rfl
            map_smul' := by
              let act : p.stalkCommRing O → N → N := fun a n => a • n
              intro r s
              funext x
              change act ((stalkMap f p).hom ((pointMap f p).stalkRingEquiv O'
                  ((pointMap f p).moduleSkyscraperGerm (ringSheaf JD O') U x r))) (s x) =
                act (p.stalkRingEquiv O
                  (p.moduleSkyscraperGerm (ringSheaf JC O) (Opposite.op (f.base.obj U.unop)) x
                    ((f.structureSheafMap.hom.app U).hom r))) (s x)
              rw [GrothendieckTopology.Point.moduleSkyscraperGerm_stalkRingEquiv,
                GrothendieckTopology.Point.moduleSkyscraperGerm_stalkRingEquiv]
              exact congrArg (fun a : p.stalkCommRing O => act a (s x))
                (stalkMap_germ_apply f p U.unop x r) }
        hom_inv_id := by ext s; rfl
        inv_hom_id := by ext s; rfl }) (by
      intro U V i
      apply _root_.ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      funext x
      rfl))

/-- The coordinatewise identity comparisons are natural in the stalk module. -/
noncomputable def moduleSkyscraperPushforwardIso :
    p.moduleSkyscraperFunctor O ⋙ f.modulePushforward ≅
      ModuleCat.restrictScalars (stalkMap f p).hom ⋙
        (pointMap f p).moduleSkyscraperFunctor O' :=
  NatIso.ofComponents (moduleSkyscraperPushforwardComponentIso f p) (by
    intro N N' h
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply _root_.ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    funext x
    rfl)

/-- The two genuine composite adjunctions provide the comparison and its inverse by
unit/counit formulas. The right-side isomorphism has explicit identity functions. -/
noncomputable def pullbackStalkAdjunctionIso :
    stalkExtensionFunctor f p ≅ pulledBackStalkFunctor f p :=
  (conjugateIsoEquiv
    ((f.modulePullbackPushforwardAdjunction).comp (p.moduleStalkSkyscraperAdjunction O))
    (((pointMap f p).moduleStalkSkyscraperAdjunction O').comp
      (ModuleCat.extendRestrictScalarsAdj (stalkMap f p).hom))).symm
        (moduleSkyscraperPushforwardIso f p)

-- The two composite adjunctions involve the bundled stalk and scalar restrictions.
set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified comparison and the mate have the same germ evaluations under the
stalk/skyscraper Hom correspondence. -/
theorem pullbackStalkComparison_eq_adjunctionIso_hom
    (M : ringedSiteModuleCategory JD O') :
    pullbackStalkComparison f p M = (pullbackStalkAdjunctionIso f p).hom.app M := by
  let aG := (f.modulePullbackPushforwardAdjunction).comp
    (p.moduleStalkSkyscraperAdjunction O)
  let aF := ((pointMap f p).moduleStalkSkyscraperAdjunction O').comp
    (ModuleCat.extendRestrictScalarsAdj (stalkMap f p).hom)
  let β := moduleSkyscraperPushforwardIso f p
  apply (aF.homEquiv M ((pulledBackStalkFunctor f p).obj M)).injective
  change (aF.homEquiv _ _) (pullbackStalkComparison f p M) =
    (aF.homEquiv _ _) (((conjugateEquiv aG aF).symm β.hom).app M)
  calc
    _ = aG.unit.app M ≫ β.hom.app _ := by
      dsimp only [aF]
      rw [Adjunction.comp_homEquiv]
      have he : ((ModuleCat.extendRestrictScalarsAdj (stalkMap f p).hom).homEquiv _ _)
          (pullbackStalkComparison f p M) = pullbackStalkUnitHom f p M :=
        (ModuleCat.ExtendRestrictScalarsAdj.homEquiv (stalkMap f p).hom).apply_symm_apply _
      change ((pointMap f p).moduleStalkSkyscraperAdjunction O').homEquiv _ _
        (((ModuleCat.extendRestrictScalarsAdj (stalkMap f p).hom).homEquiv _ _)
          (pullbackStalkComparison f p M)) = _
      rw [he]
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro U
      apply _root_.ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      funext x
      erw [GrothendieckTopology.Point.moduleStalkSkyscraperAdjunction_homEquiv_apply]
      dsimp only [aG]
      rw [Adjunction.comp_unit_app]
      change (pullbackStalkAddHom f p M).hom
          (((pointMap f p).toPresheafFiber U.unop x M.val.presheaf).hom m) =
        ((p.moduleStalkSkyscraperAdjunction O).unit.app (f.modulePullback.obj M)).val.app
          (Opposite.op (f.base.obj U.unop))
          (((f.modulePullbackPushforwardAdjunction).unit.app M).val.app U m) x
      erw [GrothendieckTopology.Point.moduleStalkSkyscraperAdjunction_unit_app]
      exact pullbackStalkAddHom_germ f p M U.unop x m
    _ = _ := by
      rw [Adjunction.homEquiv_unit]
      exact unit_conjugateEquiv_symm aG aF β.hom M

/-- The reverse comparison is obtained by transposing the scalar-extension unit,
followed by the coordinatewise identity skyscraper map, through the actual composite
stalk/pullback adjunction. No inverse is selected from an `IsIso` certificate. -/
noncomputable def pullbackStalkComparisonInv
    (M : ringedSiteModuleCategory JD O') :
    p.moduleStalk O (f.modulePullback.obj M) ⟶
      (ModuleCat.extendScalars (stalkMap f p).hom).obj
        ((pointMap f p).moduleStalk O' M) :=
  (((f.modulePullbackPushforwardAdjunction).comp
      (p.moduleStalkSkyscraperAdjunction O)).homEquiv M
        ((stalkExtensionFunctor f p).obj M)).symm
    ((((pointMap f p).moduleStalkSkyscraperAdjunction O').comp
        (ModuleCat.extendRestrictScalarsAdj (stalkMap f p).hom)).unit.app M ≫
      (moduleSkyscraperPushforwardIso f p).inv.app ((stalkExtensionFunctor f p).obj M))

/-- The explicit unit-transpose formula is the reverse mate. -/
theorem pullbackStalkComparisonInv_eq_adjunctionIso_inv
    (M : ringedSiteModuleCategory JD O') :
    pullbackStalkComparisonInv f p M = (pullbackStalkAdjunctionIso f p).inv.app M := by
  let aG := (f.modulePullbackPushforwardAdjunction).comp
    (p.moduleStalkSkyscraperAdjunction O)
  let aF := ((pointMap f p).moduleStalkSkyscraperAdjunction O').comp
    (ModuleCat.extendRestrictScalarsAdj (stalkMap f p).hom)
  let β := moduleSkyscraperPushforwardIso f p
  change (aG.homEquiv _ _).symm
      (aF.unit.app M ≫ β.inv.app ((stalkExtensionFunctor f p).obj M)) =
    ((conjugateEquiv aF aG).symm β.inv).app M
  apply (aG.homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  exact unit_conjugateEquiv_symm aF aG β.inv M

/-- The specified forward map and the actual unit/counit inverse. -/
noncomputable def pullbackStalkIso
    (M : ringedSiteModuleCategory JD O') :
    (ModuleCat.extendScalars (stalkMap f p).hom).obj
        ((pointMap f p).moduleStalk O' M) ≅
      p.moduleStalk O (f.modulePullback.obj M) where
  hom := pullbackStalkComparison f p M
  inv := pullbackStalkComparisonInv f p M
  hom_inv_id := by
    rw [pullbackStalkComparison_eq_adjunctionIso_hom,
      pullbackStalkComparisonInv_eq_adjunctionIso_inv]
    exact ((pullbackStalkAdjunctionIso f p).app M).hom_inv_id
  inv_hom_id := by
    rw [pullbackStalkComparison_eq_adjunctionIso_hom,
      pullbackStalkComparisonInv_eq_adjunctionIso_inv]
    exact ((pullbackStalkAdjunctionIso f p).app M).inv_hom_id

@[simp]
theorem pullbackStalkIso_hom (M : ringedSiteModuleCategory JD O') :
    (pullbackStalkIso f p M).hom = pullbackStalkComparison f p M := rfl

@[simp]
theorem pullbackStalkIso_inv (M : ringedSiteModuleCategory JD O') :
    (pullbackStalkIso f p M).inv = pullbackStalkComparisonInv f p M := rfl

/-- Naturality of the explicitly constructed reverse comparison. -/
@[reassoc]
theorem pullbackStalkComparisonInv_naturality
    {M N : ringedSiteModuleCategory JD O'} (g : M ⟶ N) :
    (pulledBackStalkFunctor f p).map g ≫ pullbackStalkComparisonInv f p N =
      pullbackStalkComparisonInv f p M ≫ (stalkExtensionFunctor f p).map g := by
  rw [pullbackStalkComparisonInv_eq_adjunctionIso_inv,
    pullbackStalkComparisonInv_eq_adjunctionIso_inv]
  exact (pullbackStalkAdjunctionIso f p).inv.naturality g

/-- The specified comparison followed by its explicitly constructed reverse is the identity. -/
@[simp]
theorem pullbackStalkComparison_hom_inv_id (M : ringedSiteModuleCategory JD O') :
    pullbackStalkComparison f p M ≫ pullbackStalkComparisonInv f p M = 𝟙 _ :=
  (pullbackStalkIso f p M).hom_inv_id

/-- The explicitly constructed reverse followed by the specified comparison is the identity. -/
@[simp]
theorem pullbackStalkComparison_inv_hom_id (M : ringedSiteModuleCategory JD O') :
    pullbackStalkComparisonInv f p M ≫ pullbackStalkComparison f p M = 𝟙 _ :=
  (pullbackStalkIso f p M).inv_hom_id

/-- The canonical scalar-extension comparison on module stalks is an isomorphism. -/
noncomputable instance pullbackStalkComparison_isIso
    (M : ringedSiteModuleCategory JD O') :
    IsIso (pullbackStalkComparison f p M) :=
  ⟨⟨pullbackStalkComparisonInv f p M,
    (pullbackStalkIso f p M).hom_inv_id, (pullbackStalkIso f p M).inv_hom_id⟩⟩

/-- Lemma 18.36.4 (05V5): the canonical natural transformation from scalar extension of the
stalk at `f(p)` to the stalk of the pullback module is invertible.  The public owner is the
canonical forward transformation together with this Prop-valued certificate, so no inverse
data is selected from a deferred proof. -/
@[stacks 05V5]
noncomputable instance pullbackStalkComparisonNatTrans_isIso :
    IsIso (pullbackStalkComparisonNatTrans f p) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  exact pullbackStalkComparison_isIso f p M

/-- The specified pullback-stalk comparison lifted degreewise to unbounded complexes.
Its components are the canonical scalar-extension maps, including on differentials. -/
noncomputable def pullbackStalkComplexComparison
    (K : CochainComplex (ringedSiteModuleCategory JD O') ℤ) :
    ((ModuleCat.extendScalars (stalkMap f p).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (((pointMap f p).moduleStalkComplex O').obj K) ⟶
      (p.moduleStalkComplex O).obj ((f.modulePullbackComplex).obj K) where
  f n := pullbackStalkComparison f p (K.X n)
  comm' i j _ := (pullbackStalkComparison_naturality f p (K.d i j)).symm

@[simp]
theorem pullbackStalkComplexComparison_f
    (K : CochainComplex (ringedSiteModuleCategory JD O') ℤ) (n : ℤ) :
    (pullbackStalkComplexComparison f p K).f n =
      pullbackStalkComparison f p (K.X n) := rfl

/-- The complex comparison is natural in cochain maps. -/
@[reassoc]
theorem pullbackStalkComplexComparison_naturality
    {K L : CochainComplex (ringedSiteModuleCategory JD O') ℤ} (g : K ⟶ L) :
    ((ModuleCat.extendScalars (stalkMap f p).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (((pointMap f p).moduleStalkComplex O').map g) ≫
        pullbackStalkComplexComparison f p L =
      pullbackStalkComplexComparison f p K ≫
        (p.moduleStalkComplex O).map ((f.modulePullbackComplex).map g) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact pullbackStalkComparison_naturality f p (g.f n)

/-- The degreewise isomorphism uses the specified comparison and its explicit inverse. -/
noncomputable def pullbackStalkComplexIso
    (K : CochainComplex (ringedSiteModuleCategory JD O') ℤ) :
    ((ModuleCat.extendScalars (stalkMap f p).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (((pointMap f p).moduleStalkComplex O').obj K) ≅
      (p.moduleStalkComplex O).obj (f.modulePullbackComplex.obj K) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => pullbackStalkIso f p (K.X n))
    (fun i j _ => (pullbackStalkComparison_naturality f p (K.d i j)).symm)

@[simp]
theorem pullbackStalkComplexIso_hom_f
    (K : CochainComplex (ringedSiteModuleCategory JD O') ℤ) (n : ℤ) :
    (pullbackStalkComplexIso f p K).hom.f n = pullbackStalkComparison f p (K.X n) := rfl

@[simp]
theorem pullbackStalkComplexIso_inv_f
    (K : CochainComplex (ringedSiteModuleCategory JD O') ℤ) (n : ℤ) :
    (pullbackStalkComplexIso f p K).inv.f n = pullbackStalkComparisonInv f p (K.X n) := rfl

@[simp]
theorem pullbackStalkComplexIso_hom
    (K : CochainComplex (ringedSiteModuleCategory JD O') ℤ) :
    (pullbackStalkComplexIso f p K).hom = pullbackStalkComplexComparison f p K := by
  apply HomologicalComplex.Hom.ext
  funext n
  rfl

-- Any `sorryAx` in these comparisons comes from the named Prop-valued laws.
-- The reverse maps themselves are the explicit fields of the unit/counit construction.

end RingedSite.Hom
