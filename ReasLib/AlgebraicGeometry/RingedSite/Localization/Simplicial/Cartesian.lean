module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Cocontinuous.StructureIso
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Iso
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Cartesian
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial

/-!
# Cartesian modules on a ringed total localization

An `O`-module on `((C / K)_total, O)` is cartesian when every simplex-operator comparison
`f_φ^* F_m ⟶ F_n` is an isomorphism. Inverse and direct image of modules along the ringed
augmentation `a` are `toAmbient.modulePullback` and `toAmbient.modulePushforward`.
-/

-- Local declaration justification (metaprogramming implementation): Exposed module
-- comparisons retain private component data and private Prop-valued linearity laws.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Functor Grothendieck
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily
  (OverSite overTopology overSiteDiagram overSiteTotalTopology totalForget
    overSite_ι_isContinuous overSite_ι_isCocontinuous overMap overSitePrecoverage)

variable {X : RingedSite.{u, v, w}}
variable (K : SimplicialObject (FormalCoproduct.{ι} X.carrier))
variable [UnivLE.{max ι u v, w}]
variable [HasSheafify (overSiteTotalTopology X.siteTopology K) (Type w)]
variable [HasWeakSheafify (overSiteTotalTopology X.siteTopology K) (Type w)]
variable [∀ n : SimplexCategory,
    HasSheafify (overTopology X.siteTopology (K.obj (op n))) (Type w)]
variable [∀ n : SimplexCategory,
    HasWeakSheafify (overTopology X.siteTopology (K.obj (op n))) (Type w)]
variable [∀ P : (Grothendieck (overSiteDiagram K))ᵒᵖ ⥤ Type w,
    (totalForget K).op.HasPointwiseRightKanExtension P]
variable [∀ n : SimplexCategory, ∀ P : (OverSite (K.obj (op n)))ᵒᵖ ⥤ Type w,
    (Grothendieck.ι (overSiteDiagram K) (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ {m n : SimplexCategory} (φ : m ⟶ n),
    ∀ P : (OverSite (K.obj (op n)))ᵒᵖ ⥤ Type w,
      (overMap (K.map φ.op)).op.HasPointwiseRightKanExtension P]
variable [(overSiteTotalTopology X.siteTopology K).HasSheafCompose
    (CategoryTheory.forget RingCat.{w})]
variable [X.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [∀ n : SimplexCategory,
    (overTopology X.siteTopology (K.obj (op n))).HasSheafCompose
      (CategoryTheory.forget RingCat.{w})]
variable [(SheafOfModules.restrictScalars.{w} (toAmbient K).structureMap).IsRightAdjoint]
variable [∀ n : SimplexCategory,
    (SheafOfModules.restrictScalars.{w} (stageIncl K n).structureMap).IsRightAdjoint]
variable [∀ {m n : SimplexCategory} (φ : m ⟶ n),
    (SheafOfModules.restrictScalars.{w} (stageMap K φ).structureMap).IsRightAdjoint]

/-- Inverse image `a^*` of `O_C`-modules along the ringed augmentation
`a : (Sh((C / K)_total), O) ⟶ (Sh(C), O_C)`. -/
abbrev modulePullback :
    SheafOfModules.{w} X.structureSheaf ⥤ SheafOfModules.{w} (ringSheaf K) :=
  (toAmbient K).modulePullback

/-- `modulePullback` is module pullback along `toAmbient`. -/
theorem modulePullback_eq :
    modulePullback K = (toAmbient K).modulePullback :=
  rfl

/-- Direct image `a_*` of `O`-modules along the ringed augmentation `a`. -/
abbrev modulePushforward :
    SheafOfModules.{w} (ringSheaf K) ⥤ SheafOfModules.{w} X.structureSheaf :=
  (toAmbient K).modulePushforward

/-- `modulePushforward` is module pushforward along `toAmbient`. -/
theorem modulePushforward_eq :
    modulePushforward K = (toAmbient K).modulePushforward :=
  rfl


/-- Restriction of an `O`-module on `((C / K)_total, O)` to the degree-`n` site,
i.e. `F_n = g_n^* F`. -/
abbrev moduleComponent (n : SimplexCategory) :
    SheafOfModules.{w} (ringSheaf K) ⥤
      SheafOfModules.{w} (AtSR.ringSheaf (K.obj (op n))) :=
  (stageIncl K n).modulePullback

/-- `moduleComponent n` is module pullback along the stage inclusion `g_n`. -/
theorem moduleComponent_eq (n : SimplexCategory) :
    moduleComponent K n = (stageIncl K n).modulePullback :=
  rfl

/-- Relocalization `u_φ : C / K_n ⥤ C / K_m` is continuous for the inherited topologies. -/
instance diagramMap_isContinuous {m n : SimplexCategory} (φ : m ⟶ n) :
    ((overSiteDiagram K).map φ.op).toFunctor.IsContinuous
      (overTopology X.siteTopology (K.obj (op n)))
      (overTopology X.siteTopology (K.obj (op m))) :=
  sorry

/-- The composite `u_φ ⋙ ι` is continuous, as a composite of continuous stage and fiber
functors. -/
instance overMap_comp_ι_isContinuous {m n : SimplexCategory} (φ : m ⟶ n) :
    (((overSiteDiagram K).map φ.op).toFunctor ⋙
        Grothendieck.ι (overSiteDiagram K) (op m)).IsContinuous
      (overTopology X.siteTopology (K.obj (op n)))
      (overSiteTotalTopology X.siteTopology K) :=
  sorry

/-- Restriction of a type-valued sheaf on `(C / K)_total` to the degree-`n` site. -/
def typeComponent (n : SimplexCategory) :
    Sheaf (overSiteTotalTopology X.siteTopology K) (Type w) ⥤
      Sheaf (overTopology X.siteTopology (K.obj (op n))) (Type w) :=
  (Grothendieck.ι (overSiteDiagram K) (op n)).sheafPushforwardContinuous (Type w)
    (overTopology X.siteTopology (K.obj (op n)))
    (overSiteTotalTopology X.siteTopology K)

/-- `typeComponent n` is continuous sheaf pushforward along the fiber inclusion `ι`. -/
theorem typeComponent_eq (n : SimplexCategory) :
    typeComponent K n =
      (Grothendieck.ι (overSiteDiagram K) (op n)).sheafPushforwardContinuous (Type w)
        (overTopology X.siteTopology (K.obj (op n)))
        (overSiteTotalTopology X.siteTopology K) :=
  rfl

/-- Type-valued comparison `(u_φ ⋙ ι_m)⁻¹ G ⟶ ι_n⁻¹ G` obtained from `ιNatTrans`. -/
private def typeTransition {m n : SimplexCategory} (φ : m ⟶ n)
    (G : Sheaf (overSiteTotalTopology X.siteTopology K) (Type w)) :
    ((((overSiteDiagram K).map φ.op).toFunctor ⋙
          Grothendieck.ι (overSiteDiagram K) (op m)).sheafPushforwardContinuous (Type w)
        (overTopology X.siteTopology (K.obj (op n)))
        (overSiteTotalTopology X.siteTopology K)).obj G ⟶
      (typeComponent K n).obj G :=
  (@sheafPushforwardContinuousNatTrans _ _ _ _ _ _ (ιNatTrans φ.op) (Type w) _
      (overTopology X.siteTopology (K.obj (op n)))
      (overSiteTotalTopology X.siteTopology K)
      (overSite_ι_isContinuous X.siteTopology K n)
      (overMap_comp_ι_isContinuous K φ)).app G

/-- Geometric inverse image of an `O`-module along the stage inclusion `g_n`. -/
def moduleInverseImageComponent (n : SimplexCategory) :
    SheafOfModules.{w} (ringSheaf K) ⥤
      SheafOfModules.{w}
        ((stageIncl K n).toTopos.ringInverseImage.obj (ringSheaf K)) :=
  (stageIncl K n).toTopos.moduleInverseImage (ringSheaf K)

/-- Cocontinuous inverse image along `ι` is isomorphic to continuous restriction. -/
private def stageIncl_cocontinuousContinuousIso (n : SimplexCategory) :
    (Grothendieck.ι (overSiteDiagram K) (op n)).sheafPullbackCocontinuous (Type w)
        (overTopology X.siteTopology (K.obj (op n)))
        (overSiteTotalTopology X.siteTopology K) ≅
      typeComponent K n :=
  CocontinuousPullback.comparisonIso.{w}
    (Grothendieck.ι (overSiteDiagram K) (op n))
    (overTopology X.siteTopology (K.obj (op n)))
    (overSiteTotalTopology X.siteTopology K)

/-- Underlying type-valued sheaves identify geometric inverse image along `g_n` with
restriction of the underlying sheaf of `F` along `ι`. -/
def moduleInverseImage_underlyingIso
    (F : SheafOfModules.{w} (ringSheaf K)) (n : SimplexCategory) :
    (Sheaf.InternalModule.ToInternal.underlying
        ((stageIncl K n).toTopos.ringInverseImage.obj (ringSheaf K))).obj
      ((moduleInverseImageComponent K n).obj F) ≅
      (typeComponent K n).obj
        ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K)).obj F) :=
  ((stageIncl K n).toTopos.moduleInverseImageForgetIso (ringSheaf K)).app F ≪≫
    (stageIncl_cocontinuousContinuousIso K n).app
      ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K)).obj F)

/-- Cocontinuous inverse image along `overMap` is isomorphic to continuous restriction. -/
def stageMap_cocontinuousContinuousIso {m n : SimplexCategory} (φ : m ⟶ n) :
    (overMap (K.map φ.op)).sheafPullbackCocontinuous (Type w)
        (overTopology X.siteTopology (K.obj (op n)))
        (overTopology X.siteTopology (K.obj (op m))) ≅
      (overMap (K.map φ.op)).sheafPushforwardContinuous (Type w)
        (overTopology X.siteTopology (K.obj (op n)))
        (overTopology X.siteTopology (K.obj (op m))) :=
  CocontinuousPullback.comparisonIso.{w} (overMap (K.map φ.op))
    (overTopology X.siteTopology (K.obj (op n)))
    (overTopology X.siteTopology (K.obj (op m)))

/-- Identify a module component with restriction of its underlying sheaf, using
reverse scalar restriction along the displayed structure-ring isomorphism. -/
def moduleComponentUnderlyingIso (F : SheafOfModules.{w} (ringSheaf K))
    (n : SimplexCategory) :
    (Sheaf.InternalModule.ToInternal.underlying
        (AtSR.ringSheaf (K.obj (op n)))).obj
      ((moduleComponent K n).obj F) ≅
      (typeComponent K n).obj
        ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K)).obj F) :=
  let e := @Cocontinuous.structureMapIso (AtSR.site (K.obj (op n)))
    (site K) (Grothendieck.ι (overSiteDiagram K) (op n))
    (stageIncl_isCocontinuous K n)
    inferInstance inferInstance inferInstance inferInstance
    ((sheafToPresheaf (overTopology X.siteTopology (K.obj (op n)))
      RingCat.{w}).mapIso (stageRingIso K n).symm)
  let N := (moduleInverseImageComponent K n).obj F
  ((Sheaf.InternalModule.ToInternal.underlying
      ((stageIncl K n).toTopos.ringInverseImage.obj
        (ringSheaf K))).mapIso
    (SheafOfModules.ChangeOfRings.extendRestrictUnitIso e N)).symm ≪≫
      moduleInverseImage_underlyingIso K F n

/-- Identify module pullback along a simplex operator with continuous restriction
of its underlying sheaf, using the actual reverse coefficient map. -/
def modulePullbackUnderlyingIso {m n : SimplexCategory} (φ : m ⟶ n)
    (M : SheafOfModules.{w} (AtSR.ringSheaf (K.obj (op m)))) :
    (Sheaf.InternalModule.ToInternal.underlying
        (AtSR.ringSheaf (K.obj (op n)))).obj
      ((stageMap K φ).modulePullback.obj M) ≅
      ((overMap (K.map φ.op)).sheafPushforwardContinuous (Type w)
        (overTopology X.siteTopology (K.obj (op n)))
        (overTopology X.siteTopology (K.obj (op m)))).obj
          ((Sheaf.InternalModule.ToInternal.underlying
            (AtSR.ringSheaf (K.obj (op m)))).obj M) :=
  let e := @Cocontinuous.structureMapIso (AtSR.site (K.obj (op n)))
    (AtSR.site (K.obj (op m))) (overMap (K.map φ.op))
    (AtSR.overMap_isCocontinuous_site (K.map φ.op))
    inferInstance inferInstance inferInstance inferInstance
    ((sheafToPresheaf (overTopology X.siteTopology (K.obj (op n)))
      RingCat.{w}).mapIso (AtSR.mapRingSheafIso (K.map φ.op)).symm)
  let N := ((stageMap K φ).toTopos.moduleInverseImage
    (AtSR.ringSheaf (K.obj (op m)))).obj M
  ((Sheaf.InternalModule.ToInternal.underlying
      ((stageMap K φ).toTopos.ringInverseImage.obj
        (AtSR.ringSheaf (K.obj (op m))))).mapIso
    (SheafOfModules.ChangeOfRings.extendRestrictUnitIso e N)).symm ≪≫
      ((stageMap K φ).toTopos.moduleInverseImageForgetIso
        (AtSR.ringSheaf (K.obj (op m)))).app M ≪≫
      (stageMap_cocontinuousContinuousIso K φ).app
        ((Sheaf.InternalModule.ToInternal.underlying
          (AtSR.ringSheaf (K.obj (op m)))).obj M)

/-- Restriction along `u_φ ⋙ ι_m` identifies with the composite of fiber restriction
and stage restriction. -/
private def typeComponentCompIso {m n : SimplexCategory} (φ : m ⟶ n) :
    typeComponent K m ⋙
      ((overSiteDiagram K).map φ.op).toFunctor.sheafPushforwardContinuous (Type w)
        (overTopology X.siteTopology (K.obj (op n)))
        (overTopology X.siteTopology (K.obj (op m))) ≅
      (((overSiteDiagram K).map φ.op).toFunctor ⋙
          Grothendieck.ι (overSiteDiagram K) (op m)).sheafPushforwardContinuous (Type w)
        (overTopology X.siteTopology (K.obj (op n)))
        (overSiteTotalTopology X.siteTopology K) :=
  @sheafPushforwardContinuousComp _ _ _ _ _ _
    ((overSiteDiagram K).map φ.op).toFunctor
    (Grothendieck.ι (overSiteDiagram K) (op m)) (Type w) _
    (overTopology X.siteTopology (K.obj (op n)))
    (overTopology X.siteTopology (K.obj (op m)))
    (overSiteTotalTopology X.siteTopology K) _ inferInstance


/-- Direct-image form of the type-valued comparison: `F_m ⟶ (f_φ)_* F_n`. -/
private def typeTransitionDirect {m n : SimplexCategory} (φ : m ⟶ n)
    (G : Sheaf (overSiteTotalTopology X.siteTopology K) (Type w)) :
    (typeComponent K m).obj G ⟶
      ((overMap (K.map φ.op)).sheafPushforwardCocontinuous (Type w)
        (overTopology X.siteTopology (K.obj (op n)))
        (overTopology X.siteTopology (K.obj (op m)))).obj
        ((typeComponent K n).obj G) :=
  ((overMap (K.map φ.op)).sheafPullbackCocontinuousAdjunction
      (overTopology X.siteTopology (K.obj (op n)))
      (overTopology X.siteTopology (K.obj (op m)))).homEquiv
    ((typeComponent K m).obj G) ((typeComponent K n).obj G)
    ((stageMap_cocontinuousContinuousIso K φ).hom.app ((typeComponent K m).obj G) ≫
      (typeComponentCompIso K φ).hom.app G ≫
      typeTransition K φ G)


/-- Restriction of scalars does not change the underlying type-valued sheaf. -/
private def restrictScalars_underlyingIso (n : SimplexCategory)
    {R R' : Sheaf (overTopology X.siteTopology (K.obj (op n))) RingCat.{w}} (α : R ⟶ R') :
    SheafOfModules.restrictScalars.{w} α ⋙
        Sheaf.InternalModule.ToInternal.underlying R ≅
      Sheaf.InternalModule.ToInternal.underlying R' :=
  Iso.refl _


/-- Underlying type-valued comparison of `moduleTransitionDirect`, as a map of sheaves of
types on `C / K_m`. -/
private def moduleTransitionDirect_underlying {m n : SimplexCategory} (φ : m ⟶ n)
    (F : SheafOfModules.{w} (ringSheaf K)) :
    (Sheaf.InternalModule.ToInternal.underlying
        ((stageIncl K m).toTopos.ringInverseImage.obj (ringSheaf K))).obj
      ((moduleInverseImageComponent K m).obj F) ⟶
    (Sheaf.InternalModule.ToInternal.underlying
        ((stageIncl K m).toTopos.ringInverseImage.obj (ringSheaf K))).obj
      ((SheafOfModules.restrictScalars.{w} (stageIncl K m).structureMap).obj
        ((stageMap K φ).modulePushforward.obj ((moduleComponent K n).obj F))) :=
  (moduleInverseImage_underlyingIso K F m).hom ≫
    typeTransitionDirect K φ
      ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K)).obj F) ≫
      ((overMap (K.map φ.op)).sheafPushforwardCocontinuous (Type w)
          (overTopology X.siteTopology (K.obj (op n)))
          (overTopology X.siteTopology (K.obj (op m)))).map
        ((moduleInverseImage_underlyingIso K F n).inv ≫
          (Sheaf.InternalModule.ToInternal.underlying
              ((stageIncl K n).toTopos.ringInverseImage.obj (ringSheaf K))).map
            ((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
                (stageIncl K n).structureMap).unit.app
              ((moduleInverseImageComponent K n).obj F))) ≫
      (ToposHom.ModulePushforward.forgetIso (stageMap K φ)).inv.app
        ((moduleComponent K n).obj F) ≫
      (restrictScalars_underlyingIso K m (stageIncl K m).structureMap).inv.app
        ((stageMap K φ).modulePushforward.obj ((moduleComponent K n).obj F))

/-- The underlying direct-image comparison preserves addition and scalar multiplication. -/
private theorem moduleTransitionDirect_linear {m n : SimplexCategory} (φ : m ⟶ n)
    (F : SheafOfModules.{w} (ringSheaf K)) :
    let R := (stageIncl K m).toTopos.ringInverseImage.obj (ringSheaf K)
    let M := (moduleInverseImageComponent K m).obj F
    let α := moduleTransitionDirect_underlying K φ F
    (∀ U (x y : M.val.obj U),
      Sheaf.InternalModule.underlyingApp R α U (x + y) =
        Sheaf.InternalModule.underlyingApp R α U x +
          Sheaf.InternalModule.underlyingApp R α U y) ∧
    (∀ U (r : R.obj.obj U) (x : M.val.obj U),
      Sheaf.InternalModule.underlyingApp R α U (r • x) =
        r • Sheaf.InternalModule.underlyingApp R α U x) := sorry

/-- Geometric module comparison `g_m⁻¹ F ⟶ (f_φ)_* F_n` over the inverse-image ring of `g_m`. -/
private def moduleTransitionDirect_geom {m n : SimplexCategory} (φ : m ⟶ n)
    (F : SheafOfModules.{w} (ringSheaf K)) :
    (moduleInverseImageComponent K m).obj F ⟶
      (SheafOfModules.restrictScalars.{w} (stageIncl K m).structureMap).obj
        ((stageMap K φ).modulePushforward.obj ((moduleComponent K n).obj F)) :=
  Sheaf.InternalModule.homOfUnderlying
    ((stageIncl K m).toTopos.ringInverseImage.obj (ringSheaf K))
    (moduleTransitionDirect_underlying K φ F)
    (moduleTransitionDirect_linear K φ F).1 (moduleTransitionDirect_linear K φ F).2

/-- Direct-image comparison `F_m ⟶ (f_φ)_* F_n` of `O`-modules, obtained by extending scalars
along the stage structure map and applying the scalar-extension counit. -/
def moduleTransitionDirect {m n : SimplexCategory} (φ : m ⟶ n)
    (F : SheafOfModules.{w} (ringSheaf K)) :
    (moduleComponent K m).obj F ⟶
      (stageMap K φ).modulePushforward.obj ((moduleComponent K n).obj F) :=
  (SheafOfModules.ChangeOfRings.extendScalars (stageIncl K m).structureMap).map
      (moduleTransitionDirect_geom K φ F) ≫
    (SheafOfModules.ChangeOfRings.extendRestrictAdjunction
        (stageIncl K m).structureMap).counit.app
      ((stageMap K φ).modulePushforward.obj ((moduleComponent K n).obj F))

/-- The stage scalar-extension unit carries the actual direct comparison back to
its geometric comparison. This is the scalar adjunction triangle, so the
underlying formula retains the original unit, not an unrelated isomorphism. -/
theorem moduleTransitionDirect_unit {m n : SimplexCategory} (φ : m ⟶ n)
    (F : SheafOfModules.{w} (ringSheaf K)) :
    (SheafOfModules.ChangeOfRings.extendRestrictAdjunction
        (stageIncl K m).structureMap).unit.app
        ((moduleInverseImageComponent K m).obj F) ≫
      (SheafOfModules.restrictScalars (stageIncl K m).structureMap).map
        (moduleTransitionDirect K φ F) = moduleTransitionDirect_geom K φ F := by
  let adj := SheafOfModules.ChangeOfRings.extendRestrictAdjunction
    (stageIncl K m).structureMap
  change adj.homEquiv _ _ (moduleTransitionDirect K φ F) = _
  change adj.homEquiv _ _ ((adj.homEquiv _ _).symm
    (moduleTransitionDirect_geom K φ F)) = _
  exact Equiv.apply_symm_apply _ _

/-- The underlying scalar-unit formula for the actual direct comparison. -/
private theorem moduleTransitionDirect_unit_underlying
    {m n : SimplexCategory} (φ : m ⟶ n)
    (F : SheafOfModules.{w} (ringSheaf K)) :
    (Sheaf.InternalModule.ToInternal.underlying
        ((stageIncl K m).toTopos.ringInverseImage.obj (ringSheaf K))).map
      ((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
          (stageIncl K m).structureMap).unit.app
        ((moduleInverseImageComponent K m).obj F)) ≫
      (Sheaf.InternalModule.ToInternal.underlying
        (AtSR.ringSheaf (K.obj (op m)))).map (moduleTransitionDirect K φ F) =
      moduleTransitionDirect_underlying K φ F := by
  have h := congrArg
    ((Sheaf.InternalModule.ToInternal.underlying
      ((stageIncl K m).toTopos.ringInverseImage.obj (ringSheaf K))).map)
    (moduleTransitionDirect_unit K φ F)
  ext V x
  exact congrArg (fun a ↦ a.hom.app V x) h

/-- The source comparison `F(φ) : f_φ^* F_m ⟶ F_n` of `O`-modules. -/
def moduleTransition {m n : SimplexCategory} (φ : m ⟶ n)
    (F : SheafOfModules.{w} (ringSheaf K)) :
    (stageMap K φ).modulePullback.obj ((moduleComponent K m).obj F) ⟶
      (moduleComponent K n).obj F :=
  ((stageMap K φ).moduleAdjunction.homEquiv
      ((moduleComponent K m).obj F) ((moduleComponent K n).obj F)).symm
    (moduleTransitionDirect K φ F)

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the scalar adjunction mate of the module transition recovers
the mate for the underlying topos, through the fixed forgetful comparisons. -/
private theorem moduleTransition_underlying_mate {m n : SimplexCategory} (φ : m ⟶ n)
    (F : SheafOfModules.{w} (ringSheaf K)) :
    let f := stageMap K φ
    let M := (moduleComponent K m).obj F
    let N := (moduleComponent K n).obj F
    let U := Sheaf.InternalModule.ToInternal.underlying
      (f.toTopos.ringInverseImage.obj (AtSR.ringSheaf (K.obj (op m))))
    U.map ((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
          f.structureMap).unit.app
        ((f.toTopos.moduleInverseImage (AtSR.ringSheaf (K.obj (op m)))).obj M)) ≫
      (Sheaf.InternalModule.ToInternal.underlying
        (AtSR.ringSheaf (K.obj (op n)))).map (moduleTransition K φ F) =
      (f.toTopos.moduleInverseImageForgetIso
        (AtSR.ringSheaf (K.obj (op m)))).hom.app M ≫
        (f.toTopos.adjunction.homEquiv _ _).symm
          ((Sheaf.InternalModule.ToInternal.underlying
            (AtSR.ringSheaf (K.obj (op m)))).map
              (moduleTransitionDirect K φ F) ≫
            (ToposHom.ModulePushforward.forgetIso f).hom.app N) := by
  dsimp only
  let f := stageMap K φ
  let M := (moduleComponent K m).obj F
  let N := (moduleComponent K n).obj F
  let R := AtSR.ringSheaf (K.obj (op m))
  let U := Sheaf.InternalModule.ToInternal.underlying (f.toTopos.ringInverseImage.obj R)
  have h : (ToposHom.ModulePullback.scalarAdjunction f).homEquiv _ _
      (moduleTransition K φ F) =
      ((f.toTopos.moduleAdjunction R).homEquiv _ _).symm
        (moduleTransitionDirect K φ F ≫ f.moduleRightComparison.inv.app N) := by
    unfold moduleTransition ToposHom.moduleAdjunction
    rw [Adjunction.homEquiv_ofNatIsoRight_symm_apply]
    unfold ToposHom.moduleCompositeAdjunction
    erw [Adjunction.comp_homEquiv (f.toTopos.moduleAdjunction R)
      (ToposHom.ModulePullback.scalarAdjunction f)]
    exact Equiv.apply_symm_apply _ _
  change U.map ((ToposHom.ModulePullback.scalarAdjunction f).homEquiv _ _
    (moduleTransition K φ F)) = _
  rw [h]
  unfold MorphismOfTopoiIn.moduleAdjunction
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change U.map (f.toTopos.moduleUnmate R M _
    (moduleTransitionDirect K φ F ≫ f.moduleRightComparison.inv.app N)) = _
  change f.toTopos.moduleUnmateUnderlying R M _
    (moduleTransitionDirect K φ F ≫ f.moduleRightComparison.inv.app N) = _
  have hc : (Sheaf.InternalModule.ToInternal.underlying R).map
        (f.moduleRightComparison.inv.app N) =
      (ToposHom.ModulePushforward.forgetIso f).hom.app N ≫
        f.moduleRightCompositeForgetIso.inv.app N := by
    ext V x
    rfl
  unfold MorphismOfTopoiIn.moduleUnmateUnderlying
  apply congrArg (fun a ↦
    (f.toTopos.moduleInverseImageForgetIso R).hom.app M ≫
      (f.toTopos.adjunction.homEquiv _ _).symm a)
  erw [Functor.map_comp, hc, Category.assoc]
  change _ ≫ _ ≫ f.moduleRightCompositeForgetIso.inv.app N ≫
    f.moduleRightCompositeForgetIso.hom.app N = _
  simp
  rfl

/-- The adjunction mate of `moduleTransition` is `moduleTransitionDirect`. -/
theorem moduleTransition_homEquiv {m n : SimplexCategory} (φ : m ⟶ n)
    (F : SheafOfModules.{w} (ringSheaf K)) :
    ((stageMap K φ).moduleAdjunction.homEquiv
        ((moduleComponent K m).obj F) ((moduleComponent K n).obj F))
      (moduleTransition K φ F) =
    moduleTransitionDirect K φ F :=
  Equiv.apply_symm_apply _ _

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full underlying comparison for the module transition. The change-of-rings
units cancel through the scalar adjunction, and the geometric adjunction leaves
exactly the restriction map induced by `ιNatTrans`. -/
theorem moduleTransition_underlying {m n : SimplexCategory} (φ : m ⟶ n)
    (F : SheafOfModules.{w} (ringSheaf K)) :
    let H := (Sheaf.InternalModule.ToInternal.underlying (ringSheaf K)).obj F
    let u := (overMap (K.map φ.op)).sheafPushforwardContinuous (Type w)
      (overTopology X.siteTopology (K.obj (op n)))
      (overTopology X.siteTopology (K.obj (op m)))
    u.map (moduleComponentUnderlyingIso K F m).inv ≫
      (modulePullbackUnderlyingIso K φ ((moduleComponent K m).obj F)).inv ≫
      (Sheaf.InternalModule.ToInternal.underlying
        (AtSR.ringSheaf (K.obj (op n)))).map (moduleTransition K φ F) ≫
      (moduleComponentUnderlyingIso K F n).hom =
      (typeComponentCompIso K φ).hom.app H ≫ typeTransition K φ H := by
  dsimp only
  let f := stageMap K φ
  let M := (moduleComponent K m).obj F
  let N := (moduleComponent K n).obj F
  let H := (Sheaf.InternalModule.ToInternal.underlying (ringSheaf K)).obj F
  let Um := Sheaf.InternalModule.ToInternal.underlying (AtSR.ringSheaf (K.obj (op m)))
  let Un := Sheaf.InternalModule.ToInternal.underlying (AtSR.ringSheaf (K.obj (op n)))
  let u := (overMap (K.map φ.op)).sheafPushforwardContinuous (Type w)
    (overTopology X.siteTopology (K.obj (op n)))
    (overTopology X.siteTopology (K.obj (op m)))
  let c := stageMap_cocontinuousContinuousIso K φ
  let Cₘ := moduleComponentUnderlyingIso K F m
  let Cₙ := moduleComponentUnderlyingIso K F n
  let B := modulePullbackUnderlyingIso K φ M
  let d := Um.map (moduleTransitionDirect K φ F) ≫
    (ToposHom.ModulePushforward.forgetIso f).hom.app N
  have hp : B.inv ≫ Un.map (moduleTransition K φ F) =
      c.inv.app (Um.obj M) ≫ (f.toTopos.adjunction.homEquiv _ _).symm d := by
    have h := moduleTransition_underlying_mate K φ F
    convert (congrArg
        (fun a ↦ (stageMap_cocontinuousContinuousIso K φ).inv.app (Um.obj M) ≫
          ((f.toTopos.moduleInverseImageForgetIso
            (AtSR.ringSheaf (K.obj (op m)))).app M).inv ≫ a) h) using 1 <;>
      simp [B, modulePullbackUnderlyingIso, c, f, M, N, Um, Un, d,
        Category.assoc] <;> rfl
  have hd : Cₘ.inv ≫ d =
      typeTransitionDirect K φ H ≫ f.toTopos.pushforward.map Cₙ.inv := by
    let A := Sheaf.InternalModule.ToInternal.underlying
      ((stageIncl K m).toTopos.ringInverseImage.obj (ringSheaf K))
    let η := (SheafOfModules.ChangeOfRings.extendRestrictAdjunction
      (stageIncl K m).structureMap).unit.app ((moduleInverseImageComponent K m).obj F)
    calc
      Cₘ.inv ≫ d = (moduleInverseImage_underlyingIso K F m).inv ≫
          (A.map η ≫ Um.map (moduleTransitionDirect K φ F)) ≫
          (ToposHom.ModulePushforward.forgetIso f).hom.app N := by
        simp [Cₘ, d, moduleComponentUnderlyingIso, A, η, Category.assoc]
        rfl
      _ = (moduleInverseImage_underlyingIso K F m).inv ≫
          moduleTransitionDirect_underlying K φ F ≫
          (ToposHom.ModulePushforward.forgetIso f).hom.app N := by
        rw [moduleTransitionDirect_unit_underlying]
      _ = _ := by
        simp [moduleTransitionDirect_underlying, restrictScalars_underlyingIso,
          Cₙ, moduleComponentUnderlyingIso, f, N, H, Category.assoc]
        erw [Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]
        rfl
  calc
    _ = u.map Cₘ.inv ≫ c.inv.app (Um.obj M) ≫
        (f.toTopos.adjunction.homEquiv _ _).symm d ≫ Cₙ.hom := by
      simpa only [Category.assoc] using
        congrArg (fun a ↦ u.map Cₘ.inv ≫ a ≫ Cₙ.hom) hp
    _ = c.inv.app ((typeComponent K m).obj H) ≫
        f.toTopos.inverseImage.map Cₘ.inv ≫
        (f.toTopos.adjunction.homEquiv _ _).symm d ≫ Cₙ.hom := by
      convert (congrArg
        (fun a ↦ a ≫ (f.toTopos.adjunction.homEquiv _ _).symm d ≫ Cₙ.hom)
        (c.inv.naturality Cₘ.inv)) using 1 <;>
        simp only [Category.assoc] <;> rfl
    _ = c.inv.app ((typeComponent K m).obj H) ≫
        (f.toTopos.adjunction.homEquiv _ _).symm (Cₘ.inv ≫ d) ≫ Cₙ.hom := by
      simpa only [Category.assoc] using
        congrArg (fun a ↦ c.inv.app ((typeComponent K m).obj H) ≫ a ≫ Cₙ.hom)
          (f.toTopos.adjunction.homEquiv_naturality_left_symm Cₘ.inv d).symm
    _ = c.inv.app ((typeComponent K m).obj H) ≫
        (f.toTopos.adjunction.homEquiv _ _).symm
          (typeTransitionDirect K φ H ≫ f.toTopos.pushforward.map Cₙ.inv) ≫
        Cₙ.hom := by
      erw [hd]
      rfl
    _ = c.inv.app ((typeComponent K m).obj H) ≫
        (c.hom.app ((typeComponent K m).obj H) ≫
          (typeComponentCompIso K φ).hom.app H ≫ typeTransition K φ H) ≫
        Cₙ.inv ≫ Cₙ.hom := by
      rw [Adjunction.homEquiv_naturality_right_symm]
      change _ ≫ (_ ≫ Cₙ.inv) ≫ Cₙ.hom = _
      rw [show (f.toTopos.adjunction.homEquiv _ _).symm
          (typeTransitionDirect K φ H) = _ from Equiv.symm_apply_apply _ _]
      simp only [Category.assoc]
      rfl
    _ = _ := by
      simp [Category.assoc]
      rfl

/-- After forgetting to presheaves, the transported module comparison is the
specified Grothendieck restriction transition. No cartesianness is needed. -/
theorem moduleTransition_underlying_transitionDirect
    {m n : SimplexCategory} (φ : m ⟶ n)
    (F : SheafOfModules.{w} (ringSheaf K)) :
    let u := (overMap (K.map φ.op)).sheafPushforwardContinuous (Type w)
      (overTopology X.siteTopology (K.obj (op n)))
      (overTopology X.siteTopology (K.obj (op m)))
    (sheafToPresheaf (overTopology X.siteTopology (K.obj (op n))) (Type w)).map
      (u.map (moduleComponentUnderlyingIso K F m).inv ≫
        (modulePullbackUnderlyingIso K φ ((moduleComponent K m).obj F)).inv ≫
        (Sheaf.InternalModule.ToInternal.underlying
          (AtSR.ringSheaf (K.obj (op n)))).map (moduleTransition K φ F) ≫
        (moduleComponentUnderlyingIso K F n).hom) =
      Grothendieck.Sheaf.transitionDirect (overSiteDiagram K)
        (overSitePrecoverage X.siteTopology K) (Type w) φ
          ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K)).obj F) := by
  dsimp only
  rw [moduleTransition_underlying]
  rfl

/-- An `O`-module on `((C / K)_total, O)` is cartesian when the simplex-operator comparison
`F(φ) : f_φ^* F_m ⟶ F_n` is an isomorphism for every simplex operator `φ`. -/
class IsCartesian (F : SheafOfModules.{w} (ringSheaf K)) : Prop where
  /-- Every simplex-operator comparison `F(φ)` is an isomorphism. -/
  isIso_transition : ∀ {m n : SimplexCategory} (φ : m ⟶ n),
    IsIso (moduleTransition K φ F)

/-- Cartesianness of an `O`-module is equivalent to every simplex-operator comparison
`F(φ)` being an isomorphism. -/
theorem isCartesian_iff (F : SheafOfModules.{w} (ringSheaf K)) :
    IsCartesian K F ↔
      ∀ {m n : SimplexCategory} (φ : m ⟶ n), IsIso (moduleTransition K φ F) :=
  ⟨fun h ↦ h.isIso_transition, fun h ↦ ⟨h⟩⟩

/-- Cartesianness of an `O`-module is equivalent to cartesianness of its underlying
type-valued sheaf on `(C / K)_total`. -/
theorem isCartesian_iff_underlying (F : SheafOfModules.{w} (ringSheaf K)) :
    IsCartesian K F ↔
      Grothendieck.Sheaf.IsCartesian (overSiteDiagram K)
        (overSitePrecoverage X.siteTopology K) (Type w)
        ((Sheaf.InternalModule.ToInternal.underlying (ringSheaf K)).obj F) :=
  sorry

/-- An `O`-module whose every simplex-operator comparison `F(φ)` is an isomorphism is
cartesian. -/
instance instIsCartesian_of_isIso (F : SheafOfModules.{w} (ringSheaf K))
    [h : ∀ {m n : SimplexCategory} (φ : m ⟶ n), IsIso (moduleTransition K φ F)] :
    IsCartesian K F where
  isIso_transition := h

/-- Every simplex-operator module comparison of a cartesian `O`-module is an isomorphism. -/
instance instIsIso_moduleTransition (F : SheafOfModules.{w} (ringSheaf K))
    [IsCartesian K F] {m n : SimplexCategory} (φ : m ⟶ n) :
    IsIso (moduleTransition K φ F) :=
  IsCartesian.isIso_transition φ

/-- The isomorphism `F(φ) : f_φ^* F_m ≅ F_n` attached to a cartesian `O`-module. -/
def transitionIso (F : SheafOfModules.{w} (ringSheaf K)) [IsCartesian K F]
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (stageMap K φ).modulePullback.obj ((moduleComponent K m).obj F) ≅
      (moduleComponent K n).obj F :=
  asIso (moduleTransition K φ F)

/-- The forward map of `transitionIso` is `moduleTransition`. -/
theorem transitionIso_hom (F : SheafOfModules.{w} (ringSheaf K)) [IsCartesian K F]
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (transitionIso K F φ).hom = moduleTransition K φ F :=
  rfl

/-- The object property of being a cartesian `O`-module on `((C / K)_total, O)`. -/
abbrev cartesianProperty : ObjectProperty (SheafOfModules.{w} (ringSheaf K)) :=
  fun F ↦ IsCartesian K F

/-- The category of cartesian `O`-modules on `((C / K)_total, O)`. -/
abbrev Cartesian := (cartesianProperty K).FullSubcategory

/-- The underlying module of an object of `Cartesian` is cartesian. -/
theorem cartesian_isCartesian (F : Cartesian K) : IsCartesian K F.obj :=
  F.property

/-- Inverse image `a^* F` of an `O_C`-module is a cartesian `O`-module. -/
instance modulePullback_isCartesian (F : SheafOfModules.{w} X.structureSheaf) :
    IsCartesian K ((modulePullback K).obj F) :=
  sorry

end RingedSite.Localization.AtSimplicialSR
