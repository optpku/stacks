module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientLift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.KFlat
public import Mathlib.CategoryTheory.Localization.Opposite
public import ReasLib.CategoryTheory.Functor.Derived.Deformation
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Right
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy

/-! # Derived module functors with lifted coefficients -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

universe u

namespace RingedSite.Hom.DerivedExistence

/-- Pin the actual coefficient lift to `ULift.{u + 1}`, including its section maps.
The displayed presheaf fixes the lift universe before the sheaf law is elaborated. -/
private def coefficientSheaf (X : RingedSite.{u + 1, u + 1, u}) :
    Sheaf X.siteTopology RingCat.{u + 1} :=
  ⟨X.structureSheaf.obj ⋙ SheafOfModules.UniverseLift.ringFunctor.{u},
    (SheafOfModules.CoefficientLift.ring X.structureSheaf).property⟩

/-- The coefficient equivalence at the specified successor universe.  Its target pins the
actual lifted rings, rather than asking universe inference to solve only a `max` constraint. -/
private def coefficientEquivalence (X : RingedSite.{u + 1, u + 1, u}) :
    ModuleCat.{u + 1} X ≌ SheafOfModules.{u + 1} (coefficientSheaf X) :=
  SheafOfModules.CoefficientLift.equivalence X.structureSheaf

/-- Lifting coefficients without changing module sections is additive. -/
private instance coefficientForwardAdditive (X : RingedSite.{u + 1, u + 1, u}) :
    (coefficientEquivalence X).functor.Additive where
  map_add := by intros; ext V m; rfl

/-- Lowering coefficients without changing module sections is additive. -/
private instance coefficientInverseAdditive (X : RingedSite.{u + 1, u + 1, u}) :
    (coefficientEquivalence X).inverse.Additive where
  map_add := by intros; ext V m; rfl

/-- The original site equipped with its lifted coefficient rings. -/
private def liftedSite (X : RingedSite.{u + 1, u + 1, u}) :
    RingedSite.{u + 1, u + 1, u + 1} :=
  RingedSite.ofRingSheaf X.siteTopology
    (coefficientSheaf X)

/-- The same underlying site map with its ring maps lifted coefficientwise. -/
private def liftedHom {X Y : RingedSite.{u + 1, u + 1, u}} (f : Hom X Y) :
    Hom (liftedSite X) (liftedSite Y) where
  base := f.base
  isMorphismOfSites := f.isMorphismOfSites
  structureSheafMap := ⟨Functor.whiskerRight f.structureSheafMap.hom
    SheafOfModules.UniverseLift.ringFunctor⟩

/-- Coefficient lifting commutes with the actual module direct image through identity functions. -/
private def pushforwardCoefficientIso {X Y : RingedSite.{u + 1, u + 1, u}}
    (f : Hom X Y) :
    (coefficientEquivalence X).functor ⋙
        (liftedHom f).modulePushforward.{u + 1} ≅
      f.modulePushforward.{u + 1} ⋙
        (coefficientEquivalence Y).functor :=
  NatIso.ofComponents (fun M ↦
    let P := ((coefficientEquivalence X).functor ⋙
      (liftedHom f).modulePushforward.{u + 1}).obj M
    let Q := (f.modulePushforward.{u + 1} ⋙
      (coefficientEquivalence Y).functor).obj M
    (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun V ↦
        { hom := ModuleCat.ofHom (X := P.val.obj V) (Y := Q.val.obj V)
            { toFun := fun m ↦ m
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          inv := ModuleCat.ofHom (X := Q.val.obj V) (Y := P.val.obj V)
            { toFun := fun m ↦ m
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          hom_inv_id := by ext m; rfl
          inv_hom_id := by ext m; rfl }) (fun {_ _} g ↦ by ext m; rfl)))
    (fun g ↦ by ext V m; rfl)

/-- Equal-universe module direct image has its concrete presheaf-and-sheafification adjoint. -/
private theorem liftedRightAdjoint {X Y : RingedSite.{u + 1, u + 1, u}}
    (f : Hom X Y) [HasWeakSheafify X.siteTopology AddCommGrpCat.{u + 1}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] :
    ((liftedHom f).modulePushforward.{u + 1}).IsRightAdjoint := by
  dsimp [modulePushforward]
  infer_instance

/- The coefficient-lifted site has a concrete site-sized right-adjoint witness.  Transporting
   that witness back along the actual coefficient equivalences gives the ordinary pushforward
   certificate at the original coefficients; callers of the source-facing derived API therefore
   do not have to provide an unrelated `IsRightAdjoint` instance by hand. -/
noncomputable instance modulePushforwardIsRightAdjoint
    {X Y : RingedSite.{u + 1, u + 1, u}} (f : Hom X Y)
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{u + 1}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] :
    (f.modulePushforward.{u + 1}).IsRightAdjoint := by
  letI : ((liftedHom f).modulePushforward.{u + 1}).IsRightAdjoint :=
    liftedRightAdjoint f
  letI : ((coefficientEquivalence X).functor ⋙
      (liftedHom f).modulePushforward.{u + 1}).IsRightAdjoint :=
    ((modulePullbackPushforwardAdjunction.{u + 1} (liftedHom f)).comp
      (coefficientEquivalence X).symm.toAdjunction).isRightAdjoint
  letI : (f.modulePushforward.{u + 1} ⋙
      (coefficientEquivalence Y).functor).IsRightAdjoint := by
    exact Functor.isRightAdjoint_of_iso (pushforwardCoefficientIso f)
  exact (Functor.isRightAdjoint_comp_iff_left _
    (coefficientEquivalence Y).functor).mp inferInstance

/-- Lowering coefficients commutes with module direct image by identity section maps. -/
private def pushforwardInverseIso {X Y : RingedSite.{u + 1, u + 1, u}}
    (f : Hom X Y) :
    (coefficientEquivalence X).inverse ⋙
        f.modulePushforward.{u + 1} ≅
      (liftedHom f).modulePushforward.{u + 1} ⋙
        (coefficientEquivalence Y).inverse :=
  NatIso.ofComponents (fun M ↦
    let P := ((coefficientEquivalence X).inverse ⋙
      f.modulePushforward.{u + 1}).obj M
    let Q := ((liftedHom f).modulePushforward.{u + 1} ⋙
      (coefficientEquivalence Y).inverse).obj M
    (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun V ↦
        { hom := ModuleCat.ofHom (X := P.val.obj V) (Y := Q.val.obj V)
            { toFun := fun m ↦ m
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          inv := ModuleCat.ofHom (X := Q.val.obj V) (Y := P.val.obj V)
            { toFun := fun m ↦ m
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          hom_inv_id := by ext m; rfl
          inv_hom_id := by ext m; rfl }) (fun {_ _} g ↦ by ext m; rfl)))
    (fun g ↦ by ext V m; rfl)

/-- The actual adjunction comparisons identify coefficient transport of module inverse image. -/
private def pullbackCoefficientIso {X Y : RingedSite.{u + 1, u + 1, u}}
    (f : Hom X Y) [(f.modulePushforward.{u + 1}).IsRightAdjoint]
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{u + 1}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] :
    f.modulePullback.{u + 1} ⋙
        (coefficientEquivalence X).functor ≅
      (coefficientEquivalence Y).functor ⋙
        (@modulePullback.{u + 1} _ _ (liftedHom f) (liftedRightAdjoint f)) :=
  Adjunction.leftAdjointUniq
    (((modulePullbackPushforwardAdjunction.{u + 1} f).comp
      (coefficientEquivalence X).toAdjunction).ofNatIsoRight
        (pushforwardInverseIso f))
    ((coefficientEquivalence Y).toAdjunction.comp
      (@modulePullbackPushforwardAdjunction.{u + 1} _ _ (liftedHom f)
        (liftedRightAdjoint f)))

/-- Coefficient transport applied degreewise is an equivalence of the original cochain categories. -/
private def coefficientComplex (X : RingedSite.{u + 1, u + 1, u}) :=
  (coefficientEquivalence X).mapHomologicalComplex
    (ComplexShape.up ℤ)

/-- The displayed equal-universe cell model transported back to the original coefficients. -/
private def replacement (X : RingedSite.{u + 1, u + 1, u})
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{u + 1}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] :
    CochainComplex (ModuleCat.{u + 1} X) ℤ ⥤ CochainComplex (ModuleCat.{u + 1} X) ℤ :=
  (coefficientComplex X).functor ⋙ SheafOfModules.CellReplacement.functor ⋙
    (coefficientComplex X).inverse

/-- The transported augmentation is the actual cell augmentation followed by coefficient lowering. -/
private def augmentation (X : RingedSite.{u + 1, u + 1, u})
    [HasWeakSheafify X.siteTopology AddCommGrpCat.{u + 1}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] :
    replacement X ⟶ 𝟭 (CochainComplex (ModuleCat.{u + 1} X) ℤ) :=
  Functor.whiskerLeft (coefficientComplex X).functor
    (Functor.whiskerRight SheafOfModules.CellReplacement.augmentationNatTrans
      (coefficientComplex X).inverse) ≫
    (coefficientComplex X).unitIso.inv

/-- The transported cell augmentation remains a quasi-isomorphism. -/
private theorem augmentation_quasiIso (X : RingedSite.{u + 1, u + 1, u})
    [HasSheafify X.siteTopology AddCommGrpCat.{u + 1}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (K : CochainComplex (ModuleCat.{u + 1} X) ℤ) :
    QuasiIso ((augmentation X).app K) := by
  -- Local instance justification (proof-local temporary data): use the displayed cell augmentation law for this particular complex when mapping it through the equivalence.
  letI hc := SheafOfModules.CellReplacement.augmentation_quasiIso
    ((coefficientComplex X).functor.obj K)
  -- Local instance justification (proof-local temporary data): compose this mapped augmentation with the equivalence unit at the same complex.
  letI hm : QuasiIso ((coefficientComplex X).inverse.map
      (SheafOfModules.CellReplacement.augmentation
        ((coefficientComplex X).functor.obj K))) := by
    change QuasiIso (((coefficientEquivalence X).inverse.mapHomologicalComplex
      (ComplexShape.up ℤ)).map _)
    exact HomologicalComplex.quasiIso_map_of_preservesHomology _
      (coefficientEquivalence X).inverse
  change QuasiIso (((coefficientComplex X).inverse.map
    (SheafOfModules.CellReplacement.augmentation ((coefficientComplex X).functor.obj K))) ≫
      (coefficientComplex X).unitIso.inv.app K)
  exact quasiIso_comp _ _

/-- The lifted section rings retain the original multiplicative commutativity. -/
private def liftedCommSheaf (X : RingedSite.{u + 1, u + 1, u})
    (hX : ∀ V (x y : X.structureSheaf.obj.obj V), x * y = y * x) :
    Sheaf X.siteTopology CommRingCat.{u + 1} :=
  ⟨SheafOfModules.TensorScalarExtension.commView
    (coefficientSheaf X).obj
    (fun V x y ↦ congrArg ULift.up (hX V x.down y.down)), by
      apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      exact (coefficientSheaf X).property⟩

/-- The coefficient-lifted complex viewed over the commutative coefficient sheaf. -/
private abbrev commComplex (X : RingedSite.{u + 1, u + 1, u})
    (hX : ∀ V (x y : X.structureSheaf.obj.obj V), x * y = y * x)
    (K : CochainComplex (ModuleCat.{u + 1} X) ℤ) :
    CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory
      X.siteTopology (liftedCommSheaf X hX)) ℤ :=
  (coefficientComplex X).functor.obj K

/-- Good complexes are K-flat with flat terms after the unchanged-carrier coefficient transport. -/
private def good (X : RingedSite.{u + 1, u + 1, u})
    (hX : ∀ V (x y : X.structureSheaf.obj.obj V), x * y = y * x)
    (K : CochainComplex (ModuleCat.{u + 1} X) ℤ) : Prop :=
  (commComplex X hX K).IsKFlat ∧
    HomologicalComplex.IsTermwiseFlat (commComplex X hX K)

/-- Every transported replacement is good by the actual coefficient-equivalence counit. -/
private theorem replacement_good (X : RingedSite.{u + 1, u + 1, u})
    (hX : ∀ V (x y : X.structureSheaf.obj.obj V), x * y = y * x)
    [HasSheafify X.siteTopology AddCommGrpCat.{u + 1}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (K : CochainComplex (ModuleCat.{u + 1} X) ℤ) :
    good X hX ((replacement X).obj K) := by
  let e := (coefficientComplex X).counitIso.app
    (SheafOfModules.CellReplacement.model ((coefficientComplex X).functor.obj K))
  refine ⟨HomologicalComplex.IsKFlat.of_iso ?_ e.symm,
    HomologicalComplex.IsTermwiseFlat.of_iso ?_ e.symm⟩
  · exact SheafOfModules.RingedSite.CellReplacement.model_isKFlat
      (O := liftedCommSheaf X hX) (commComplex X hX K)
  · exact SheafOfModules.RingedSite.CellReplacement.model_termwiseFlat
      (O := liftedCommSheaf X hX) (commComplex X hX K)

/-- Pullback inverts quasi-isomorphisms between the displayed coefficient-transported good complexes. -/
private theorem map_good_quasiIso {X Y : RingedSite.{u + 1, u + 1, u}}
    (f : Hom X Y) [(f.modulePushforward.{u + 1}).IsRightAdjoint]
    (hX : ∀ V (x y : X.structureSheaf.obj.obj V), x * y = y * x)
    (hY : ∀ V (x y : Y.structureSheaf.obj.obj V), x * y = y * x)
    [HasSheafify X.siteTopology AddCommGrpCat.{u + 1}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify Y.siteTopology AddCommGrpCat.{u + 1}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {K L : CochainComplex (ModuleCat.{u + 1} Y) ℤ}
    (hK : good Y hY K) (hL : good Y hY L) (α : K ⟶ L) (hα : QuasiIso α) :
    QuasiIso ((modulePullbackComplex.{u + 1} f).map α) := by
  let fl : Hom (ofCommRingSheaf X.siteTopology (liftedCommSheaf X hX))
      (ofCommRingSheaf Y.siteTopology (liftedCommSheaf Y hY)) := liftedHom f
  have hα' : QuasiIso ((coefficientComplex Y).functor.map α) :=
    by
      -- Local instance justification (proof-local temporary data): the supplied input quasi-isomorphism is transported through this coefficient equivalence alone.
      letI := hα
      exact HomologicalComplex.quasiIso_map_of_preservesHomology α
        (coefficientEquivalence Y).functor
  -- Local instance justification (proof-local temporary data): the explicitly lifted map needs its completed adjoint certificate for the K-flat pullback comparison.
  letI : (fl.modulePushforward.{u + 1}).IsRightAdjoint := liftedRightAdjoint f
  have high : QuasiIso ((modulePullbackComplex.{u + 1} fl).map
      ((coefficientComplex Y).functor.map α)) :=
    modulePullbackComplex.map_quasiIso fl hK.1 hK.2 hL.1 hL.2 _ hα'
  let e := NatIso.mapHomologicalComplex (pullbackCoefficientIso f) (ComplexShape.up ℤ)
  have low : QuasiIso ((coefficientComplex X).functor.map
      ((modulePullbackComplex.{u + 1} f).map α)) :=
    (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (e.app K) (e.app L) (e.hom.naturality α).symm)).mpr high
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (coefficientEquivalence X).functor).mp low

/-- Naturality of the actual augmentation carries quasi-isomorphisms to replacement maps. -/
private theorem replacement_map_quasiIso (Y : RingedSite.{u + 1, u + 1, u})
    [HasSheafify Y.siteTopology AddCommGrpCat.{u + 1}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {K L : CochainComplex (ModuleCat.{u + 1} Y) ℤ} (α : K ⟶ L) (hα : QuasiIso α) :
    QuasiIso ((replacement Y).map α) := by
  -- Local instance justification (proof-local temporary data): the three specified quasi-isomorphisms are used only in this augmentation naturality square.
  letI := hα
  -- Local instance justification (proof-local temporary data): cancel the displayed source augmentation in this single naturality square.
  letI := augmentation_quasiIso Y K
  -- Local instance justification (proof-local temporary data): cancel the displayed target augmentation in this single naturality square.
  letI := augmentation_quasiIso Y L
  apply (quasiIso_iff_comp_right ((replacement Y).map α) ((augmentation Y).app L)).mp
  rw [(augmentation Y).naturality α]
  change QuasiIso ((augmentation Y).app K ≫ α)
  exact quasiIso_comp _ _

section PullbackModel

variable {X Y : RingedSite.{u + 1, u + 1, u}} (f : Hom X Y)
  [(f.modulePushforward.{u + 1}).IsRightAdjoint]
  (hX : ∀ V (x y : X.structureSheaf.obj.obj V), x * y = y * x)
  (hY : ∀ V (x y : Y.structureSheaf.obj.obj V), x * y = y * x)
  [HasSheafify X.siteTopology AddCommGrpCat.{u + 1}]
  [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify Y.siteTopology AddCommGrpCat.{u + 1}]
  [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

include hX hY

/-- Pullback on the displayed replacements inverts the original quasi-isomorphisms. -/
private theorem replacementPullback_inverts :
    (HomologicalComplex.quasiIso (ModuleCat.{u + 1} Y) (ComplexShape.up ℤ)).IsInvertedBy
      (replacement Y ⋙ HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙
        modulePullbackToDerived.{u + 1} f) := by
  intro K L α hα
  apply (NatIso.isIso_map_iff
    (Functor.isoWhiskerLeft (replacement Y)
      (Functor.Homotopy.cochainIso (f.modulePullback.{u + 1}))) α).mpr
  have hp := map_good_quasiIso f hX hY
    (replacement_good Y hY K) (replacement_good Y hY L)
    ((replacement Y).map α) (replacement_map_quasiIso Y α hα)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hp

/-- The same augmentation is acyclic when its input is already a replacement. -/
private theorem pullback_augmentation_isIso (K : CochainComplex (ModuleCat.{u + 1} Y) ℤ) :
    IsIso ((HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙
      modulePullbackToDerived.{u + 1} f).map ((augmentation Y).app ((replacement Y).obj K))) := by
  apply (NatIso.isIso_map_iff (Functor.Homotopy.cochainIso (f.modulePullback.{u + 1})) _).mpr
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (map_good_quasiIso f hX hY
      (replacement_good Y hY ((replacement Y).obj K)) (replacement_good Y hY K)
      _ (augmentation_quasiIso Y ((replacement Y).obj K)))

/-- Localization of the actual replaced pullback cochain functor. -/
private def pullbackFunctor : ModuleDerived.{u + 1} Y ⥤ ModuleDerived.{u + 1} X :=
  Localization.lift (replacement Y ⋙ HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙
    modulePullbackToDerived.{u + 1} f) (replacementPullback_inverts f hX hY)
      (DerivedCategory.Q (C := ModuleCat.{u + 1} Y))

/-- The localization comparison computes derived pullback on the displayed replacements. -/
private def pullbackComputation :
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ moduleLocalization.{u + 1} Y) ⋙
        pullbackFunctor f hX hY ≅
      replacement Y ⋙ (HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙
        modulePullbackToDerived.{u + 1} f) :=
  Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso _) (pullbackFunctor f hX hY) ≪≫
    Localization.fac _ (replacementPullback_inverts f hX hY) _

/-- The localization model retains the transported cell functor, its augmentation and its
specified universal extension maps. -/
private def pullbackModel :
    Functor.LeftDerived.Model (modulePullbackToDerived.{u + 1} f)
      (moduleLocalization.{u + 1} Y) (ModuleQis.{u + 1} Y) := by
  let q := HomotopyCategory.quotient (ModuleCat.{u + 1} Y) (ComplexShape.up ℤ)
  let L := moduleLocalization.{u + 1} Y
  let U := HomologicalComplex.quasiIso (ModuleCat.{u + 1} Y) (ComplexShape.up ℤ)
  -- Local instance justification (defeq pin): the composite quotient uses the same standard localization as the displayed compatibility derived category.
  letI : (q ⋙ L).IsLocalization U :=
    Functor.IsLocalization.of_iso _ (DerivedCategory.quotientCompQhIso _).symm
  exact Functor.LeftDerived.Deformation.modelOnLocalizedSource q
    (HomologicalComplex.homotopyEquivalences _ _) L _ U
    (replacement Y) (augmentation Y) (augmentation_quasiIso Y)
    (modulePullbackToDerived.{u + 1} f) (pullbackFunctor f hX hY) (pullbackComputation f hX hY)
    (pullback_augmentation_isIso f hX hY)

/-- Precomposition of the descended counit recovers the specified augmentation comparison. -/
private theorem pullbackCounit_cochains :
    (Functor.associator (HomotopyCategory.quotient _ (ComplexShape.up ℤ))
      (moduleLocalization.{u + 1} Y) (pullbackFunctor f hX hY)).hom ≫
        Functor.whiskerLeft (HomotopyCategory.quotient _ (ComplexShape.up ℤ))
          (pullbackModel f hX hY).counit =
      Functor.LeftDerived.Deformation.counit
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ moduleLocalization.{u + 1} Y)
        (replacement Y) (augmentation Y)
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ modulePullbackToDerived.{u + 1} f)
        (pullbackFunctor f hX hY) (pullbackComputation f hX hY) := by
  ext K
  simp [pullbackModel, Functor.LeftDerived.Deformation.modelOnLocalizedSource,
    Localization.liftNatTrans_app]

/-- For the displayed commutative cell model, unbounded derived inverse image exists, with
universal maps supplied by the cell replacement and its unchanged-carrier coefficient transport.
This theorem retains the commutativity assumptions of that model; it is not the general 07A6
adjunction theorem. The ordinary right-adjoint parameter is inferred by the transport above. -/
theorem hasPullback :
    (modulePullbackToDerived.{u + 1} f).HasLeftDerivedFunctor (ModuleQis.{u + 1} Y) := by
  let M := pullbackModel f hX hY
  -- Local instance justification (proof-local temporary data): this existence certificate records the already constructed model's actual terminal-extension witness.
  letI := M.isLeftDerived
  exact Functor.HasLeftDerivedFunctor.mk' (LF := M.functor) (α := M.counit)

/-- The same transported cell replacements give source-defined left-derived values, retaining
essential constancy of the denominator diagrams. This is stronger than the Kan existence
certificate `hasPullback`, under exactly the same commutative-model assumptions. -/
theorem hasPullbackEverywhereDefined :
    Functor.LeftDerived.EverywhereDefined (modulePullbackToDerived.{u + 1} f)
      (ModuleQis.{u + 1} Y) := by
  let q := HomotopyCategory.quotient (ModuleCat.{u + 1} Y) (ComplexShape.up ℤ)
  apply Functor.LeftDerived.EverywhereDefined.of_subset
    (modulePullbackToDerived.{u + 1} f) (ModuleQis.{u + 1} Y)
    (fun K ↦ good Y hY K.as)
  · intro K
    refine ⟨q.obj ((replacement Y).obj K.as), q.map ((augmentation Y).app K.as),
      replacement_good Y hY K.as, ?_⟩
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (augmentation_quasiIso Y K.as)
  · intro K L α hK hL hα
    have hα' : QuasiIso α.out := by
      apply (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mp
      simpa only [HomotopyCategory.quotient_map_out] using hα
    have hp := map_good_quasiIso f hX hY hK hL α.out hα'
    have hi : IsIso ((q ⋙ modulePullbackToDerived.{u + 1} f).map α.out) := by
      apply (NatIso.isIso_map_iff
        (Functor.Homotopy.cochainIso (f.modulePullback.{u + 1})) α.out).mpr
      exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hp
    simpa only [Functor.comp_map, q, HomotopyCategory.quotient_map_out] using hi

universe h vH

/-- Postcomposition retains the actual augmentation-based terminal-extension maps. -/
private theorem pullbackModel_postcompose {H : Type h} [Category.{vH} H]
    (G : ModuleDerived.{u + 1} X ⥤ H) :
    ((pullbackModel f hX hY).functor ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator (moduleLocalization.{u + 1} Y)
        (pullbackModel f hX hY).functor G).inv ≫
          Functor.whiskerRight (pullbackModel f hX hY).counit G) (ModuleQis.{u + 1} Y) := by
  let q := HomotopyCategory.quotient (ModuleCat.{u + 1} Y) (ComplexShape.up ℤ)
  let L := moduleLocalization.{u + 1} Y
  let U := HomologicalComplex.quasiIso (ModuleCat.{u + 1} Y) (ComplexShape.up ℤ)
  let F := modulePullbackToDerived.{u + 1} f
  let T := (pullbackModel f hX hY).functor
  let ε := (Functor.associator L T G).inv ≫
    Functor.whiskerRight (pullbackModel f hX hY).counit G
  let e : (q ⋙ L) ⋙ (T ⋙ G) ≅ replacement Y ⋙ ((q ⋙ F) ⋙ G) :=
    (Functor.associator (q ⋙ L) T G).symm ≪≫
      Functor.isoWhiskerRight (pullbackComputation f hX hY) G ≪≫
      Functor.associator (replacement Y) (q ⋙ F) G
  -- Local instance justification (defeq pin): this is the composite standard localization already used by the original augmented replacement model.
  letI : (q ⋙ L).IsLocalization U :=
    Functor.IsLocalization.of_iso _ (DerivedCategory.quotientCompQhIso _).symm
  have hε : (Functor.associator q L (T ⋙ G)).hom ≫ Functor.whiskerLeft q ε =
      Functor.LeftDerived.Deformation.counit (q ⋙ L) (replacement Y) (augmentation Y)
        ((q ⋙ F) ⋙ G) (T ⋙ G) e := by
    ext K
    have h₀ := NatTrans.congr_app (pullbackCounit_cochains f hX hY) K
    change 𝟙 _ ≫ (𝟙 _ ≫ G.map ((pullbackModel f hX hY).counit.app (q.obj K))) =
      (𝟙 _ ≫ G.map ((pullbackComputation f hX hY).hom.app K) ≫ 𝟙 _) ≫
        G.map ((q ⋙ F).map ((augmentation Y).app K)) ≫ 𝟙 _
    have h₁ : (pullbackModel f hX hY).counit.app (q.obj K) =
        (pullbackComputation f hX hY).hom.app K ≫
          (q ⋙ F).map ((augmentation Y).app K) := by
      change 𝟙 _ ≫ (pullbackModel f hX hY).counit.app (q.obj K) =
        (pullbackComputation f hX hY).hom.app K ≫
          (q ⋙ F).map ((augmentation Y).app K) ≫ 𝟙 _ at h₀
      exact (Category.id_comp _).symm.trans (h₀.trans
        (congrArg (fun a ↦ (pullbackComputation f hX hY).hom.app K ≫ a)
          (Category.comp_id _)))
    calc
      _ = G.map ((pullbackModel f hX hY).counit.app (q.obj K)) :=
        (Category.id_comp _).trans (Category.id_comp _)
      _ = G.map ((pullbackComputation f hX hY).hom.app K) ≫
          G.map ((q ⋙ F).map ((augmentation Y).app K)) :=
        (congrArg (fun a ↦ G.map a) h₁).trans (G.map_comp _ _)
      _ = _ := by simp only [Category.id_comp, Category.comp_id]
  have hAug (K : CochainComplex (ModuleCat.{u + 1} Y) ℤ) :
      IsIso (((q ⋙ F) ⋙ G).map ((augmentation Y).app ((replacement Y).obj K))) := by
    -- Local instance justification (proof-local temporary data): the already specified acyclic augmentation is mapped through this particular postcomposition functor.
    letI := pullback_augmentation_isIso f hX hY K
    exact Functor.map_isIso G _
  let w := Functor.LeftDerived.Deformation.terminalWitness (q ⋙ L) U
    (replacement Y) (augmentation Y) (augmentation_quasiIso Y)
    ((q ⋙ F) ⋙ G) (T ⋙ G) e hAug
  exact ⟨⟨⟨Functor.LeftDerived.Deformation.terminalWitnessOfPrecomp q
    (HomologicalComplex.homotopyEquivalences _ _) L (F ⋙ G) (T ⋙ G) ε
      (hε.symm ▸ w)⟩⟩⟩

/-- The canonical total left-derived functor inherits the displayed absolute comparison. -/
private theorem pullback_postcompose {H : Type h} [Category.{vH} H]
    [Functor.HasLeftDerivedFunctor (modulePullbackToDerived.{u + 1} f) (ModuleQis.{u + 1} Y)]
    (G : ModuleDerived.{u + 1} X ⥤ H) :
    (modulePullbackDerived.{u + 1} f ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator (moduleLocalization.{u + 1} Y)
        (modulePullbackDerived.{u + 1} f) G).inv ≫
          Functor.whiskerRight ((modulePullbackToDerived.{u + 1} f).totalLeftDerivedCounit
            (moduleLocalization.{u + 1} Y) (ModuleQis.{u + 1} Y)) G)
      (ModuleQis.{u + 1} Y) := by
  let M := pullbackModel f hX hY
  -- Local instance justification (proof-local temporary data): compare the actual replacement model with the canonical total-derived model.
  letI := M.isLeftDerived
  let e := Functor.leftDerivedUnique (LF := M.functor)
    (LF' := modulePullbackDerived.{u + 1} f) (α := M.counit)
    (α'₂ := (modulePullbackToDerived.{u + 1} f).totalLeftDerivedCounit
      (moduleLocalization.{u + 1} Y) (ModuleQis.{u + 1} Y)) (W := ModuleQis.{u + 1} Y)
  apply (Functor.isLeftDerivedFunctor_iff_of_iso (LF := M.functor ⋙ G)
    (LF' := modulePullbackDerived.{u + 1} f ⋙ G)
    (W := ModuleQis.{u + 1} Y) (e := Functor.isoWhiskerRight e G)
    (α := (Functor.associator _ _ G).inv ≫ Functor.whiskerRight M.counit G)
    (α' := (Functor.associator _ _ G).inv ≫ Functor.whiskerRight
      ((modulePullbackToDerived.{u + 1} f).totalLeftDerivedCounit
        (moduleLocalization.{u + 1} Y) (ModuleQis.{u + 1} Y)) G)
    ?_).mp (pullbackModel_postcompose f hX hY G)
  ext K
  have h := NatTrans.congr_app (Functor.leftDerivedNatTrans_fac M.functor
    (modulePullbackDerived.{u + 1} f) M.counit
    ((modulePullbackToDerived.{u + 1} f).totalLeftDerivedCounit
      (moduleLocalization.{u + 1} Y) (ModuleQis.{u + 1} Y))
    (ModuleQis.{u + 1} Y) (𝟙 _)) K
  change G.map (e.hom.app ((moduleLocalization.{u + 1} Y).obj K)) ≫
    (𝟙 _ ≫ G.map _) = 𝟙 _ ≫ G.map _
  rw [Category.id_comp, Category.id_comp, ← G.map_comp]
  exact congrArg (fun a ↦ G.map a) (h.trans (Category.comp_id _))

end PullbackModel

/-- The canonical total derived module functors form an absolute-derived pair, using the
displayed coefficient-transported cell model and the actual K-injective replacement. -/
theorem hasPair {X Y : RingedSite.{u + 1, u + 1, u}} (f : Hom X Y)
    [(f.modulePushforward.{u + 1}).IsRightAdjoint]
    (hX : ∀ V (x y : X.structureSheaf.obj.obj V), x * y = y * x)
    (hY : ∀ V (x y : Y.structureSheaf.obj.obj V), x * y = y * x)
    [HasSheafify X.siteTopology AddCommGrpCat.{u + 1}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify Y.siteTopology AddCommGrpCat.{u + 1}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian.{u + 1} (ModuleCat.{u + 1} X)]
    [Functor.HasLeftDerivedFunctor (modulePullbackToDerived.{u + 1} f) (ModuleQis.{u + 1} Y)]
    [Functor.HasRightDerivedFunctor (modulePushforwardToDerived.{u + 1} f) (ModuleQis.{u + 1} X)] :
    DerivedAdjunction.HasPair.{u + 1} f where
  toIsLeftDerivedFunctor := pullback_postcompose f hX hY (modulePushforwardDerived.{u + 1} f)
  toIsRightDerivedFunctor := Functor.KInjectiveModel.Homotopy.postcompose (f.modulePushforward.{u + 1})
    (modulePushforwardDerived.{u + 1} f)
    ((modulePushforwardToDerived.{u + 1} f).totalRightDerivedUnit
      (moduleLocalization.{u + 1} X) (ModuleQis.{u + 1} X)) (modulePullbackDerived.{u + 1} f)

/-- K-injective replacements make module direct image source-defined everywhere. Unlike the
cell-model pullback theorem, this statement needs no commutativity of the coefficient rings. -/
theorem hasPushforwardEverywhereDefined
    {X Y : RingedSite.{u + 1, u + 1, u}} (f : Hom X Y)
    [IsGrothendieckAbelian.{u + 1} (ModuleCat.{u + 1} X)] :
    Functor.RightDerived.EverywhereDefined (modulePushforwardToDerived.{u + 1} f)
      (ModuleQis.{u + 1} X) := by
  let q := HomotopyCategory.quotient (ModuleCat.{u + 1} X) (ComplexShape.up ℤ)
  let R := CochainComplex.KInjectiveResolution.Construction.replacement.{u + 1}
    (ModuleCat.{u + 1} X)
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation.{u + 1}
    (ModuleCat.{u + 1} X)
  apply Functor.RightDerived.EverywhereDefined.of_subset
    (modulePushforwardToDerived.{u + 1} f) (ModuleQis.{u + 1} X)
    (fun K : ModuleHomotopy.{u + 1} X ↦ CochainComplex.IsKInjective K.as)
  · intro K
    refine ⟨q.obj (R.obj K.as), q.map (η.app K.as),
      CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ K.as, ?_⟩
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso _ K.as)
  · intro K L α hK hL hα
    letI := hK
    letI := hL
    have hα' : QuasiIso α.out := by
      apply (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mp
      simpa only [HomotopyCategory.quotient_map_out] using hα
    obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff α.out).mp hα'
    have hi : IsIso (q.map α.out) := by
      rw [← he]
      exact (HomotopyCategory.isoOfHomotopyEquiv e).isIso_hom
    haveI : IsIso α := by
      simpa only [q, HomotopyCategory.quotient_map_out] using hi
    exact Functor.map_isIso (modulePushforwardToDerived.{u + 1} f) α

end RingedSite.Hom.DerivedExistence

/-! ## General-ring coefficient-lift model

This variant has an independent section universe and no commutativity hypotheses.
The old successor-universe interfaces above retain their original signatures.
-/

universe uX vX uY vY w z

namespace RingedSite.Hom.DerivedExistence.GeneralCoefficient

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [UnivLE.{max uX vX, max w z}] [UnivLE.{max uY vY, max w z}]
variable [HasSheafify X.siteTopology AddCommGrpCat.{max w z}]
variable [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
variable [HasSheafify Y.siteTopology AddCommGrpCat.{max w z}]
variable [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
variable (f : Hom X Y) [(f.modulePushforward.{max w z}).IsRightAdjoint]

/-- Pullback on the fixed general-ring replacement inverts input quasi-isomorphisms. -/
theorem replacementPullback_inverts :
    (HomologicalComplex.quasiIso (ModuleCat.{max w z} Y) (ComplexShape.up ℤ)).IsInvertedBy
      (GeneralCoefficientResolution.replacement.{uY, vY, w, z} Y ⋙ HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙
        modulePullbackToDerived.{max w z} f) := by
  intro K L a ha
  apply (NatIso.isIso_map_iff
    (Functor.isoWhiskerLeft (GeneralCoefficientResolution.replacement.{uY, vY, w, z} Y)
      (Functor.Homotopy.cochainIso (f.modulePullback.{max w z}))) a).mpr
  have hp := modulePullbackComplex.map_relativeGood_quasiIso f
    (GeneralCoefficientResolution.replacement_good.{uY, vY, w, z} Y K) (GeneralCoefficientResolution.replacement_good.{uY, vY, w, z} Y L)
    ((GeneralCoefficientResolution.replacement.{uY, vY, w, z} Y).map a) (GeneralCoefficientResolution.map_quasiIso.{uY, vY, w, z} Y a ha)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hp

/-- This is the image of the fixed augmentation on a replacement, not a chosen denominator. -/
theorem pullback_augmentation_isIso (K : CochainComplex (ModuleCat.{max w z} Y) ℤ) :
    IsIso ((HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙
      modulePullbackToDerived.{max w z} f).map
        ((GeneralCoefficientResolution.augmentation.{uY, vY, w, z} Y).app ((GeneralCoefficientResolution.replacement.{uY, vY, w, z} Y).obj K))) := by
  apply (NatIso.isIso_map_iff
    (Functor.Homotopy.cochainIso (f.modulePullback.{max w z})) _).mpr
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (modulePullbackComplex.map_relativeGood_quasiIso f
      (GeneralCoefficientResolution.replacement_good.{uY, vY, w, z} Y ((GeneralCoefficientResolution.replacement.{uY, vY, w, z} Y).obj K)) (GeneralCoefficientResolution.replacement_good.{uY, vY, w, z} Y K)
      _ (GeneralCoefficientResolution.augmentation_quasiIso.{uY, vY, w, z} Y ((GeneralCoefficientResolution.replacement.{uY, vY, w, z} Y).obj K)))

/-- Localization of the actual replacement followed by actual module pullback. -/
def pullbackFunctor : ModuleDerived.{max w z} Y ⥤ ModuleDerived.{max w z} X :=
  Localization.lift (GeneralCoefficientResolution.replacement.{uY, vY, w, z} Y ⋙ HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙
    modulePullbackToDerived.{max w z} f) (replacementPullback_inverts.{uX, vX, uY, vY, w, z} f)
      (DerivedCategory.Q (C := ModuleCat.{max w z} Y))

/-- Native localization comparison with the specified replaced pullback. -/
def pullbackComputation :
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ moduleLocalization.{max w z} Y) ⋙
        pullbackFunctor.{uX, vX, uY, vY, w, z} f ≅
      GeneralCoefficientResolution.replacement.{uY, vY, w, z} Y ⋙ (HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙
        modulePullbackToDerived.{max w z} f) :=
  Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso _) (pullbackFunctor.{uX, vX, uY, vY, w, z} f) ≪≫
    Localization.fac _ (replacementPullback_inverts.{uX, vX, uY, vY, w, z} f) _

/-- A model with objects, maps and counit fixed by the coefficient-lift augmentation.
No `HasLeftDerivedFunctor` witness is used to obtain these data. The universal lift
only reverses the specified localized augmentation (the D1 unique-inverse debt). -/
def pullbackModel :
    Functor.LeftDerived.Model (modulePullbackToDerived.{max w z} f)
      (moduleLocalization.{max w z} Y) (ModuleQis.{max w z} Y) := by
  let q := HomotopyCategory.quotient (ModuleCat.{max w z} Y) (ComplexShape.up ℤ)
  let L := moduleLocalization.{max w z} Y
  let U := HomologicalComplex.quasiIso (ModuleCat.{max w z} Y) (ComplexShape.up ℤ)
  letI : (q ⋙ L).IsLocalization U :=
    Functor.IsLocalization.of_iso _ (DerivedCategory.quotientCompQhIso _).symm
  exact Functor.LeftDerived.Deformation.modelOnLocalizedSource q
    (HomologicalComplex.homotopyEquivalences _ _) L _ U
    (GeneralCoefficientResolution.replacement.{uY, vY, w, z} Y) (GeneralCoefficientResolution.augmentation.{uY, vY, w, z} Y) (GeneralCoefficientResolution.augmentation_quasiIso.{uY, vY, w, z} Y)
    (modulePullbackToDerived.{max w z} f) (pullbackFunctor.{uX, vX, uY, vY, w, z} f) (pullbackComputation.{uX, vX, uY, vY, w, z} f)
    (pullback_augmentation_isIso.{uX, vX, uY, vY, w, z} f)

/-- The model's data projection is exactly the specified localization lift. -/
@[simp]
theorem pullbackModel_functor : (pullbackModel.{uX, vX, uY, vY, w, z} f).functor = pullbackFunctor.{uX, vX, uY, vY, w, z} f := rfl

/-- Precomposition of the descended counit is the fixed augmentation formula. -/
theorem pullbackCounit_cochains :
    (Functor.associator (HomotopyCategory.quotient _ (ComplexShape.up ℤ))
      (moduleLocalization.{max w z} Y) (pullbackFunctor.{uX, vX, uY, vY, w, z} f)).hom ≫
        Functor.whiskerLeft (HomotopyCategory.quotient _ (ComplexShape.up ℤ))
          (pullbackModel.{uX, vX, uY, vY, w, z} f).counit =
      Functor.LeftDerived.Deformation.counit
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ moduleLocalization.{max w z} Y)
        (GeneralCoefficientResolution.replacement.{uY, vY, w, z} Y) (GeneralCoefficientResolution.augmentation.{uY, vY, w, z} Y)
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ modulePullbackToDerived.{max w z} f)
        (pullbackFunctor.{uX, vX, uY, vY, w, z} f) (pullbackComputation.{uX, vX, uY, vY, w, z} f) := by
  ext K
  simp [pullbackModel, Functor.LeftDerived.Deformation.modelOnLocalizedSource,
    Localization.liftNatTrans_app]

/-- Existence records the displayed model, rather than selecting its functor from existence. -/
theorem hasPullback :
    (modulePullbackToDerived.{max w z} f).HasLeftDerivedFunctor (ModuleQis.{max w z} Y) := by
  let M := pullbackModel.{uX, vX, uY, vY, w, z} f
  letI := M.isLeftDerived
  exact Functor.HasLeftDerivedFunctor.mk' (LF := M.functor) (α := M.counit)

/-- Good models compute the source-defined left-derived value. -/
theorem computesAt {K : ModuleHomotopy.{max w z} Y} (hK : relativeGood Y K.as) :
    Functor.LeftDerived.ComputesAt (modulePullbackToDerived.{max w z} f)
      (ModuleQis.{max w z} Y) K := by
  apply Functor.LeftDerived.ComputesAt.of_mem_subset
    (modulePullbackToDerived.{max w z} f) (ModuleQis.{max w z} Y)
    (fun K ↦ relativeGood Y K.as)
  · intro K
    let q := HomotopyCategory.quotient (ModuleCat.{max w z} Y) (ComplexShape.up ℤ)
    refine ⟨q.obj ((GeneralCoefficientResolution.replacement.{uY, vY, w, z} Y).obj K.as), q.map ((GeneralCoefficientResolution.augmentation.{uY, vY, w, z} Y).app K.as),
      GeneralCoefficientResolution.replacement_good.{uY, vY, w, z} Y K.as, ?_⟩
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (GeneralCoefficientResolution.augmentation_quasiIso.{uY, vY, w, z} Y K.as)
  · intro K L a hK hL ha
    exact Localization.inverts (moduleLocalization.{max w z} X) (ModuleQis.{max w z} X)
      ((modulePullbackHomotopy.{max w z} f).map a)
      (modulePullbackHomotopy.map_relativeGood_quasiIso f hK hL a ha)
  · exact hK

/-- Relative good models reach every homotopy object by the fixed augmentation. -/
theorem hasPullbackEverywhereDefined :
    Functor.LeftDerived.EverywhereDefined (modulePullbackToDerived.{max w z} f)
      (ModuleQis.{max w z} Y) := by
  apply Functor.LeftDerived.EverywhereDefined.of_subset
    (modulePullbackToDerived.{max w z} f) (ModuleQis.{max w z} Y)
    (fun K ↦ relativeGood Y K.as)
  · intro K
    let q := HomotopyCategory.quotient (ModuleCat.{max w z} Y) (ComplexShape.up ℤ)
    refine ⟨q.obj ((GeneralCoefficientResolution.replacement.{uY, vY, w, z} Y).obj K.as), q.map ((GeneralCoefficientResolution.augmentation.{uY, vY, w, z} Y).app K.as),
      GeneralCoefficientResolution.replacement_good.{uY, vY, w, z} Y K.as, ?_⟩
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (GeneralCoefficientResolution.augmentation_quasiIso.{uY, vY, w, z} Y K.as)
  · intro K L a hK hL ha
    exact Localization.inverts (moduleLocalization.{max w z} X) (ModuleQis.{max w z} X)
      ((modulePullbackHomotopy.{max w z} f).map a)
      (modulePullbackHomotopy.map_relativeGood_quasiIso f hK hL a ha)

end RingedSite.Hom.DerivedExistence.GeneralCoefficient
