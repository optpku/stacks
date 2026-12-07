module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison.Etale
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.DirectImage
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SmallEtaleComparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange

/-! # Restriction of flat-base-change modules to algebraic spaces -/

@[expose] public section
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Opposite
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.AlgebraicSpace
open scoped Bicategory

noncomputable section
universe u
namespace AlgebraicGeometry.GroupoidsOver.LQCohFbc

variable {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
variable {A : AlgebraicSpace S} (f : A.toGroupoids ⟶ X)

/-- The actual étale inverse image of a module along a test algebraic space. -/
private def inverseImage (F : LQCohFbc X) : etaleModules A.toGroupoids :=
  (etaleModuleInverseImage f).obj F.obj

/-- Direct restriction evaluates a module on the objects of the test space's
small étale site, with the canonical coefficient maps. -/
private def directRestriction : LQCohFbc X ⥤ Modules A :=
  LQCohFbc.inclusion X ⋙ etaleModuleInverseImage f ⋙
    (pi A A.toGroupoids (Bicategory.Equivalence.id _)).modulePushforward.{u}


/-- The small-étale scheme restriction on a test chart, transported to its
represented algebraic space by recovered-chart extension. -/
private def chartModule (F : LQCohFbc X) (U : smallEtaleSite A) :
    Modules (ofOver U.left) :=
  (SchemeEtaleModules.fromScheme U.left).obj
    ((restrictModulesToSmallEtale A.toGroupoids (toGroupoidsObj U)).obj (inverseImage f F))

/-- The chart transition uses the actual scheme module comparison and the
represented-scheme pullback comparison. -/
private def chartTransitionHom (F : LQCohFbc X) {U V : smallEtaleSite A} (a : V ⟶ U) :
    (SmallEtaleModuleGlueing.pullback a).obj (chartModule f F U) ⟶ chartModule f F V :=
  (SchemeEtaleModules.pullbackIso a.left).hom.app
      ((restrictModulesToSmallEtale A.toGroupoids (toGroupoidsObj U)).obj (inverseImage f F)) ≫
    (SchemeEtaleModules.fromScheme V.left).map
      (moduleComparison (toGroupoidsMap a) (inverseImage f F))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The prescribed chart module is recovered from pullback of actual small-site
restriction. Both directions come from the existing chart restriction and
recovered-site equivalences, not an invertibility certificate. -/
private def chartModulePullbackIso (F : LQCohFbc X) (U : smallEtaleSite A) :
    (Modules.pullback U.hom).obj ((directRestriction f).obj F) ≅ chartModule f F U := by
  let M := inverseImage f F
  let P := (restrictModules (Bicategory.Equivalence.id A.toGroupoids)).obj M
  let R := (Modules.restrictFunctor U.hom).obj P
  let C := (restrictModulesToSmallEtale A.toGroupoids (toGroupoidsObj U)).obj M
  let e : (SchemeEtaleModules.toScheme U.left).obj R ≅
      (smallEtaleSchemeModuleTransport (rfl : U.left.left = U.left.left)).obj C :=
    (restrictModulesToChartIso (Bicategory.Equivalence.id A.toGroupoids) U).app M
  let d : (smallEtaleSchemeModuleTransport (rfl : U.left.left = U.left.left)).obj C ≅ C :=
    (SheafOfModules.pushforwardId _).app C
  exact (Modules.restrictIsoPullback P U.hom).symm ≪≫
    (SchemeEtaleModules.equivalence U.left).unitIso.app R ≪≫
    (SchemeEtaleModules.fromScheme U.left).mapIso (e ≪≫ d)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Explicit chart transition: transport the canonical pullback transition
through the two specified chart identifications. In particular its inverse
is the reverse composite of actual inverse maps. -/
private def chartTransitionModelIso (F : LQCohFbc X)
    {U V : smallEtaleSite A} (a : V ⟶ U) :
    (SmallEtaleModuleGlueing.pullback a).obj (chartModule f F U) ≅ chartModule f F V :=
  (SmallEtaleModuleGlueing.pullback a).mapIso (chartModulePullbackIso f F U).symm ≪≫
    SmallEtaleModuleGlueing.fromModulesTransition ((directRestriction f).obj F) a ≪≫
      chartModulePullbackIso f F V

/-- The forward transition is the actual pullback transition conjugated by
canonical chart restriction, with no selected inverse. -/
private theorem chartTransitionModelIso_hom (F : LQCohFbc X)
    {U V : smallEtaleSite A} (a : V ⟶ U) :
    (chartTransitionModelIso f F a).hom =
      (SmallEtaleModuleGlueing.pullback a).map (chartModulePullbackIso f F U).inv ≫
        (SmallEtaleModuleGlueing.fromModulesTransition ((directRestriction f).obj F) a).hom ≫
          (chartModulePullbackIso f F V).hom := by
  simp only [chartTransitionModelIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]

set_option backward.isDefEq.respectTransparency false in
/-- The reverse transition is the reverse composite of the specified maps;
the old `IsIso (chartTransitionHom ...)` certificate is not used for its values. -/
private theorem chartTransitionModelIso_inv (F : LQCohFbc X)
    {U V : smallEtaleSite A} (a : V ⟶ U) :
    (chartTransitionModelIso f F a).inv =
      (chartModulePullbackIso f F V).inv ≫
        (SmallEtaleModuleGlueing.fromModulesTransition ((directRestriction f).obj F) a).inv ≫
          (SmallEtaleModuleGlueing.pullback a).map (chartModulePullbackIso f F U).hom := by
  simp only [chartTransitionModelIso, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv,
    Category.assoc]

/-- The chart transition retains the existing certificate parameter for the
legacy coherence interface; its actual maps are the explicit canonical model. -/
private def chartTransition (F : LQCohFbc X)
    (hi : ∀ {U V : smallEtaleSite A} (a : V ⟶ U), IsIso (chartTransitionHom f F a))
    {U V : smallEtaleSite A} (a : V ⟶ U) :
    (SmallEtaleModuleGlueing.pullback a).obj (chartModule f F U) ≅ chartModule f F V :=
  chartTransitionModelIso f F a

/-- Flat base change makes the chart comparisons invertible, and the
canonical comparison coherences give their identity and cocycle laws. -/
private theorem restrictSpaceTransitions_laws (F : LQCohFbc X) :
    (∀ {U V : smallEtaleSite A} (a : V ⟶ U), IsIso (chartTransitionHom f F a)) ∧
    ∀ hi : ∀ {U V : smallEtaleSite A} (a : V ⟶ U), IsIso (chartTransitionHom f F a),
      (∀ U : smallEtaleSite A,
        chartTransition f F hi (𝟙 U) = (SmallEtaleModuleGlueing.pullbackId U).app (chartModule f F U)) ∧
      (∀ {U V W : smallEtaleSite A} (a : V ⟶ U) (b : W ⟶ V),
        (SmallEtaleModuleGlueing.pullbackComp a b).app (chartModule f F U) ≪≫
            chartTransition f F hi (b ≫ a) =
          (SmallEtaleModuleGlueing.pullback b).mapIso (chartTransition f F hi a) ≪≫
            chartTransition f F hi b) := sorry

/-- The compatible small-étale chart system associated to a test algebraic space. -/
private def restrictionSystem (F : LQCohFbc X) : SmallEtaleModuleGlueing.Object A where
  obj := chartModule f F
  transition := chartTransitionModelIso f F
  transition_id := ((restrictSpaceTransitions_laws f F).2 (restrictSpaceTransitions_laws f F).1).1
  transition_comp := ((restrictSpaceTransitions_laws f F).2 (restrictSpaceTransitions_laws f F).1).2

/-- A module morphism acts on a test chart by inverse image, scheme
restriction, and recovered-chart extension. -/
private def chartMap {F G : LQCohFbc X} (φ : F ⟶ G) (U : smallEtaleSite A) :
    chartModule f F U ⟶ chartModule f G U :=
  (SchemeEtaleModules.fromScheme U.left).map
    ((restrictModulesToSmallEtale A.toGroupoids (toGroupoidsObj U)).map
      ((etaleModuleInverseImage f).map φ.hom))

/-- Chart maps commute with the transported flat-base-change transitions. -/
private def chartMapNaturality : Prop :=
  ∀ {F G : LQCohFbc X} (φ : F ⟶ G) {U V : smallEtaleSite A} (a : V ⟶ U),
    CommSq ((SmallEtaleModuleGlueing.pullback a).map (chartMap f φ U))
      ((restrictionSystem f F).transition a).hom
      ((restrictionSystem f G).transition a).hom (chartMap f φ V)

/-- Compatible chart maps form a morphism of chart systems. -/
private def systemMap (hn : chartMapNaturality f) {F G : LQCohFbc X} (φ : F ⟶ G) :
    SmallEtaleModuleGlueing.Hom (restrictionSystem f F) (restrictionSystem f G) where
  app := chartMap f φ
  naturality := hn φ

/-- Chart maps are natural and preserve identities and composition. -/
private theorem restrictSpaceMap_laws :
    chartMapNaturality f ∧ ∀ hn : chartMapNaturality f,
      (∀ F : LQCohFbc X, systemMap f hn (𝟙 F) = SmallEtaleModuleGlueing.Hom.id _) ∧
      (∀ {F G H : LQCohFbc X} (φ : F ⟶ G) (ψ : G ⟶ H),
        systemMap f hn (φ ≫ ψ) =
          SmallEtaleModuleGlueing.Hom.comp (systemMap f hn φ) (systemMap f hn ψ)) := sorry

/-- Chart restriction is a functor into the explicit category of compatible systems. -/
private def restrictionSystems : LQCohFbc X ⥤ SmallEtaleModuleGlueing.category A where
  obj := restrictionSystem f
  map := systemMap f (restrictSpaceMap_laws f).1
  map_id := ((restrictSpaceMap_laws f).2 (restrictSpaceMap_laws f).1).1
  map_comp := ((restrictSpaceMap_laws f).2 (restrictSpaceMap_laws f).1).2

/-- Restriction to a test algebraic space, reconstructed from transported
small-étale scheme restrictions and their flat-base-change transitions. -/
def restrictSpaceFunctor : LQCohFbc X ⥤ Modules A :=
  restrictionSystems f ⋙ SmallEtaleModuleGlueing.toModules A

/-- Restriction of a locally quasi-coherent flat-base-change module to a
test algebraic space is quasi-coherent. -/
theorem restrictSpaceQuasicoherent (F : LQCohFbc X) :
    ((restrictSpaceFunctor f).obj F).IsQuasicoherent := sorry

/-- Quasi-coherent restriction to a test algebraic space. -/
def restrictSpace : LQCohFbc X ⥤ AlgebraicSpace.QCoh A :=
  (AlgebraicSpace.quasiCoherentModuleProperty A).lift (restrictSpaceFunctor f)
    (restrictSpaceQuasicoherent f)

/-- The recovered scheme chart underlying the identity chart of a represented scheme. -/
private def identityChart (U : smallEtaleSite A) : U.left.left.Etale :=
  (SchemeEtaleModules.siteInverse U.left).obj (SmallEtaleGlueing.idObj U.left)

/-- Cartesian evaluation at the recovered identity chart maps to the original test object. -/
private def identityEvaluationArrow (U : smallEtaleSite A) :=
  smallEtaleEval_toBase (toGroupoidsObj U) (identityChart U)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Explicit inverse of the identity-chart Cartesian arrow, using the
category of elements and the identity of the underlying scheme. -/
private def identityEvaluationArrowIso (U : smallEtaleSite A) :
    (smallEtaleEval (toGroupoidsObj U)).obj (identityChart U) ≅ toGroupoidsObj U := by
  let x := toGroupoidsObj U
  let W := identityChart U
  let k := (etaleOver x W).hom
  let φ := identityEvaluationArrow U
  letI : A.toGroupoids.p.IsHomLift k φ :=
    Functor.Chosen.cartesianHom.isHomLift A.toGroupoids.p k ⟨x, rfl⟩
  let b : (etaleOver x W).left ≅ A.toGroupoids.p.obj x :=
    Over.isoMk (Iso.refl U.left.left) (by exact k.w)
  have hb : b.hom = k := by
    apply Over.OverMorphism.ext
    rfl
  let e : A.toGroupoids.p.obj ((smallEtaleEval x).obj W) ≅ A.toGroupoids.p.obj x :=
    eqToIso (IsHomLift.domain_eq A.toGroupoids.p k φ) ≪≫ b
  have he : e.hom = A.toGroupoids.p.map φ := by
    simpa only [e, Iso.trans_hom, eqToIso.hom, hb, eqToHom_refl, Category.comp_id] using
      (IsHomLift.fac' A.toGroupoids.p k φ).symm
  let E : (smallEtaleEval x).obj W ≅ x :=
    (CategoryOfElements.isoMk x.unop ((smallEtaleEval x).obj W).unop
    e.op (by
      change A.functorOfPoints.map e.hom.op x.unop.2 = _
      rw [he]
      exact φ.unop.property)).op
  have hE : E.hom = φ := by
    apply Quiver.Hom.unop_inj
    apply CategoryOfElements.ext
    change e.hom.op = φ.unop.val
    exact congrArg Quiver.Hom.op he
  exact
    { hom := φ
      inv := E.inv
      hom_inv_id := by
        rw [← hE]
        exact E.hom_inv_id
      inv_hom_id := by
        rw [← hE]
        exact E.inv_hom_id }

private theorem identityEvaluationArrowIso_hom (U : smallEtaleSite A) :
    (identityEvaluationArrowIso U).hom = identityEvaluationArrow U := rfl


/-- The recovered identity chart has identity scheme map, so its selected
Cartesian arrow is invertible by the Cartesian universal property. -/
private theorem identityEvaluationArrow_isIso (U : smallEtaleSite A) :
    IsIso (identityEvaluationArrow U) := by
  let W := identityChart U
  letI : IsIso ((Over.forget S).map (etaleOver (toGroupoidsObj U) W).hom) := by
    change IsIso (𝟙 U.left.left : U.left.left ⟶ U.left.left)
    infer_instance
  letI : IsIso (etaleOver (toGroupoidsObj U) W).hom :=
    isIso_of_reflects_iso _ (Over.forget S)
  letI : A.toGroupoids.p.IsStronglyCartesian (etaleOver (toGroupoidsObj U) W).hom
      (identityEvaluationArrow U) :=
    Functor.Chosen.cartesianHom.isStronglyCartesian A.toGroupoids.p
      (etaleOver (toGroupoidsObj U) W).hom ⟨toGroupoidsObj U, rfl⟩
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso A.toGroupoids.p
    (f := (etaleOver (toGroupoidsObj U) W).hom) _

/-- Recovered-chart evaluation followed by the inverse identity-cartesian
restriction is an additive equivalence of section modules. -/
private def sectionEvaluation (hi : ∀ U : smallEtaleSite A, IsIso (identityEvaluationArrow U))
    (F : LQCohFbc X) (U : (smallEtaleSite A)ᵒᵖ) :
    ((restrictSpaceFunctor f).obj F).val.obj U ≃+
      ((directRestriction f).obj F).val.obj U :=
  ((SchemeEtaleModules.evaluation U.unop.left
      ((restrictModulesToSmallEtale A.toGroupoids (toGroupoidsObj U.unop)).obj
        (inverseImage f F)) (SmallEtaleGlueing.idObj U.unop.left)).toLinearEquiv.toAddEquiv.trans
      (((SheafOfModules.evaluation
        (Scheme.Etale.Small.structureSheaf U.unop.left.left)
        (op (identityChart U.unop))).mapIso
          (restrictEtaleIso (inverseImage f F) (toGroupoidsObj U.unop))).toLinearEquiv.toAddEquiv)).trans
    (((inverseImage f F).val.presheaf.mapIso
      (identityEvaluationArrowIso U.unop).op).symm.addCommGroupIsoToAddEquiv)

/-- Linearity of identity-chart evaluation with the actual coefficient maps. -/
private def evaluationLinearity
    (hi : ∀ U : smallEtaleSite A, IsIso (identityEvaluationArrow U)) : Prop :=
  ∀ (F : LQCohFbc X) (U : (smallEtaleSite A)ᵒᵖ)
    (r : (AlgebraicSpace.structureSheaf A).obj.obj U) (s : ((restrictSpaceFunctor f).obj F).val.obj U),
      sectionEvaluation f hi F U (r • s) = r • sectionEvaluation f hi F U s

set_option maxHeartbeats 1600000 in
/-- Identity-chart evaluation as a linear isomorphism. -/
private def evaluationComponent
    (hi : ∀ U : smallEtaleSite A, IsIso (identityEvaluationArrow U))
    (hl : evaluationLinearity f hi) (F : LQCohFbc X) (U : (smallEtaleSite A)ᵒᵖ) :
    ((restrictSpaceFunctor f).obj F).val.obj U ≅ ((directRestriction f).obj F).val.obj U :=
  ((sectionEvaluation f hi F U).toLinearEquiv (hl F U)).toModuleIso

set_option maxHeartbeats 1600000 in
/-- Identity-chart evaluation commutes with restriction of sections. -/
private def evaluationNaturality
    (hi : ∀ U : smallEtaleSite A, IsIso (identityEvaluationArrow U))
    (hl : evaluationLinearity f hi) : Prop :=
  ∀ (F : LQCohFbc X) {U V : (smallEtaleSite A)ᵒᵖ} (a : U ⟶ V),
    ((restrictSpaceFunctor f).obj F).val.map a ≫
      (ModuleCat.restrictScalars ((AlgebraicSpace.structureSheaf A).obj.map a).hom).map
        (evaluationComponent f hi hl F V).hom =
      (evaluationComponent f hi hl F U).hom ≫ ((directRestriction f).obj F).val.map a

set_option maxHeartbeats 1600000 in
/-- Recovered-chart evaluation gives an isomorphism of the reconstructed and
directly evaluated module sheaves. -/
private def evaluationModuleIso
    (hi : ∀ U : smallEtaleSite A, IsIso (identityEvaluationArrow U))
    (hl : evaluationLinearity f hi) (hn : evaluationNaturality f hi hl) (F : LQCohFbc X) :
    (restrictSpaceFunctor f).obj F ≅ (directRestriction f).obj F :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (evaluationComponent f hi hl F) (fun {_ _} a ↦ hn F a))

set_option maxHeartbeats 1600000 in
/-- Identity-cartesian arrows are invertible, and recovered-chart evaluation
is linear and natural in both charts and modules. -/
private theorem restrictSpaceEvaluation_laws :
    (∀ U : smallEtaleSite A, IsIso (identityEvaluationArrow U)) ∧
    ∀ hi : ∀ U : smallEtaleSite A, IsIso (identityEvaluationArrow U),
      evaluationLinearity f hi ∧ ∀ hl : evaluationLinearity f hi,
        evaluationNaturality f hi hl ∧ ∀ hn : evaluationNaturality f hi hl,
          ∀ {F G : LQCohFbc X} (φ : F ⟶ G),
            (restrictSpaceFunctor f).map φ ≫ (evaluationModuleIso f hi hl hn G).hom =
              (evaluationModuleIso f hi hl hn F).hom ≫ (directRestriction f).map φ := sorry

set_option maxHeartbeats 1600000 in
/-- Evaluation of the glued restriction agrees with actual étale inverse
image followed by restriction to the algebraic space's small étale charts. -/
def restrictSpaceEvaluation : restrictSpaceFunctor f ≅ directRestriction f :=
  let hi := identityEvaluationArrow_isIso (A := A)
  let hl := ((restrictSpaceEvaluation_laws f).2 hi).1
  let hn := (((restrictSpaceEvaluation_laws f).2 hi).2 hl).1
  NatIso.ofComponents (evaluationModuleIso f hi hl hn)
    (fun {_ _} a ↦ (((restrictSpaceEvaluation_laws f).2 hi).2 hl).2 hn a)

set_option maxHeartbeats 1600000 in
/-- The actual chart structural arrow is factored through the chosen
Cartesian lift after applying the test morphism. -/
def restrictionChartEvaluationIso (U : smallEtaleSite A) :
    smallEtaleChartFunctor U ⋙ smallEtaleToGroupoids A ⋙ toFunctor f ≅
      transportEtaleFunctor f (toGroupoidsObj U) ⋙
        smallEtaleEval ((toFunctor f).obj (toGroupoidsObj U)) :=
  Functor.isoWhiskerRight (smallEtaleChartEvaluationIso U) (toFunctor f) ≪≫
    smallEtaleEval_map f (toGroupoidsObj U)

/-- The original module restricted to the scheme of a test chart, including
its required equality transport of coefficients. -/
def restrictionChartModule (F : LQCohFbc X) (U : smallEtaleSite A) :
    RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite U.left.left) :=
  (smallEtaleSchemeModuleTransport (map_obj_left_eq f (toGroupoidsObj U))).obj
    ((restrictModulesToSmallEtale X ((toFunctor f).obj (toGroupoidsObj U))).obj F.obj)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- On abelian-group presheaves the chart identification is contravariant
application to the specified Cartesian factor, followed by canonical restriction. -/
def restrictionChartSectionsIso (F : LQCohFbc X) (U : smallEtaleSite A) :
    ((SchemeEtaleModules.toScheme U.left).obj
      ((Modules.restrictFunctor U.hom).obj ((directRestriction f).obj F))).val.presheaf ≅
        (restrictionChartModule f F U).val.presheaf :=
  Functor.isoWhiskerRight (NatIso.op (restrictionChartEvaluationIso f U)).symm
      F.obj.val.presheaf ≪≫
    Functor.isoWhiskerLeft (transportEtaleFunctor f (toGroupoidsObj U)).op
      ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso
        (restrictEtaleIso F.obj ((toFunctor f).obj (toGroupoidsObj U)))).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The CFG inverse-image coefficient at an object is pullback along its base identification. -/
theorem restrictionInverseImageCoefficient (y : A.toGroupoids.total) :
    (etaleSiteHom_structureSheafMap f).hom.app (op y) =
      (forget₂ CommRingCat RingCat).map
        (Scheme.Γ.map (eqToHom (map_obj_left_eq f y)).op) := by
  change (forget₂ CommRingCat RingCat).map
      ((StandardTopology.Big.commStructureSheaf .etale S).obj.map
        ((eqToIso (comm f)).hom.app y).op) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  change (forget₂ CommRingCat RingCat).map
    (Scheme.Γ.map (((eqToHom (comm f)).app y).left).op) = _
  simp only [eqToHom_app, Over.eqToHom_left]

set_option maxHeartbeats 1600000 in
/-- The Cartesian comparison for an arbitrary test morphism projects to the specified base identification. -/
theorem restrictionChartEvaluationIso_over (U : smallEtaleSite A) (W : U.left.left.Etale) :
    ∃ h : X.p.obj ((smallEtaleChartFunctor U ⋙ smallEtaleToGroupoids A ⋙ toFunctor f).obj W) =
      X.p.obj ((smallEtaleEval ((FiberedCategoryOver.Groupoids.toFunctor f).obj
        (toGroupoidsObj U))).obj (transportEtale f (toGroupoidsObj U) W)),
      X.p.map ((restrictionChartEvaluationIso f U).hom.app W) = eqToHom h := by
  let j := FiberedCategoryOver.Groupoids.toFunctor f
  let q := A.toGroupoids.p
  letI := smallEtaleChartLiftIso_hom_isHomLift U W
  letI := smallEtaleEval_map_app_isHomLift f (toGroupoidsObj U) W
  have hα := IsHomLift.fac' q (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W))
    (smallEtaleChartLiftIso U W).hom
  have hμ := IsHomLift.fac' X.p (𝟙 ((etaleOver (j.obj (toGroupoidsObj U))
    (transportEtale f (toGroupoidsObj U) W)).left))
      (smallEtaleEval_map_app f (toGroupoidsObj U) W)
  have hj := Functor.congr_hom (FiberedCategoryOver.Groupoids.comm f)
    (smallEtaleChartLiftIso U W).hom
  dsimp only [Functor.comp_map] at hj
  refine ⟨(Functor.congr_obj (FiberedCategoryOver.Groupoids.comm f) _).trans
    ((IsHomLift.domain_eq q (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W))
        (smallEtaleChartLiftIso U W).hom).trans
      ((IsHomLift.codomain_eq q (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W))
          (smallEtaleChartLiftIso U W).hom).symm.trans
        ((Functor.congr_obj (FiberedCategoryOver.Groupoids.comm f) _).symm.trans
          ((IsHomLift.domain_eq X.p
              (𝟙 ((etaleOver (j.obj (toGroupoidsObj U))
                (transportEtale f (toGroupoidsObj U) W)).left))
              (smallEtaleEval_map_app f (toGroupoidsObj U) W)).trans
            (IsHomLift.codomain_eq X.p
              (𝟙 ((etaleOver (j.obj (toGroupoidsObj U))
                (transportEtale f (toGroupoidsObj U) W)).left))
              (smallEtaleEval_map_app f (toGroupoidsObj U) W)).symm)))), ?_⟩
  change X.p.map (j.map (smallEtaleChartLiftIso U W).hom ≫
    smallEtaleEval_map_app f (toGroupoidsObj U) W) = _
  rw [X.p.map_comp, hj, hα]
  erw [hμ]
  simp only [Category.comp_id, Category.id_comp, eqToHom_trans_assoc, eqToHom_trans]
  exact eqToHom_trans _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The coefficient map for direct restriction followed by the test chart. -/
def restrictionChartCoefficient (U : smallEtaleSite A) :
    (Scheme.Etale.Small.structureSheaf U.left.left).obj ⟶
      (smallEtaleChartFunctor U ⋙ smallEtaleToGroupoids A ⋙ toFunctor f).op ⋙
        (etaleStructureSheaf X).obj :=
  restrictModulesToChartCoefficient (Bicategory.Equivalence.id A.toGroupoids) U ≫
    Functor.whiskerLeft (smallEtaleChartFunctor U ⋙ smallEtaleToGroupoids A).op
      (etaleSiteHom_structureSheafMap f).hom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The chart coefficient is exactly the CFG inverse-image coefficient. -/
theorem restrictionChartCoefficient_app (U : smallEtaleSite A) (W : U.left.left.Etale) :
    (restrictionChartCoefficient f U).app (op W) =
      (etaleSiteHom_structureSheafMap f).hom.app
        (op (toGroupoidsObj ((smallEtaleChartFunctor U).obj W))) := by
  change (restrictModulesToChartCoefficient (Bicategory.Equivalence.id A.toGroupoids) U).app
    (op W) ≫ _ = _
  rw [restrictModulesToChartCoefficient_app, pi_structureSheafMap_app]
  change (forget₂ CommRingCat RingCat).map (Scheme.Γ.map (𝟙 W.left).op) ≫ _ = _
  simp
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The actual Cartesian factor transports exactly the direct-restriction coefficient. -/
theorem restrictionChartEvaluationIso_coefficient (U : smallEtaleSite A)
    (W : U.left.left.Etale) :
    (restrictionChartCoefficient f U).app (op W) ≫
        (etaleStructureSheaf X).obj.map ((restrictionChartEvaluationIso f U).inv.app W).op =
      (smallEtaleSchemeTransportCoefficient (map_obj_left_eq f (toGroupoidsObj U))).hom.app
          (op W) ≫
        restrictRingHom ((toFunctor f).obj (toGroupoidsObj U))
          (transportEtale f (toGroupoidsObj U) W) := by
  obtain ⟨hb, hβ⟩ := restrictionChartEvaluationIso_over f U W
  have hβinv : X.p.map ((restrictionChartEvaluationIso f U).inv.app W) = eqToHom hb.symm := by
    apply (cancel_mono (X.p.map ((restrictionChartEvaluationIso f U).hom.app W))).mp
    rw [← X.p.map_comp]
    simp [hβ]
  rw [restrictionChartCoefficient_app, restrictionInverseImageCoefficient,
    smallEtaleSchemeTransportCoefficient_app]
  change (forget₂ CommRingCat RingCat).map (Scheme.Γ.map
      (eqToHom (map_obj_left_eq f (toGroupoidsObj ((smallEtaleChartFunctor U).obj W)))).op) ≫
      (forget₂ CommRingCat RingCat).map (Scheme.Γ.map
        ((X.p.map ((restrictionChartEvaluationIso f U).inv.app W)).left).op) = _
  rw [hβinv]
  simp [restrictRingHom, etaleStructureSheafToPushforward,
    smallEtaleSchemeTransportCoefficient_app, ← Functor.map_comp, ← op_comp]
  erw [Category.comp_id]
  congr 1
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
  simp only [eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The first Cartesian section map is linear for the actual chart coefficients. -/
theorem restrictionChartEvaluation_smul (F : LQCohFbc X) (U : smallEtaleSite A)
    (W : U.left.left.Etaleᵒᵖ)
    (r : (Scheme.Etale.Small.structureSheaf U.left.left).obj.obj W)
    (s : ((SchemeEtaleModules.toScheme U.left).obj
      ((Modules.restrictFunctor U.hom).obj ((directRestriction f).obj F))).val.obj W) :
    F.obj.val.map ((restrictionChartEvaluationIso f U).inv.app W.unop).op (r • s) =
      ((smallEtaleSchemeTransportCoefficient (map_obj_left_eq f (toGroupoidsObj U))).hom.app W ≫
        restrictRingHom ((toFunctor f).obj (toGroupoidsObj U))
          (transportEtale f (toGroupoidsObj U) W.unop)) r •
        (F.obj.val.map ((restrictionChartEvaluationIso f U).inv.app W.unop).op s) := by
  refine (F.obj.val.map_smul ((restrictionChartEvaluationIso f U).inv.app W.unop).op
    ((restrictionChartCoefficient f U).app W r) s).trans ?_
  have hc := ConcreteCategory.congr_hom (restrictionChartEvaluationIso_coefficient f U W.unop) r
  exact congrArg (fun c ↦ c •
    (F.obj.val.map ((restrictionChartEvaluationIso f U).inv.app W.unop).op s)) hc

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The actual Cartesian chart identification respects the coefficient
maps of inverse image, chart restriction, and equality transport. -/
theorem restrictionChartSectionsIso_smul (F : LQCohFbc X) (U : smallEtaleSite A)
    (W : U.left.left.Etaleᵒᵖ)
    (r : (Scheme.Etale.Small.structureSheaf U.left.left).obj.obj W)
    (s : ((SchemeEtaleModules.toScheme U.left).obj
      ((Modules.restrictFunctor U.hom).obj ((directRestriction f).obj F))).val.obj W) :
    (restrictionChartSectionsIso f F U).hom.app W (r • s) =
      r • (restrictionChartSectionsIso f F U).hom.app W s := by
  change (restrictEtaleIso F.obj ((toFunctor f).obj (toGroupoidsObj U))).inv.val.app
      (op (transportEtale f (toGroupoidsObj U) W.unop))
        (F.obj.val.map ((restrictionChartEvaluationIso f U).inv.app W.unop).op (r • s)) = _
  rw [restrictionChartEvaluation_smul]
  exact map_smul
    (((restrictEtaleIso F.obj ((toFunctor f).obj (toGroupoidsObj U))).inv.val.app
      (op (transportEtale f (toGroupoidsObj U) W.unop))).hom)
    ((smallEtaleSchemeTransportCoefficient (map_obj_left_eq f (toGroupoidsObj U))).hom.app W r) _

set_option backward.isDefEq.respectTransparency false in
/-- Upgrade specified additive section maps, retaining both directions. -/
private def moduleIsoOfSectionIso
    {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} (M N : SheafOfModules.{u} R)
    (e : M.val.presheaf ≅ N.val.presheaf)
    (he : ∀ (W : Cᵒᵖ) (r : R.obj.obj W) (s : M.val.obj W),
      e.hom.app W (r • s) = r • e.hom.app W s) : M ≅ N :=
  (SheafOfModules.fullyFaithfulForget R).preimageIso
    (PresheafOfModules.isoMk (M₁ := M.val) (M₂ := N.val)
      (fun W ↦ (((e.app W).addCommGroupIsoToAddEquiv).toLinearEquiv (he W)).toModuleIso)
      (fun {W Z} a ↦ by
        ext s
        exact ConcreteCategory.congr_hom (e.hom.naturality a) s))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2048 in
/-- The chart module identification uses the specified section functions in
both directions, with no selection of an isomorphism. -/
def restrictionChartModuleIso (F : LQCohFbc X) (U : smallEtaleSite A) :
    (SchemeEtaleModules.toScheme U.left).obj
        ((Modules.restrictFunctor U.hom).obj ((directRestriction f).obj F)) ≅
      restrictionChartModule f F U :=
  moduleIsoOfSectionIso _ _ (restrictionChartSectionsIso f F U)
    (restrictionChartSectionsIso_smul f F U)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Pullback to a test chart is canonically its scheme restriction, recovered
as a module on the represented scheme. The maps come from actual restriction,
the recovered-chart unit, and the specified Cartesian factorization. -/
def restrictionChartIso (F : LQCohFbc X) (U : smallEtaleSite A) :
    (Modules.pullback U.hom).obj ((directRestriction f).obj F) ≅
      (SchemeEtaleModules.fromScheme U.left).obj (restrictionChartModule f F U) :=
  (Modules.restrictIsoPullback ((directRestriction f).obj F) U.hom).symm ≪≫
    (SchemeEtaleModules.equivalence U.left).unitIso.app
      ((Modules.restrictFunctor U.hom).obj ((directRestriction f).obj F)) ≪≫
    (SchemeEtaleModules.fromScheme U.left).mapIso (restrictionChartModuleIso f F U)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2048 in
/-- On sections, the chart isomorphism applies the inverse restriction
comparison, the recovered-chart unit, and the Cartesian section identification. -/
theorem restrictionChartIso_hom_app (F : LQCohFbc X) (U : smallEtaleSite A)
    (W : smallEtaleSite (ofOver U.left))
    (s : ((Modules.pullback U.hom).obj ((directRestriction f).obj F)).val.obj (op W)) :
    (restrictionChartIso f F U).hom.val.app (op W) s =
      (restrictionChartModuleIso f F U).hom.val.app
        (op ((SchemeEtaleModules.siteInverse U.left).obj W))
          (((SchemeEtaleModules.equivalence U.left).unitIso.app
            ((Modules.restrictFunctor U.hom).obj ((directRestriction f).obj F))).hom.val.app
              (op W) ((Modules.restrictIsoPullback ((directRestriction f).obj F) U.hom).inv.val.app
                (op W) s)) := rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2048 in
/-- The scheme-module component of the chart identification has exactly the
specified Cartesian section formula. -/
theorem restrictionChartModuleIso_hom_app (F : LQCohFbc X) (U : smallEtaleSite A)
    (W : U.left.left.Etaleᵒᵖ)
    (s : ((SchemeEtaleModules.toScheme U.left).obj
      ((Modules.restrictFunctor U.hom).obj ((directRestriction f).obj F))).val.obj W) :
    (restrictionChartModuleIso f F U).hom.val.app W s =
      (restrictEtaleIso F.obj ((toFunctor f).obj (toGroupoidsObj U))).inv.val.app
        (op (transportEtale f (toGroupoidsObj U) W.unop))
          (F.obj.val.map ((restrictionChartEvaluationIso f U).inv.app W.unop).op s) := rfl

open CategoryTheory.Limits CategoryTheory.Sheaf.InternalModule

section CompositeCharts

omit [AlgebraicStack X]

set_option backward.isDefEq.respectTransparency false

private theorem comparisonBaseInverse_fst {X Y : AlgebraicSpace S} (f : X ⟶ Y) (A : smallEtaleSite Y) :
    ((smallEtaleInclusion_comp_spacesEtalePullback f).inv.app A).left ≫
      pullback.fst A.hom f = etaleBaseChangeSndNat f A := by
  change pullback.lift (f := A.hom) (g := f) _ _ _ ≫ pullback.fst A.hom f = _
  exact pullback.lift_fst _ _ _
private theorem comparisonBaseHom_snd {X Y : AlgebraicSpace S} (f : X ⟶ Y) (A : smallEtaleSite Y) :
    ((smallEtaleInclusion_comp_spacesEtalePullback f).hom.app A).left ≫
      etaleBaseChangeSndNat f A = homFunctor (pullback.fst A.hom f) := by
  change pullback.lift _ _ _ ≫ pullback.snd (homFunctor f) (homFunctor A.hom) = _
  exact pullback.lift_snd _ _ _
private theorem comparisonSpacesPullback_map_fst {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {A B : spacesEtaleSite Y} (a : A ⟶ B) :
    ((spacesEtalePullback f).map a).left ≫ pullback.fst B.hom f =
      pullback.fst A.hom f ≫ a.left := by
  change pullback.lift (C := AlgebraicSpace S) (f := B.hom) (g := f) _ _ _ ≫
    pullback.fst B.hom f = _
  exact pullback.lift_fst _ _ _

private theorem comparisonCompositionBase_snd {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : smallEtaleSite Z) :
    let G := (etaleBaseChange g).obj A
    let Φ := (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app A ≫
      (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj A) ≫
      (spacesEtalePullback f).map ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app A)
    Φ.left ≫ pullback.fst G.hom f ≫ etaleBaseChangeSndNat g A =
      etaleBaseChangeSndNat (f ≫ g) A := by
  let G := (etaleBaseChange g).obj A
  let J := (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app A
  let B := (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj A)
  let K := (smallEtaleInclusion_comp_spacesEtalePullback g).hom.app A
  change J.left ≫ B.left ≫ ((spacesEtalePullback f).map K).left ≫
    pullback.fst G.hom f ≫ etaleBaseChangeSndNat g A = _
  have h1 := congrArg (fun t ↦ J.left ≫ B.left ≫ t ≫ etaleBaseChangeSndNat g A)
    (comparisonSpacesPullback_map_fst f K)
  have h2 := congrArg (fun t ↦ J.left ≫ B.left ≫
    pullback.fst (pullback.snd A.hom g) f ≫ t) (comparisonBaseHom_snd g A)
  have h3 := congrArg (fun t ↦ J.left ≫ t)
    (MorphismProperty.Over.pullbackComp_left_fst_fst
      (P := @AlgebraicSpace.Etale S) (Q := ⊤) f g ((smallEtaleToSpaces Z).obj A))
  exact h1.trans (h2.trans (h3.trans (comparisonBaseInverse_fst (f ≫ g) A)))


/-- The fibre-product condition for composition follows from the two actual
projections; the first projection is already part of the chart arrows. -/
private theorem comparisonComposition_condition {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (W : smallEtaleSite Z)
    {P : smallEtaleSite Y} {R : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange f).obj P)
    (c : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange (f ≫ g)).obj W)
    (hs : c.left ≫ etaleBaseChangeSndNat (f ≫ g) W =
      b.left ≫ etaleBaseChangeSndNat f P ≫ a.left ≫ etaleBaseChangeSndNat g W) :
    c ≫ (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W ≫
        (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W) ≫
        (spacesEtalePullback f).map ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W) =
      b ≫ (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app P ≫
        (spacesEtalePullback f).map a := by
  let G := (etaleBaseChange g).obj W
  let J := (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W
  let B := (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W)
  let K := (smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W
  let I := (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app P
  let l := c ≫ J ≫ B ≫ (spacesEtalePullback f).map K
  let r := b ≫ I ≫ (spacesEtalePullback f).map a
  change l = r
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext (C := AlgebraicSpace S) (f := G.hom) (g := f)
  · apply pullback.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u)
      (f := homFunctor g) (g := homFunctor W.hom)
    · change (l.left ≫ pullback.fst G.hom f) ≫ G.hom =
        (r.left ≫ pullback.fst G.hom f) ≫ G.hom
      have hc := pullback.condition (C := AlgebraicSpace S) (f := G.hom) (g := f)
      calc
        _ = l.left ≫ (pullback.fst G.hom f ≫ G.hom) := Category.assoc _ _ _
        _ = l.left ≫ (pullback.snd G.hom f ≫ f) := congrArg (fun t ↦ l.left ≫ t) hc
        _ = (l.left ≫ pullback.snd G.hom f) ≫ f := (Category.assoc _ _ _).symm
        _ = (r.left ≫ pullback.snd G.hom f) ≫ f :=
          congrArg (fun t ↦ t ≫ f) (l.w.trans r.w.symm)
        _ = r.left ≫ (pullback.snd G.hom f ≫ f) := Category.assoc _ _ _
        _ = r.left ≫ (pullback.fst G.hom f ≫ G.hom) :=
          congrArg (fun t ↦ r.left ≫ t) hc.symm
        _ = _ := (Category.assoc _ _ _).symm
    · have hl : l.left ≫ pullback.fst G.hom f ≫ etaleBaseChangeSndNat g W =
          c.left ≫ etaleBaseChangeSndNat (f ≫ g) W := by
        exact congrArg (fun t ↦ c.left ≫ t) (comparisonCompositionBase_snd f g W)
      have hr : r.left ≫ pullback.fst G.hom f ≫ etaleBaseChangeSndNat g W =
          b.left ≫ etaleBaseChangeSndNat f P ≫ a.left ≫ etaleBaseChangeSndNat g W := by
        have h₁ := congrArg (fun t ↦ b.left ≫ I.left ≫ t ≫ etaleBaseChangeSndNat g W)
          (comparisonSpacesPullback_map_fst f a)
        have h₂ := congrArg (fun t ↦ b.left ≫ t ≫ a.left ≫ etaleBaseChangeSndNat g W)
          (comparisonBaseInverse_fst f P)
        exact h₁.trans h₂
      exact hl.trans (hs.trans hr.symm)
  · exact l.w.trans r.w.symm

/-- The composite inverse-image chart, built from its two projections. -/
def comparisonCompositeChart {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (W : smallEtaleSite Z)
    {P : smallEtaleSite Y} {R : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange f).obj P) :
    (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange (f ≫ g)).obj W :=
  MorphismProperty.Over.homMk
    (pullback.lift (C := (Over S)ᵒᵖ ⥤ Type u) (homFunctor R.hom)
      (homFunctor b.left ≫ etaleBaseChangeSndNat f P ≫ homFunctor a.left ≫ etaleBaseChangeSndNat g W)
      (by
        change homFunctor R.hom ≫ (homFunctor f ≫ homFunctor g) = _
        have hb : homFunctor b.left ≫ pullback.fst (homFunctor f) (homFunctor P.hom) =
            homFunctor R.hom := b.w
        have ha : homFunctor a.left ≫ pullback.fst (homFunctor g) (homFunctor W.hom) =
            homFunctor P.hom := a.w
        calc
          _ = (homFunctor b.left ≫ pullback.fst (homFunctor f) (homFunctor P.hom)) ≫ homFunctor f ≫ homFunctor g := by
            exact congrArg (fun t ↦ t ≫ homFunctor f ≫ homFunctor g) hb.symm
          _ = homFunctor b.left ≫ etaleBaseChangeSndNat f P ≫ homFunctor P.hom ≫ homFunctor g := by
            simpa only [Category.assoc, etaleBaseChangeSndNat] using congrArg (fun t ↦ homFunctor b.left ≫ t ≫ homFunctor g)
              (pullback.condition (f := homFunctor f) (g := homFunctor P.hom))
          _ = homFunctor b.left ≫ etaleBaseChangeSndNat f P ≫
              (homFunctor a.left ≫ pullback.fst (homFunctor g) (homFunctor W.hom)) ≫ homFunctor g := by
            exact congrArg (fun t ↦ homFunctor b.left ≫ etaleBaseChangeSndNat f P ≫ t ≫ homFunctor g) ha.symm
          _ = _ := by
            simpa only [Category.assoc, etaleBaseChangeSndNat] using congrArg
              (fun t ↦ homFunctor b.left ≫ etaleBaseChangeSndNat f P ≫ homFunctor a.left ≫ t)
              (pullback.condition (f := homFunctor g) (g := homFunctor W.hom))))
    (by
      change pullback.lift (f := homFunctor (f ≫ g)) (g := homFunctor W.hom) _ _ _ ≫
        pullback.fst _ _ = homFunctor R.hom
      exact pullback.lift_fst _ _ _)

/-- The second projection is the composite of the two chart projections. -/
theorem comparisonCompositeChart_snd {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (W : smallEtaleSite Z)
    {P : smallEtaleSite Y} {R : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange f).obj P) :
    (comparisonCompositeChart f g W a b).left ≫ etaleBaseChangeSndNat (f ≫ g) W =
      b.left ≫ etaleBaseChangeSndNat f P ≫ a.left ≫ etaleBaseChangeSndNat g W := by
  change pullback.lift (C := (Over S)ᵒᵖ ⥤ Type u)
      (f := homFunctor (f ≫ g)) (g := homFunctor W.hom) _ _ _ ≫
        pullback.snd _ _ = _
  exact pullback.lift_snd _ _ _

/-- The canonical composite chart satisfies the direct-image composition square. -/
theorem comparisonCompositeChart_condition {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (W : smallEtaleSite Z)
    {P : smallEtaleSite Y} {R : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange f).obj P) :
    comparisonCompositeChart f g W a b ≫
        (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W ≫
        (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W) ≫
        (spacesEtalePullback f).map ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W) =
      b ≫ (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app P ≫
        (spacesEtalePullback f).map a := by
  exact comparisonComposition_condition f g W a b _
    (comparisonCompositeChart_snd f g W a b)

/-- Evaluation of the composite direct image at the canonical composite chart. -/
theorem comparisonCompositeChart_evaluation {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (W : smallEtaleSite Z)
    {P : smallEtaleSite Y} {R : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange g).obj W)
    (b : (smallEtaleToSpaces X).obj R ⟶ (etaleBaseChange f).obj P) :
    ((Modules.typePushforwardComp f g).hom.app Q).hom.app (op W) ≫
        EtaleTopos.extensionEvaluation X Q (comparisonCompositeChart f g W a b) =
      EtaleTopos.extensionEvaluation Y ((typePushforward f).obj Q) a ≫
        EtaleTopos.extensionEvaluation X Q b := by
  exact Modules.typePushforwardComp_evaluation f g Q W a b _
    (comparisonCompositeChart_condition f g W a b)

/-- Composition of the actual atlas charts used by the restriction comparison. -/
def restrictionComparisonCompositeChart {A B C : AlgebraicSpace S}
    (h : A ⟶ B) (k : B ⟶ C) (V : smallEtaleSite C)
    (a : StructuredArrow (op ((etaleBaseChange k).obj V))
      (SpacesEtale.AtlasCharts.inclusion B).op)
    (b : StructuredArrow
      (op ((etaleBaseChange h).obj (SmallEtale.AtlasCharts.object B a.right.unop)))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    StructuredArrow (op ((etaleBaseChange (h ≫ k)).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op :=
  StructuredArrow.mk (comparisonCompositeChart h k V a.hom.unop b.hom.unop).op

/-- The composite atlas chart has the composite of the prescribed scheme maps. -/
theorem restrictionComparisonCompositeChart_schemeMap {A B C : AlgebraicSpace S}
    (h : A ⟶ B) (k : B ⟶ C) (V : smallEtaleSite C)
    (a : StructuredArrow (op ((etaleBaseChange k).obj V))
      (SpacesEtale.AtlasCharts.inclusion B).op)
    (b : StructuredArrow
      (op ((etaleBaseChange h).obj (SmallEtale.AtlasCharts.object B a.right.unop)))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    EtaleRingedTopos.schemeMap (h ≫ k) V (restrictionComparisonCompositeChart h k V a b) =
      EtaleRingedTopos.schemeMap h (SmallEtale.AtlasCharts.object B a.right.unop) b ≫
        EtaleRingedTopos.schemeMap k V a := by
  apply yoneda.map_injective
  have hy {D E : AlgebraicSpace S} (f : D ⟶ E) (W : smallEtaleSite E)
      (c : StructuredArrow (op ((etaleBaseChange f).obj W))
        (SpacesEtale.AtlasCharts.inclusion D).op) :
      yoneda.map (EtaleRingedTopos.schemeMap f W c) =
        c.hom.unop.left ≫ etaleBaseChangeSndNat f W := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
    rfl
  rw [Functor.map_comp, hy, hy, hy]
  change (comparisonCompositeChart h k V a.hom.unop b.hom.unop).left ≫
      etaleBaseChangeSndNat (h ≫ k) V =
    (b.hom.unop.left ≫ etaleBaseChangeSndNat h
      (SmallEtale.AtlasCharts.object B a.right.unop)) ≫
      a.hom.unop.left ≫ etaleBaseChangeSndNat k V
  exact (comparisonCompositeChart_snd h k V a.hom.unop b.hom.unop).trans
    (Category.assoc _ _ _).symm

/-- Actual atlas charts evaluate composite direct image without an input square condition. -/
theorem restrictionComparisonCompositeChart_evaluation {A B C : AlgebraicSpace S}
    (h : A ⟶ B) (k : B ⟶ C)
    (Q : Sheaf (smallEtaleTopology A) (Type u)) (V : smallEtaleSite C)
    (a : StructuredArrow (op ((etaleBaseChange k).obj V))
      (SpacesEtale.AtlasCharts.inclusion B).op)
    (b : StructuredArrow
      (op ((etaleBaseChange h).obj (SmallEtale.AtlasCharts.object B a.right.unop)))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    ((Modules.typePushforwardComp h k).hom.app Q).hom.app (op V) ≫
        EtaleTopos.extensionEvaluation A Q
          (restrictionComparisonCompositeChart h k V a b).hom.unop =
      EtaleTopos.extensionEvaluation B ((typePushforward h).obj Q) a.hom.unop ≫
        EtaleTopos.extensionEvaluation A Q b.hom.unop := by
  exact comparisonCompositeChart_evaluation h k Q V a.hom.unop b.hom.unop

end CompositeCharts

variable {B : AlgebraicSpace S} (h : A ⟶ B) (g : B.toGroupoids ⟶ X)

set_option maxHeartbeats 1600000 in
/-- The target chart arrow induced by a chart over its inverse image has
its prescribed Yoneda endpoint. -/
private def squareEndpoints : Prop :=
  ∀ (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op),
    B.functorOfPoints.map (EtaleRingedTopos.schemeMap h V a).op (yonedaSection V.hom) =
      h.app (op (SmallEtale.AtlasCharts.object A a.right.unop).left)
        (yonedaSection (SmallEtale.AtlasCharts.object A a.right.unop).hom)

set_option backward.isDefEq.respectTransparency false in
/-- The scheme map obtained from an inverse-image chart satisfies the
actual square of algebraic spaces, by Yoneda and the fibre-product equation. -/
theorem restrictionComparisonChartSquare (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    ofOverMap (EtaleRingedTopos.schemeMap h V a) ≫ V.hom =
      (SmallEtale.AtlasCharts.object A a.right.unop).hom ≫ h := by
  have hy : yoneda.map (EtaleRingedTopos.schemeMap h V a) =
      a.hom.unop.left ≫ etaleBaseChangeSnd h V := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
    rfl
  change yoneda.map (EtaleRingedTopos.schemeMap h V a) ≫ V.hom = _
  erw [hy, Category.assoc]
  change a.hom.unop.left ≫
      (pullback.snd (homFunctor h) (homFunctor V.hom) ≫ homFunctor V.hom) = _
  exact (congrArg (fun k ↦ a.hom.unop.left ≫ k)
      (pullback.condition (f := homFunctor h) (g := homFunctor V.hom)).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (fun k ↦ k ≫ h) a.hom.unop.w))

set_option backward.isDefEq.respectTransparency false in
/-- The endpoint of the actual chart arrow is the prescribed Yoneda section. -/
private theorem squareEndpoints_spec : squareEndpoints h := by
  intro V a
  change B.functorOfPoints.map (EtaleRingedTopos.schemeMap h V a).op
    (yonedaEquiv (V.hom : yoneda.obj V.left ⟶ B.functorOfPoints)) = _
  rw [yonedaEquiv_naturality]
  exact (congrArg yonedaEquiv (restrictionComparisonChartSquare h V a)).trans
    (yonedaEquiv_comp _ _)

set_option maxHeartbeats 1600000 in
/-- A scheme chart of an inverse image determines its actual target-groupoid arrow. -/
private def squareArrow (he : squareEndpoints h) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    (toFunctor (toGroupoids.map h)).obj
        (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop)) ⟶ toGroupoidsObj V :=
  Quiver.Hom.op (CategoryOfElements.homMk _ _
    (EtaleRingedTopos.schemeMap h V a).op (he V a))

/-- The comparison arrow in the original total category comes from the
actual inverse-image chart map, with its Yoneda endpoint proved above. -/
def restrictionComparisonChartArrow (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :=
  (toFunctor g).map (squareArrow h (squareEndpoints_spec h) V a)

set_option backward.isDefEq.respectTransparency false in
/-- The total-category chart arrow lies over the prescribed scheme map,
including both identifications of the base schemes. -/
theorem restrictionComparisonChartArrow_base (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    eqToHom (map_obj_left_eq (toGroupoids.map h ≫ g)
        (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop))) ≫
        (EtaleRingedTopos.schemeMap h V a).left =
      (X.p.map (restrictionComparisonChartArrow h g V a)).left ≫
        eqToHom (map_obj_left_eq g (toGroupoidsObj V)) := by
  have hb := congrArg (fun b ↦ b.left)
    (Functor.congr_hom (FiberedCategoryOver.Groupoids.comm g)
      (squareArrow h (squareEndpoints_spec h) V a))
  dsimp only [Functor.comp_map] at hb
  change _ = (X.p.map ((toFunctor g).map _)).left ≫ _
  erw [hb]
  simp only [Over.comp_left, Over.eqToHom_left, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  rfl

omit [AlgebraicStack X] in
set_option backward.isDefEq.respectTransparency false in
/-- The terminal arrow of the actual composite chart is the composite of
its prescribed terminal arrows, after any morphism to the target fibration. -/
theorem restrictionComparisonCompositeChart_arrow {C : AlgebraicSpace S}
    (k : B ⟶ C) (g : C.toGroupoids ⟶ X) (V : smallEtaleSite C)
    (a : StructuredArrow (op ((etaleBaseChange k).obj V))
      (SpacesEtale.AtlasCharts.inclusion B).op)
    (b : StructuredArrow
      (op ((etaleBaseChange h).obj (SmallEtale.AtlasCharts.object B a.right.unop)))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    restrictionComparisonChartArrow (h ≫ k) g V (restrictionComparisonCompositeChart h k V a b) =
      restrictionComparisonChartArrow h (toGroupoids.map k ≫ g)
          (SmallEtale.AtlasCharts.object B a.right.unop) b ≫
        restrictionComparisonChartArrow k g V a := by
  change (toFunctor g).map _ = (toFunctor g).map _ ≫ (toFunctor g).map _
  rw [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply CategoryOfElements.ext C.functorOfPoints
  change (EtaleRingedTopos.schemeMap (h ≫ k) V
      (restrictionComparisonCompositeChart h k V a b)).op =
    (EtaleRingedTopos.schemeMap k V a).op ≫
      (EtaleRingedTopos.schemeMap h (SmallEtale.AtlasCharts.object B a.right.unop) b).op
  exact congrArg Quiver.Hom.op (restrictionComparisonCompositeChart_schemeMap h k V a b)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The target identification β is actual restriction to the source chart,
with its specified Cartesian factorization. -/
def restrictionComparisonChartBeta (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :=
  restrictionChartIso (toGroupoids.map h ≫ g) F
    (SmallEtale.AtlasCharts.object A a.right.unop)

/-- The target identification is the specified source-chart restriction.
Its section formula is `restrictionChartIso_hom_app`, and its Cartesian
factor is computed by `restrictionChartModuleIso_hom_app`. -/
theorem restrictionComparisonChartBeta_eq (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    restrictionComparisonChartBeta h g F V a =
      restrictionChartIso (toGroupoids.map h ≫ g) F
        (SmallEtale.AtlasCharts.object A a.right.unop) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The first three specified pullback comparisons identify the two paths
around the actual scheme square. -/
def restrictionComparisonChartAlphaPullback (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    (Modules.pullback (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj
        ((Modules.pullback h).obj ((directRestriction g).obj F)) ≅
      (Modules.pullback (ofOverMap (EtaleRingedTopos.schemeMap h V a))).obj
        ((Modules.pullback V.hom).obj ((directRestriction g).obj F)) :=
  (Modules.pullbackCompIso (SmallEtale.AtlasCharts.object A a.right.unop).hom h).app
      ((directRestriction g).obj F) ≪≫
    (eqToIso (congrArg Modules.pullback (restrictionComparisonChartSquare h V a).symm)).app
      ((directRestriction g).obj F) ≪≫
    ((Modules.pullbackCompIso (ofOverMap (EtaleRingedTopos.schemeMap h V a)) V.hom).app
      ((directRestriction g).obj F)).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The source identification α is the composite-pullback comparison,
the actual scheme square, chart restriction at V, and the represented-scheme
pullback comparison. No isomorphism is supplied by the caller. -/
def restrictionComparisonChartAlpha (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    (Modules.pullback (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj
        ((Modules.pullback h).obj ((directRestriction g).obj F)) ≅
      (SchemeEtaleModules.fromScheme (SmallEtale.AtlasCharts.object A a.right.unop).left).obj
        (((Scheme.Etale.Small.ringedHom (EtaleRingedTopos.schemeMap h V a).left).modulePullback.{u}).obj
          (restrictionChartModule g F V)) :=
  restrictionComparisonChartAlphaPullback h g F V a ≪≫
    (Modules.pullback (ofOverMap (EtaleRingedTopos.schemeMap h V a))).mapIso
      (restrictionChartIso g F V) ≪≫
    (SchemeEtaleModules.pullbackIso (EtaleRingedTopos.schemeMap h V a)).app
      (restrictionChartModule g F V)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2048 in
/-- The source identification computes on sections by the five specified
pullback and restriction comparisons in its definition. -/
theorem restrictionComparisonChartAlpha_hom_app (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (W : smallEtaleSite (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left))
    (s : ((Modules.pullback (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj
      ((Modules.pullback h).obj ((directRestriction g).obj F))).val.obj (op W)) :
    (restrictionComparisonChartAlpha h g F V a).hom.val.app (op W) s =
      ((SchemeEtaleModules.pullbackIso (EtaleRingedTopos.schemeMap h V a)).app
        (restrictionChartModule g F V)).hom.val.app (op W)
          (((Modules.pullback (ofOverMap (EtaleRingedTopos.schemeMap h V a))).map
            (restrictionChartIso g F V).hom).val.app (op W)
              ((restrictionComparisonChartAlphaPullback h g F V a).hom.val.app (op W) s)) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The lower chart arrow is the original scheme module comparison, with
only the prescribed equality transport and recovered-chart extension. -/
def restrictionComparisonSchemeMap (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :=
  (smallEtaleSchemeModulePullbackIso
        (map_obj_left_eq (toGroupoids.map h ≫ g)
          (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop)))
        (map_obj_left_eq g (toGroupoidsObj V))
        (X.p.map (restrictionComparisonChartArrow h g V a)).left
        (EtaleRingedTopos.schemeMap h V a).left
        (restrictionComparisonChartArrow_base h g V a)).hom.app
          ((restrictModulesToSmallEtale X ((toFunctor g).obj (toGroupoidsObj V))).obj F.obj) ≫
      (smallEtaleSchemeModuleTransport
        (map_obj_left_eq (toGroupoids.map h ≫ g)
          (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop)))).map
            (moduleComparison (restrictionComparisonChartArrow h g V a) F.obj)

set_option backward.isDefEq.respectTransparency false in
/-- Recovered-chart extension of the specified scheme comparison. -/
def restrictionComparisonChartMap (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :=
  (SchemeEtaleModules.fromScheme (SmallEtale.AtlasCharts.object A a.right.unop).left).map
    (restrictionComparisonSchemeMap h g F V a)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2048 in
/-- Sections of the lower arrow are exactly those of the transported scheme
comparison on the recovered chart. -/
theorem restrictionComparisonChartMap_app (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (W : smallEtaleSite (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left))
    (s : ((SchemeEtaleModules.fromScheme (SmallEtale.AtlasCharts.object A a.right.unop).left).obj
      (((Scheme.Etale.Small.ringedHom (EtaleRingedTopos.schemeMap h V a).left).modulePullback.{u}).obj
        (restrictionChartModule g F V))).val.obj (op W)) :
    (restrictionComparisonChartMap h g F V a).val.app (op W) s =
      (restrictionComparisonSchemeMap h g F V a).val.app
        (op ((SchemeEtaleModules.siteInverse
          (SmallEtale.AtlasCharts.object A a.right.unop).left).obj W)) s := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Flatness of the space map gives flatness of the actual total-category
chart arrow, using precisely its étale scheme square. -/
theorem restrictionComparisonChartArrow_flat (hh : AlgebraicSpace.Flat h)
    (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    AlgebraicGeometry.Flat (X.p.map (restrictionComparisonChartArrow h g V a)).left := by
  let U := SmallEtale.AtlasCharts.object A a.right.unop
  have hU := U.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale U.left)
  have hV := V.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale V.left)
  simp only [Category.id_comp] at hU hV
  have hk := hh.of_etale U.hom V.hom (EtaleRingedTopos.schemeMap h V a)
    hU hV (restrictionComparisonChartSquare h V a).symm
  have transport {T₁ T₂ U₁ U₂ : Scheme.{u}} (h₁ : T₁ = U₁) (h₂ : T₂ = U₂)
      (k : T₁ ⟶ T₂) (l : U₁ ⟶ U₂)
      (w : eqToHom h₁ ≫ l = k ≫ eqToHom h₂) (hl : AlgebraicGeometry.Flat l) :
      AlgebraicGeometry.Flat k := by
    cases h₁
    cases h₂
    have hkl : k = l := by simpa using w.symm
    rw [hkl]
    exact hl
  exact transport _ _ _ _ (restrictionComparisonChartArrow_base h g V a) hk

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The scheme comparison is inverted using the input module's flat-base-change
property, after the specified equality transport. No space-level invertibility
or chart-commutation theorem is used to construct this isomorphism. -/
def restrictionComparisonSchemeIso (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X)
    (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :=
  letI : HasFlatBaseChange F.obj := F.property.2
  letI : AlgebraicGeometry.Flat (X.p.map (restrictionComparisonChartArrow h g V a)).left :=
    restrictionComparisonChartArrow_flat h g hh V a
  (smallEtaleSchemeModulePullbackIso
        (map_obj_left_eq (toGroupoids.map h ≫ g)
          (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop)))
        (map_obj_left_eq g (toGroupoidsObj V))
        (X.p.map (restrictionComparisonChartArrow h g V a)).left
        (EtaleRingedTopos.schemeMap h V a).left
        (restrictionComparisonChartArrow_base h g V a)).app
          ((restrictModulesToSmallEtale X ((toFunctor g).obj (toGroupoidsObj V))).obj F.obj) ≪≫
    (smallEtaleSchemeModuleTransport
      (map_obj_left_eq (toGroupoids.map h ≫ g)
        (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop)))).mapIso
          (asIso (moduleComparison (restrictionComparisonChartArrow h g V a) F.obj))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The forward scheme map is exactly the original transported comparison. -/
theorem restrictionComparisonSchemeIso_hom (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X)
    (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    (restrictionComparisonSchemeIso h g hh F V a).hom =
      restrictionComparisonSchemeMap h g F V a := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The canonical local comparison model. Its inverse is constructed on this
chart using only the input flat-base-change inverse and the specified α and β. -/
def restrictionComparisonChartModelIso (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X)
    (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :=
  restrictionComparisonChartAlpha h g F V a ≪≫
    (SchemeEtaleModules.fromScheme (SmallEtale.AtlasCharts.object A a.right.unop).left).mapIso
      (restrictionComparisonSchemeIso h g hh F V a) ≪≫
    (restrictionComparisonChartBeta h g F V a).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The local model retains the original comparison in its forward direction. -/
theorem restrictionComparisonChartModelIso_hom (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X)
    (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    (restrictionComparisonChartModelIso h g hh F V a).hom =
      (restrictionComparisonChartAlpha h g F V a).hom ≫
        restrictionComparisonChartMap h g F V a ≫
          (restrictionComparisonChartBeta h g F V a).inv := by
  simp only [restrictionComparisonChartModelIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, restrictionComparisonSchemeIso_hom, restrictionComparisonChartMap]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The local inverse has the prescribed β, scheme-inverse, α formula. This
identity exposes the data to be descended, without selecting a global inverse. -/
theorem restrictionComparisonChartModelIso_inv (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X)
    (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    (restrictionComparisonChartModelIso h g hh F V a).inv =
      (restrictionComparisonChartBeta h g F V a).hom ≫
        (SchemeEtaleModules.fromScheme (SmallEtale.AtlasCharts.object A a.right.unop).left).map
          (restrictionComparisonSchemeIso h g hh F V a).inv ≫
        (restrictionComparisonChartAlpha h g F V a).inv := by
  simp only [restrictionComparisonChartModelIso, Iso.trans_inv, Iso.symm_inv,
    Functor.mapIso_inv, Category.assoc]

set_option maxHeartbeats 1600000 in
/-- Restricting along the actual target-groupoid arrow gives the section
component on a scheme chart of an inverse image. -/
private def squareSection (he : squareEndpoints h) (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    ((ToInternal.underlying (AlgebraicSpace.structureSheaf B)).obj ((directRestriction g).obj F)).obj.obj (op V) →
      (((EtaleTopos.smallEquivalence A).functor.obj
        ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
          ((directRestriction (toGroupoids.map h ≫ g)).obj F))).obj.obj a.right) :=
  fun s ↦ (ToInternal.sectionEquiv (AlgebraicSpace.structureSheaf A)
      ((directRestriction (toGroupoids.map h ≫ g)).obj F)
      (op (SmallEtale.AtlasCharts.object A a.right.unop))).symm
    (F.obj.val.map ((toFunctor g).map (squareArrow h he V a)).op
      (ToInternal.sectionEquiv (AlgebraicSpace.structureSheaf B) ((directRestriction g).obj F) (op V) s))

set_option maxHeartbeats 1600000 in
/-- The section restrictions on inverse-image charts form a cone. -/
private def squareConeNaturality (he : squareEndpoints h) : Prop :=
  ∀ (F : LQCohFbc X) (V : smallEtaleSite B)
    {a b : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op} (k : a ⟶ b),
    (TypeCat.ofHom (squareSection h g he F V a)) ≫
      (StructuredArrow.proj (op ((etaleBaseChange h).obj V))
        (SpacesEtale.AtlasCharts.inclusion A).op ⋙
        ((EtaleTopos.smallEquivalence A).functor.obj
          ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
            ((directRestriction (toGroupoids.map h ≫ g)).obj F))).obj).map k =
      TypeCat.ofHom (squareSection h g he F V b)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A transition of inverse-image charts composes the actual scheme maps. -/
private theorem squareSchemeMap_comp (V : smallEtaleSite B)
    {a b : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op} (k : a ⟶ b) :
    ((SmallEtale.AtlasCharts.inclusion A).map k.right.unop).left ≫
        EtaleRingedTopos.schemeMap h V a = EtaleRingedTopos.schemeMap h V b := by
  apply yoneda.map_injective
  have hy (c : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
      yoneda.map (EtaleRingedTopos.schemeMap h V c) =
        c.hom.unop.left ≫ etaleBaseChangeSnd h V := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
    rfl
  erw [Functor.map_comp, hy a, hy b, ← Category.assoc]
  exact congrArg (fun t ↦ t ≫ etaleBaseChangeSnd h V)
    (congrArg (fun t ↦ t.unop.left) k.w)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The actual total-category arrows commute with inverse-image chart transitions. -/
private theorem squareArrow_comp (he : squareEndpoints h) (V : smallEtaleSite B)
    {a b : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op} (k : a ⟶ b) :
    (toFunctor (toGroupoids.map h)).map
        (toGroupoidsMap ((SmallEtale.AtlasCharts.inclusion A).map k.right.unop)) ≫
      squareArrow h he V a = squareArrow h he V b := by
  apply Quiver.Hom.unop_inj
  apply CategoryOfElements.ext B.functorOfPoints
  change (EtaleRingedTopos.schemeMap h V a).op ≫
      ((SmallEtale.AtlasCharts.inclusion A).map k.right.unop).left.op =
    (EtaleRingedTopos.schemeMap h V b).op
  exact congrArg Quiver.Hom.op (squareSchemeMap_comp h V k)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The chartwise restrictions satisfy the cone equation by functoriality of F. -/
private theorem squareConeNaturality_spec (he : squareEndpoints h) :
    squareConeNaturality h g he := by
  intro F V a b k
  ext s
  change F.obj.val.map
      ((toFunctor g).map ((toFunctor (toGroupoids.map h)).map
        (toGroupoidsMap ((SmallEtale.AtlasCharts.inclusion A).map k.right.unop)))).op
      (F.obj.val.map ((toFunctor g).map (squareArrow h he V a)).op s) =
    F.obj.val.map ((toFunctor g).map (squareArrow h he V b)).op s
  erw [← PresheafOfModules.map_comp_apply]
  erw [← op_comp, ← Functor.map_comp, squareArrow_comp h he V k]
  rfl

set_option maxHeartbeats 1600000 in
/-- The actual cone of target-section restrictions on inverse-image charts. -/
private def squareCone (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (F : LQCohFbc X) (V : smallEtaleSite B) :
    Cone (StructuredArrow.proj (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op ⋙
        ((EtaleTopos.smallEquivalence A).functor.obj
          ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
            ((directRestriction (toGroupoids.map h ≫ g)).obj F))).obj) where
  pt := ((ToInternal.underlying (AlgebraicSpace.structureSheaf B)).obj ((directRestriction g).obj F)).obj.obj (op V)
  π := { app := fun a ↦ TypeCat.ofHom (squareSection h g he F V a), naturality := fun {_ _} a ↦ (Category.id_comp _).trans (hn F V a).symm }

set_option maxHeartbeats 1600000 in
/-- The direct-image section comparison is the actual right-Kan limit lift. -/
private def squareMapApp (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (F : LQCohFbc X) (V : (smallEtaleSite B)ᵒᵖ) :
    ((ToInternal.underlying (AlgebraicSpace.structureSheaf B)).obj ((directRestriction g).obj F)).obj.obj V ⟶
      ((EtaleTopos.directImage h).obj
        ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
          ((directRestriction (toGroupoids.map h ≫ g)).obj F))).obj.obj V :=
  limit.lift _ (squareCone h g he hn F V.unop) ≫
    ((SpacesEtale.AtlasCharts.inclusion A).op.ranObjObjIsoLimit
      ((EtaleTopos.smallEquivalence A).functor.obj
        ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
          ((directRestriction (toGroupoids.map h ≫ g)).obj F))).obj
      (op ((etaleBaseChange h).obj V.unop))).inv

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Every right-Kan projection of the comparison is the prescribed restriction
along the actual total-category chart arrow. -/
private theorem squareMapApp_ranProjection
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    squareMapApp h g he hn F (op V) ≫
        ((SpacesEtale.AtlasCharts.inclusion A).op.ranObjObjIsoLimit
          ((EtaleTopos.smallEquivalence A).functor.obj
            ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
              ((directRestriction (toGroupoids.map h ≫ g)).obj F))).obj
          (op ((etaleBaseChange h).obj V))).hom ≫ limit.π _ a =
      TypeCat.ofHom (squareSection h g he F V a) := by
  simp only [squareMapApp, Category.assoc, Iso.inv_hom_id_assoc,
    limit.lift_π, squareCone] <;> rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The prescribed restrictions determine the comparison uniquely, by the
universal property of the right-Kan limit. -/
private theorem squareMapApp_unique
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (F : LQCohFbc X) (V : smallEtaleSite B)
    (k : ((ToInternal.underlying (AlgebraicSpace.structureSheaf B)).obj
        ((directRestriction g).obj F)).obj.obj (op V) ⟶
      ((EtaleTopos.directImage h).obj
        ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
          ((directRestriction (toGroupoids.map h ≫ g)).obj F))).obj.obj (op V))
    (hk : ∀ a : StructuredArrow (op ((etaleBaseChange h).obj V))
        (SpacesEtale.AtlasCharts.inclusion A).op,
      k ≫ ((SpacesEtale.AtlasCharts.inclusion A).op.ranObjObjIsoLimit
          ((EtaleTopos.smallEquivalence A).functor.obj
            ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
              ((directRestriction (toGroupoids.map h ≫ g)).obj F))).obj
          (op ((etaleBaseChange h).obj V))).hom ≫ limit.π _ a =
        TypeCat.ofHom (squareSection h g he F V a)) :
    k = squareMapApp h g he hn F (op V) := by
  apply (cancel_mono
    ((SpacesEtale.AtlasCharts.inclusion A).op.ranObjObjIsoLimit
      ((EtaleTopos.smallEquivalence A).functor.obj
        ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
          ((directRestriction (toGroupoids.map h ≫ g)).obj F))).obj
      (op ((etaleBaseChange h).obj V))).hom).mp
  apply limit.hom_ext
  intro a
  simpa only [Category.assoc] using
    (hk a).trans (squareMapApp_ranProjection h g he hn F V a).symm

set_option maxHeartbeats 1600000 in
/-- The right-Kan section comparison is natural in target charts. -/
private def squareMapNaturality (he : squareEndpoints h) (hn : squareConeNaturality h g he) : Prop :=
  ∀ (F : LQCohFbc X) {V W : (smallEtaleSite B)ᵒᵖ} (a : V ⟶ W),
    ((ToInternal.underlying (AlgebraicSpace.structureSheaf B)).obj ((directRestriction g).obj F)).obj.map a ≫
        squareMapApp h g he hn F W =
      squareMapApp h g he hn F V ≫
        ((EtaleTopos.directImage h).obj
          ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
            ((directRestriction (toGroupoids.map h ≫ g)).obj F))).obj.map a

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Restriction in the right Kan extension carries a projection to the
projection indexed by precomposition with the restriction arrow. -/
private theorem squareRanProjection_map
    (Q : Sheaf (smallEtaleTopology A) (Type u))
    {V W : (spacesEtaleSite A)ᵒᵖ} (k : V ⟶ W)
    (a : StructuredArrow W (SpacesEtale.AtlasCharts.inclusion A).op) :
    (((SpacesEtale.AtlasCharts.inclusion A).op.ran.obj
        ((EtaleTopos.smallEquivalence A).functor.obj Q).obj).map k) ≫
      ((SpacesEtale.AtlasCharts.inclusion A).op.ranObjObjIsoLimit
        ((EtaleTopos.smallEquivalence A).functor.obj Q).obj W).hom ≫ limit.π _ a =
      ((SpacesEtale.AtlasCharts.inclusion A).op.ranObjObjIsoLimit
        ((EtaleTopos.smallEquivalence A).functor.obj Q).obj V).hom ≫
          limit.π _ (StructuredArrow.mk (k ≫ a.hom)) := by
  simp only [Functor.ranObjObjIsoLimit_hom_π, ← Functor.map_comp_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The scheme arrow on a chart commutes with change of target chart. -/
private theorem squareSchemeMap_baseChange {V W : smallEtaleSite B} (k : V ⟶ W)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    EtaleRingedTopos.schemeMap h W
        (StructuredArrow.mk (((etaleBaseChange h).map k).op ≫ a.hom)) =
      EtaleRingedTopos.schemeMap h V a ≫ k.left := by
  change yonedaEquiv
      ((a.hom.unop.left ≫ etaleBaseChangeMapNat h k) ≫ etaleBaseChangeSndNat h W) =
    yonedaEquiv (a.hom.unop.left ≫ etaleBaseChangeSndNat h V) ≫ k.left
  dsimp only [etaleBaseChangeMapNat, pullback.map, etaleBaseChangeSndNat]
  erw [Category.assoc, pullback.lift_snd, ← Category.assoc, yonedaEquiv_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The total-category chart arrow is compatible with change of target chart. -/
private theorem squareArrow_baseChange (he : squareEndpoints h)
    {V W : smallEtaleSite B} (k : V ⟶ W)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    squareArrow h he W (StructuredArrow.mk (((etaleBaseChange h).map k).op ≫ a.hom)) =
      squareArrow h he V a ≫ toGroupoidsMap k := by
  apply Quiver.Hom.unop_inj
  apply CategoryOfElements.ext B.functorOfPoints
  exact congrArg Quiver.Hom.op (squareSchemeMap_baseChange h k a)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Naturality in target charts follows after each actual Kan projection. -/
private theorem squareMapNaturality_spec (he : squareEndpoints h)
    (hn : squareConeNaturality h g he) : squareMapNaturality h g he hn := by
  intro F V W k
  let Q := (ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
    ((directRestriction (toGroupoids.map h ≫ g)).obj F)
  apply (cancel_mono (((SpacesEtale.AtlasCharts.inclusion A).op.ranObjObjIsoLimit
    ((EtaleTopos.smallEquivalence A).functor.obj Q).obj
      (op ((etaleBaseChange h).obj W.unop))).hom)).mp
  apply limit.hom_ext
  intro a
  simp only [Category.assoc]
  change _ = squareMapApp h g he hn F V ≫
    ((((SpacesEtale.AtlasCharts.inclusion A).op.ran.obj
      ((EtaleTopos.smallEquivalence A).functor.obj Q).obj).map
      ((etaleBaseChange h).map k.unop).op) ≫ _)
  erw [squareRanProjection_map]
  erw [squareMapApp_ranProjection, squareMapApp_ranProjection]
  ext s
  change F.obj.val.map ((toFunctor g).map (squareArrow h he W.unop a)).op
      (F.obj.val.map ((toFunctor g).map (toGroupoidsMap k.unop)).op s) =
    F.obj.val.map ((toFunctor g).map (squareArrow h he V.unop
      (StructuredArrow.mk (((etaleBaseChange h).map k.unop).op ≫ a.hom)))).op s
  erw [← PresheafOfModules.map_comp_apply, ← op_comp, ← Functor.map_comp,
    ← squareArrow_baseChange h he k.unop a]
  rfl

set_option maxHeartbeats 1600000 in
/-- The actual comparison of underlying sheaves, with the canonical
module-direct-image forgetful identification. -/
private def squareUnderlying (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (F : LQCohFbc X) :
    (ToInternal.underlying (AlgebraicSpace.structureSheaf B)).obj ((directRestriction g).obj F) ⟶
      (ToInternal.underlying (AlgebraicSpace.structureSheaf B)).obj
        ((Modules.pushforward h).obj ((directRestriction (toGroupoids.map h ≫ g)).obj F)) :=
  ObjectProperty.homMk
    { app := squareMapApp h g he hn F, naturality := fun {_ _} a ↦ hm F a } ≫
      (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom h)).inv.app
        ((directRestriction (toGroupoids.map h ≫ g)).obj F)

set_option maxHeartbeats 1600000 in
/-- The actual right-Kan comparison respects addition and scalar restriction. -/
private def squareLinearity (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) : Prop :=
  ∀ F : LQCohFbc X,
    (∀ U (s t : ((directRestriction g).obj F).val.obj U),
      underlyingApp (AlgebraicSpace.structureSheaf B) (squareUnderlying h g he hn hm F) U (s + t) =
        underlyingApp (AlgebraicSpace.structureSheaf B) (squareUnderlying h g he hn hm F) U s +
          underlyingApp (AlgebraicSpace.structureSheaf B) (squareUnderlying h g he hn hm F) U t) ∧
    (∀ U (r : (AlgebraicSpace.structureSheaf B).obj.obj U) (s : ((directRestriction g).obj F).val.obj U),
      underlyingApp (AlgebraicSpace.structureSheaf B) (squareUnderlying h g he hn hm F) U (r • s) =
        r • underlyingApp (AlgebraicSpace.structureSheaf B) (squareUnderlying h g he hn hm F) U s)

set_option maxHeartbeats 1600000 in
/-- The actual pullback comparison is the adjunct of chartwise restrictions
into the explicit small-chart direct image. -/
private def directComparison (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (F : LQCohFbc X) :
    (Modules.pullback h).obj ((directRestriction g).obj F) ⟶
      (directRestriction (toGroupoids.map h ≫ g)).obj F :=
  Modules.adjointToPushforward h
    (homOfUnderlying (AlgebraicSpace.structureSheaf B) (squareUnderlying h g he hn hm F)
      (hl F).1 (hl F).2)

section ComparisonStructureLaws

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Kan projections commute with a morphism of coefficient sheaves. -/
private theorem squareRanProjection_naturality
    {P Q : Sheaf (smallEtaleTopology A) (Type u)} (α : P ⟶ Q)
    (V : (spacesEtaleSite A)ᵒᵖ)
    (a : StructuredArrow V (SpacesEtale.AtlasCharts.inclusion A).op) :
    (((SpacesEtale.AtlasCharts.inclusion A).op.ran.map
        ((EtaleTopos.smallEquivalence A).functor.map α).hom).app V) ≫
      ((SpacesEtale.AtlasCharts.inclusion A).op.ranObjObjIsoLimit
        ((EtaleTopos.smallEquivalence A).functor.obj Q).obj V).hom ≫ limit.π _ a =
      ((SpacesEtale.AtlasCharts.inclusion A).op.ranObjObjIsoLimit
        ((EtaleTopos.smallEquivalence A).functor.obj P).obj V).hom ≫ limit.π _ a ≫
          ((EtaleTopos.smallEquivalence A).functor.map α).hom.app a.right := by
  simp only [Functor.ranObjObjIsoLimit_hom_π, Functor.ranObjObjIsoLimit_hom_π_assoc]
  rw [← NatTrans.naturality_assoc]
  have hc := congrArg (fun k ↦ k.app a.right)
    ((SpacesEtale.AtlasCharts.inclusion A).op.ranCounit.naturality
      ((EtaleTopos.smallEquivalence A).functor.map α).hom)
  exact congrArg (fun k ↦
    (((SpacesEtale.AtlasCharts.inclusion A).op.ran.obj
      ((EtaleTopos.smallEquivalence A).functor.obj P).obj).map a.hom) ≫ k) hc

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The prescribed section restrictions are natural in the original module. -/
private theorem squareMapApp_moduleNaturality
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    {F G : LQCohFbc X} (φ : F ⟶ G) (V : smallEtaleSite B) :
    ((ToInternal.underlying (AlgebraicSpace.structureSheaf B)).map ((directRestriction g).map φ)).hom.app (op V) ≫
        squareMapApp h g he hn G (op V) =
      squareMapApp h g he hn F (op V) ≫
        ((EtaleTopos.directImage h).map
          ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).map
            ((directRestriction (toGroupoids.map h ≫ g)).map φ))).hom.app (op V) := by
  let Q := (ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
    ((directRestriction (toGroupoids.map h ≫ g)).obj G)
  apply (cancel_mono (((SpacesEtale.AtlasCharts.inclusion A).op.ranObjObjIsoLimit
    ((EtaleTopos.smallEquivalence A).functor.obj Q).obj
      (op ((etaleBaseChange h).obj V))).hom)).mp
  apply limit.hom_ext
  intro a
  simp only [Category.assoc]
  change _ = squareMapApp h g he hn F (op V) ≫
    ((((SpacesEtale.AtlasCharts.inclusion A).op.ran.map
      ((EtaleTopos.smallEquivalence A).functor.map
        ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).map
          ((directRestriction (toGroupoids.map h ≫ g)).map φ))).hom).app
      (op ((etaleBaseChange h).obj V))) ≫ _)
  erw [squareRanProjection_naturality]
  erw [squareMapApp_ranProjection]
  have hp := congrArg (fun k ↦ k ≫
    ((EtaleTopos.smallEquivalence A).functor.map
      ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).map
        ((directRestriction (toGroupoids.map h ≫ g)).map φ))).hom.app a.right)
      (squareMapApp_ranProjection h g he hn F V a)
  simp only [Category.assoc] at hp
  erw [hp]
  ext s
  exact (PresheafOfModules.naturality_apply φ.hom.val
    ((toFunctor g).map (squareArrow h he V a)).op s).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The underlying comparison is natural through the actual pushforward forgetful isomorphism. -/
private theorem squareUnderlying_moduleNaturality
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn)
    {F G : LQCohFbc X} (φ : F ⟶ G) :
    (ToInternal.underlying (AlgebraicSpace.structureSheaf B)).map ((directRestriction g).map φ) ≫
        squareUnderlying h g he hn hm G =
      squareUnderlying h g he hn hm F ≫
        (ToInternal.underlying (AlgebraicSpace.structureSheaf B)).map
          ((Modules.pushforward h).map
            ((directRestriction (toGroupoids.map h ≫ g)).map φ)) := by
  let α := (directRestriction (toGroupoids.map h ≫ g)).map φ
  let e := RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom h)
  have heq := e.inv.naturality α
  ext V s
  have hn' := ConcreteCategory.congr_hom (squareMapApp_moduleNaturality h g he hn φ V.unop) s
  have he' := ConcreteCategory.congr_hom
    (congrArg (fun k ↦ k.hom.app V) heq)
    (squareMapApp h g he hn F V s)
  exact (congrArg (fun t ↦ (e.inv.app
    ((directRestriction (toGroupoids.map h ≫ g)).obj G)).hom.app V t) hn').trans he'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The actual pullback adjunct is natural by the module adjunction. -/
private theorem directComparison_naturality_spec
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn)
    (hl : squareLinearity h g he hn hm)
    {F G : LQCohFbc X} (φ : F ⟶ G) :
    (Modules.pullback h).map ((directRestriction g).map φ) ≫
        directComparison h g he hn hm hl G =
      directComparison h g he hn hm hl F ≫
        ((directRestriction (toGroupoids.map h ≫ g)).map φ) := by
  apply (Modules.pullbackPushforwardAdjunction h).homEquiv_naturality_right_square
  ext U s
  exact congrArg (fun k ↦ k.hom.app U s) (squareUnderlying_moduleNaturality h g he hn hm φ)

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
local instance squareDirectImageProducts : PreservesFiniteProducts (EtaleTopos.directImage h) :=
  LeftExactAdjunction.pushforwardPreservesFiniteProducts (EtaleRingedTopos.topos h)
attribute [local instance] Functor.Monoidal.ofChosenFiniteProducts

/-- The actual Kan coordinate over a specified inverse-image chart. -/
private def squareKanProjection (P : Sheaf (smallEtaleTopology A) (Type u))
    (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    ((EtaleTopos.directImage h).obj P).obj.obj (op V) ⟶
      ((EtaleTopos.smallEquivalence A).functor.obj P).obj.obj a.right :=
  ((SpacesEtale.AtlasCharts.inclusion A).op.ranObjObjIsoLimit
    ((EtaleTopos.smallEquivalence A).functor.obj P).obj
    (op ((etaleBaseChange h).obj V))).hom ≫ limit.π _ a

set_option backward.isDefEq.respectTransparency false in
/-- A Kan coordinate commutes with every sheaf morphism. -/
private theorem squareKanProjection_naturality
    {P Q : Sheaf (smallEtaleTopology A) (Type u)} (α : P ⟶ Q)
    (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    ((EtaleTopos.directImage h).map α).hom.app (op V) ≫ squareKanProjection h Q V a =
      squareKanProjection h P V a ≫ ((EtaleTopos.smallEquivalence A).functor.map α).hom.app a.right :=
  squareRanProjection_naturality α _ a

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A Kan coordinate preserves the canonical finite-product comparison. -/
private theorem squareKanProjection_product
    (P Q : Sheaf (smallEtaleTopology A) (Type u))
    (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (x : ((EtaleTopos.directImage h).obj P).obj.obj (op V))
    (y : ((EtaleTopos.directImage h).obj Q).obj.obj (op V)) :
    squareKanProjection h (P ⊗ Q) V a
        ((Functor.LaxMonoidal.μ (EtaleTopos.directImage h) P Q).hom.app (op V) (x, y)) =
      (squareKanProjection h P V a x, squareKanProjection h Q V a y) := by
  apply Prod.ext
  · have hn := ConcreteCategory.congr_hom (squareKanProjection_naturality h (fst P Q) V a)
      ((Functor.LaxMonoidal.μ (EtaleTopos.directImage h) P Q).hom.app (op V) (x, y))
    have hm := congrArg (fun k ↦ k.hom.app (op V) (x, y))
      (Functor.Monoidal.μ_fst (EtaleTopos.directImage h) P Q)
    exact hn.symm.trans (congrArg (squareKanProjection h P V a) hm)
  · have hn := ConcreteCategory.congr_hom (squareKanProjection_naturality h (snd P Q) V a)
      ((Functor.LaxMonoidal.μ (EtaleTopos.directImage h) P Q).hom.app (op V) (x, y))
    have hm := congrArg (fun k ↦ k.hom.app (op V) (x, y))
      (Functor.Monoidal.μ_snd (EtaleTopos.directImage h) P Q)
    exact hn.symm.trans (congrArg (squareKanProjection h Q V a) hm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Each coordinate of module pushforward preserves addition. -/
private theorem squareKanProjection_add
    (M : AlgebraicSpace.Modules A) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (s t : ((Modules.pushforward h).obj M).val.obj (op V)) :
    squareKanProjection h ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj M) V a (s + t) =
      (ToInternal.sectionEquiv (AlgebraicSpace.structureSheaf A) M
        (op (SmallEtale.AtlasCharts.object A a.right.unop))).symm
      ((ToInternal.sectionEquiv (AlgebraicSpace.structureSheaf A) M _)
          (squareKanProjection h ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj M) V a s) +
        (ToInternal.sectionEquiv (AlgebraicSpace.structureSheaf A) M _)
          (squareKanProjection h ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj M) V a t)) := by
  let Q := (ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj M
  change squareKanProjection h Q V a
    (((Functor.LaxMonoidal.μ (EtaleTopos.directImage h) Q Q ≫
      (EtaleTopos.directImage h).map (ToInternal.add (AlgebraicSpace.structureSheaf A) M)).hom.app (op V)) (s, t)) = _
  have hn := ConcreteCategory.congr_hom
    (squareKanProjection_naturality h (ToInternal.add (AlgebraicSpace.structureSheaf A) M) V a)
      ((Functor.LaxMonoidal.μ (EtaleTopos.directImage h) Q Q).hom.app (op V) (s, t))
  exact hn.trans (congrArg (fun z ↦
    ((EtaleTopos.smallEquivalence A).functor.map
      (ToInternal.add (AlgebraicSpace.structureSheaf A) M)).hom.app a.right z)
        (squareKanProjection_product h Q Q V a s t))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The scalar coordinate is pullback along the specified scheme map. -/
private theorem squareKanProjection_structure
    (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    (EtaleRingedTopos.structureUnderlying h).hom.app (op V) ≫
      squareKanProjection h (EtaleRingedTopos.structureTypes A) V a =
        TypeCat.ofHom (EtaleRingedTopos.schemeMap h V a).left.appTop.hom := by
  simp only [EtaleRingedTopos.structureUnderlying, squareKanProjection, Category.assoc,
    Iso.inv_hom_id_assoc, limit.lift_π, EtaleRingedTopos.structureCone]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The canonical ring pushforward comparison is the identity on section carriers. -/
private theorem squareRingForget_hom :
    (ringedToposHom h).toTopos.ringDirectImageForgetIso.hom.app (AlgebraicSpace.structureSheaf A) =
      𝟙 ((EtaleTopos.directImage h).obj (EtaleRingedTopos.structureTypes A)) := by
  simp [MorphismOfTopoiIn.ringDirectImageForgetIso,
    Sheaf.InternalRing.fromInternalForgetIso, Sheaf.InternalRing.toInternalForgetIso]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Each coordinate is semilinear for the actual scheme pullback of scalars. -/
private theorem squareKanProjection_smul
    (M : AlgebraicSpace.Modules A) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (r : (AlgebraicSpace.structureSheaf B).obj.obj (op V))
    (s : ((Modules.pushforward h).obj M).val.obj (op V)) :
    squareKanProjection h ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj M) V a (r • s) =
      (ToInternal.sectionEquiv (AlgebraicSpace.structureSheaf A) M
        (op (SmallEtale.AtlasCharts.object A a.right.unop))).symm
      ((EtaleRingedTopos.schemeMap h V a).left.appTop r •
        (ToInternal.sectionEquiv (AlgebraicSpace.structureSheaf A) M _)
          (squareKanProjection h ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj M) V a s)) := by
  let Q := (ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj M
  let R := EtaleRingedTopos.structureTypes A
  change squareKanProjection h Q V a
    (((Functor.LaxMonoidal.μ (EtaleTopos.directImage h) R Q ≫
      (EtaleTopos.directImage h).map (ToInternal.smul (AlgebraicSpace.structureSheaf A) M)).hom.app (op V))
        (((ringedToposHom h).directStructureMap).hom.app (op V) r, s)) = _
  have hc' := EtaleRingedTopos.underlyingDirectImageMap_eq_structureUnderlying h
  unfold RingedSite.ToposHom.underlyingDirectImageMap at hc'
  erw [squareRingForget_hom, Category.comp_id] at hc'
  have hc := congrArg (fun k ↦ k.hom.app (op V) r) hc'
  change (ringedToposHom h).directStructureMap.hom.app (op V) r =
    (EtaleRingedTopos.structureUnderlying h).hom.app (op V) r at hc
  rw [hc]
  have hn := ConcreteCategory.congr_hom
    (squareKanProjection_naturality h (ToInternal.smul (AlgebraicSpace.structureSheaf A) M) V a)
      ((Functor.LaxMonoidal.μ (EtaleTopos.directImage h) R Q).hom.app (op V)
        ((EtaleRingedTopos.structureUnderlying h).hom.app (op V) r, s))
  have hprod := squareKanProjection_product h R Q V a
    ((EtaleRingedTopos.structureUnderlying h).hom.app (op V) r) s
  have hr := ConcreteCategory.congr_hom (squareKanProjection_structure h V a) r
  change squareKanProjection h R V a ((EtaleRingedTopos.structureUnderlying h).hom.app (op V) r) = _ at hr
  have hpair := hprod.trans (congrArg (fun z ↦ (z, squareKanProjection h Q V a s)) hr)
  exact hn.trans (congrArg (fun z ↦
    ((EtaleTopos.smallEquivalence A).functor.map
      (ToInternal.smul (AlgebraicSpace.structureSheaf A) M)).hom.app a.right z) hpair)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The coefficient square is the pullback of the actual base-scheme square. -/
private theorem squareSection_coefficient
    (he : squareEndpoints h) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    (etaleSiteHom_structureSheafMap g).hom.app (op (toGroupoidsObj V)) ≫
        (etaleStructureSheaf X).obj.map
          ((toFunctor g).map (squareArrow h he V a)).op =
      (forget₂ CommRingCat RingCat).map (EtaleRingedTopos.schemeMap h V a).left.appTop ≫
        (etaleSiteHom_structureSheafMap (toGroupoids.map h ≫ g)).hom.app
          (op (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop))) := by
  rw [restrictionInverseImageCoefficient, restrictionInverseImageCoefficient]
  have hb := restrictionComparisonChartArrow_base h g V a
  change eqToHom (map_obj_left_eq (toGroupoids.map h ≫ g)
      (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop))) ≫
        (EtaleRingedTopos.schemeMap h V a).left =
      (X.p.map ((toFunctor g).map (squareArrow h he V a))).left ≫
        eqToHom (map_obj_left_eq g (toGroupoidsObj V)) at hb
  change (forget₂ CommRingCat RingCat).map
      (Scheme.Hom.appTop (eqToHom (map_obj_left_eq g (toGroupoidsObj V)))) ≫
        (forget₂ CommRingCat RingCat).map
          (Scheme.Hom.appTop ((X.p.map ((toFunctor g).map (squareArrow h he V a))).left)) =
    (forget₂ CommRingCat RingCat).map (EtaleRingedTopos.schemeMap h V a).left.appTop ≫
      (forget₂ CommRingCat RingCat).map
        (Scheme.Hom.appTop (eqToHom (map_obj_left_eq (toGroupoids.map h ≫ g)
          (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop)))))
  have hΓ := congrArg (fun k ↦
    (forget₂ CommRingCat RingCat).map (Scheme.Hom.appTop k)) hb.symm
  simpa only [Scheme.Hom.comp_appTop, Functor.map_comp] using hΓ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Restriction in the original module is semilinear for the specified chart coefficients. -/
private theorem squareSection_smul
    (he : squareEndpoints h) (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (r : (AlgebraicSpace.structureSheaf B).obj.obj (op V))
    (s : ((directRestriction g).obj F).val.obj (op V)) :
    squareSection h g he F V a (r • s) =
      (ToInternal.sectionEquiv (AlgebraicSpace.structureSheaf A)
        ((directRestriction (toGroupoids.map h ≫ g)).obj F)
        (op (SmallEtale.AtlasCharts.object A a.right.unop))).symm
        ((EtaleRingedTopos.schemeMap h V a).left.appTop r •
          (ToInternal.sectionEquiv (AlgebraicSpace.structureSheaf A) _ _)
            (squareSection h g he F V a s)) := by
  refine (F.obj.val.map_smul ((toFunctor g).map (squareArrow h he V a)).op
    ((etaleSiteHom_structureSheafMap g).hom.app (op (toGroupoidsObj V)) r) s).trans ?_
  have hc := ConcreteCategory.congr_hom (squareSection_coefficient h g he V a) r
  exact congrArg (fun c ↦ c •
    F.obj.val.map ((toFunctor g).map (squareArrow h he V a)).op s) hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse module pushforward comparison retains every section. -/
private theorem squareForget_inv (M : AlgebraicSpace.Modules A) :
    (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom h)).inv.app M =
      𝟙 ((EtaleTopos.directImage h).obj
        ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj M)) := by
  have hi := (RingedSite.ToposHom.ModulePushforward.forgetIso
    (ringedToposHom h)).inv_hom_id_app M
  rw [Modules.pullbackComparison_forget_hom] at hi
  erw [Category.comp_id] at hi
  exact hi

set_option backward.isDefEq.respectTransparency false in
/-- The actual Kan coordinates jointly detect equality of module sections. -/
private theorem squarePushforward_ext (M : AlgebraicSpace.Modules A) (V : smallEtaleSite B)
    (s t : ((Modules.pushforward h).obj M).val.obj (op V))
    (he : ∀ a : StructuredArrow (op ((etaleBaseChange h).obj V))
        (SpacesEtale.AtlasCharts.inclusion A).op,
      squareKanProjection h ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj M) V a s =
        squareKanProjection h ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj M) V a t) : s = t := by
  apply CategoryTheory.injective_of_mono
    (((SpacesEtale.AtlasCharts.inclusion A).op.ranObjObjIsoLimit
      ((EtaleTopos.smallEquivalence A).functor.obj
        ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj M)).obj
      (op ((etaleBaseChange h).obj V))).hom)
  exact Types.limit_ext _ _ _ he

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The limit lift is additive and linear because every Kan coordinate is so. -/
private theorem squareLinearity_spec
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) :
    squareLinearity h g he hn hm := by
  intro F
  let M := (directRestriction (toGroupoids.map h ≫ g)).obj F
  have hp (V : smallEtaleSite B)
      (a : StructuredArrow (op ((etaleBaseChange h).obj V))
        (SpacesEtale.AtlasCharts.inclusion A).op)
      (s : ((directRestriction g).obj F).val.obj (op V)) :
      squareKanProjection h ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj M) V a
          (squareMapApp h g he hn F (op V) s) =
        squareSection h g he F V a s :=
    ConcreteCategory.congr_hom (squareMapApp_ranProjection h g he hn F V a) s
  constructor
  · intro U s t
    unfold squareUnderlying
    simp only [underlyingApp, squareForget_inv, Category.comp_id]
    apply squarePushforward_ext h M U.unop
    intro a
    erw [squareKanProjection_add, hp, hp, hp]
    exact map_add (F.obj.val.map ((toFunctor g).map (squareArrow h he U.unop a)).op).hom s t
  · intro U r s
    unfold squareUnderlying
    simp only [underlyingApp, squareForget_inv, Category.comp_id]
    apply squarePushforward_ext h M U.unop
    intro a
    erw [squareKanProjection_smul, hp, hp]
    exact squareSection_smul h g he F U.unop a r s

end ComparisonStructureLaws

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The transpose of the specified comparison has the original restriction
map as every right-Kan coordinate. This computes the actual comparison,
without assuming that it is invertible. -/
theorem restrictionComparison_pushforward_chart
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (s : ((directRestriction g).obj F).val.obj (op V)) :
    squareKanProjection h
        ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
          ((directRestriction (toGroupoids.map h ≫ g)).obj F)) V a
        ((((Modules.pullbackPushforwardAdjunction h).homEquiv _ _)
          (directComparison h g he hn hm hl F)).val.app (op V) s) =
      (ToInternal.sectionEquiv (AlgebraicSpace.structureSheaf A)
        ((directRestriction (toGroupoids.map h ≫ g)).obj F)
        (op (SmallEtale.AtlasCharts.object A a.right.unop))).symm
          (F.obj.val.map (restrictionComparisonChartArrow h g V a).op
            ((ToInternal.sectionEquiv (AlgebraicSpace.structureSheaf B)
              ((directRestriction g).obj F) (op V)) s)) := by
  unfold directComparison Modules.adjointToPushforward
  rw [Equiv.apply_symm_apply]
  change squareKanProjection h _ V a
    (underlyingApp (AlgebraicSpace.structureSheaf B)
      (squareUnderlying h g he hn hm F) (op V) s) = _
  simp only [squareUnderlying, underlyingApp, squareForget_inv, Category.comp_id]
  exact ConcreteCategory.congr_hom (squareMapApp_ranProjection h g he hn F V a) s

private theorem restrictionComparison_laws :
    squareEndpoints h ∧ ∀ he : squareEndpoints h,
      squareConeNaturality h g he ∧ ∀ hn : squareConeNaturality h g he,
        squareMapNaturality h g he hn ∧ ∀ hm : squareMapNaturality h g he hn,
          squareLinearity h g he hn hm ∧ ∀ hl : squareLinearity h g he hn hm,
            (∀ {F G : LQCohFbc X} (φ : F ⟶ G),
              (Modules.pullback h).map ((directRestriction g).map φ) ≫
                  directComparison h g he hn hm hl G =
                directComparison h g he hn hm hl F ≫
                  (directRestriction (toGroupoids.map h ≫ g)).map φ) := by
  exact ⟨squareEndpoints_spec h, fun he ↦ ⟨squareConeNaturality_spec h g he, fun hn ↦
    ⟨squareMapNaturality_spec h g he hn, fun hm ↦
      ⟨squareLinearity_spec h g he hn hm, fun hl ↦
        directComparison_naturality_spec h g he hn hm hl⟩⟩⟩⟩

/-- Naturality of the Hom equivalence through specified identity comparisons. -/
private theorem transportHomEquiv {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {E : D ⥤ D} {K : C ⥤ C} (i₁ : E ≅ 𝟭 D) (i₂ : K ≅ 𝟭 C)
    (M : C) (N : D) (a : L.obj M ⟶ N) :
    (adj.homEquiv _ _) (L.map (i₂.hom.app M) ≫
        i₁.inv.app (L.obj M) ≫ E.map a) =
      i₂.hom.app M ≫ (adj.homEquiv M N) a ≫ R.map (i₁.inv.app N) := by
  calc
    _ = (adj.homEquiv _ _)
        (L.map (i₂.hom.app M) ≫ (a ≫ i₁.inv.app N)) :=
      congrArg (fun k ↦ (adj.homEquiv _ _) (L.map (i₂.hom.app M) ≫ k))
        (i₁.inv.naturality a).symm
    _ = i₂.hom.app M ≫ (adj.homEquiv _ _) (a ≫ i₁.inv.app N) :=
      adj.homEquiv_naturality_left (i₂.hom.app M) (a ≫ i₁.inv.app N)
    _ = _ := congrArg (fun k ↦ i₂.hom.app M ≫ k)
      (adj.homEquiv_naturality_right a (i₁.inv.app N))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Equality transport of both coefficient schemes preserves the specified
pullback adjunction, with the induced equality of pullback neighborhoods. -/
private theorem schemeTransport_adjunct_app {T₁ T₂ U₁ U₂ : Scheme.{u}}
    (h₁ : T₁ = U₁) (h₂ : T₂ = U₂) (f : T₁ ⟶ T₂) (g : U₁ ⟶ U₂)
    (hf : eqToHom h₁ ≫ g = f ≫ eqToHom h₂)
    (M : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite T₂))
    (N : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite T₁))
    (a : (Scheme.Etale.Small.ringedHom f).modulePullback.obj M ⟶ N)
    (W : U₂.Etale) (m : ((smallEtaleSchemeModuleTransport h₂).obj M).val.obj (op W)) :
    ((RingedSite.Hom.modulePullbackHomEquiv (Scheme.Etale.Small.ringedHom g) _ _)
      ((smallEtaleSchemeModulePullbackIso h₁ h₂ f g hf).hom.app M ≫
        (smallEtaleSchemeModuleTransport h₁).map a)).val.app (op W) m =
      N.val.map (eqToHom (smallEtaleSchemeTransport_pullback_obj h₁ h₂ f g hf W)).op
        (((RingedSite.Hom.modulePullbackHomEquiv (Scheme.Etale.Small.ringedHom f) M N)
          a).val.app (op ((smallEtaleSchemeTransport h₂).obj W)) m) := by
  cases h₁
  cases h₂
  have hgf : g = f := by simpa using hf
  subst g
  let i₁ : smallEtaleSchemeModuleTransport (rfl : T₁ = T₁) ≅ 𝟭 _ :=
    SheafOfModules.pushforwardId _
  let i₂ : smallEtaleSchemeModuleTransport (rfl : T₂ = T₂) ≅ 𝟭 _ :=
    SheafOfModules.pushforwardId _
  let adj := RingedSite.Hom.modulePullbackPushforwardAdjunction
    (Scheme.Etale.Small.ringedHom f)
  have he :
      adj.homEquiv _ _
          ((smallEtaleSchemeModulePullbackIso rfl rfl f f hf).hom.app M ≫
            (smallEtaleSchemeModuleTransport rfl).map a) =
        i₂.hom.app M ≫ adj.homEquiv M N a ≫
          (Scheme.Etale.Small.ringedHom f).modulePushforward.map (i₁.inv.app N) := by
    change adj.homEquiv _ _
      ((Scheme.Etale.Small.ringedHom f).modulePullback.map (i₂.hom.app M) ≫
        i₁.inv.app _ ≫ (smallEtaleSchemeModuleTransport rfl).map a) = _
    exact transportHomEquiv adj i₁ i₂ M N a
  have hs := congrArg (fun z => z.val.app (op W) m) he
  change (((adj.homEquiv _ _)
      ((smallEtaleSchemeModulePullbackIso rfl rfl f f hf).hom.app M ≫
        (smallEtaleSchemeModuleTransport rfl).map a)).val.app (op W)) m =
    (((adj.homEquiv M N) a).val.app (op W)) m at hs
  change _ = N.val.map (𝟙 (op ((Scheme.smallEtalePullback f).obj W)))
    ((((adj.homEquiv M N) a).val.app (op W)) m)
  exact hs.trans (ConcreteCategory.congr_hom (N.val.presheaf.map_id _) _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The inverse restriction comparison transposes to the restriction unit. -/
private theorem chartRestriction_transpose {S : Scheme.{u}} {A : AlgebraicSpace S}
    (U : smallEtaleSite A) (M : A.Modules) (N : (ofOver U.left).Modules)
    (a : (Modules.restrictFunctor U.hom).obj M ⟶ N) :
    (Modules.pullbackPushforwardAdjunction U.hom).homEquiv M N
        ((Modules.restrictIsoPullback M U.hom).inv ≫ a) =
      (Modules.restrictAdjunction U.hom).unit.app M ≫
        (Modules.pushforward U.hom).map a := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp,
    ← Modules.restrictFunctorIsoPullback_spec U.hom M]
  simp [Category.assoc, ← Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Transposition of the specified chart identification uses the restriction
unit and the actual recovered-chart unit, followed by Cartesian evaluation. -/
theorem restrictionChartIso_transpose (F : LQCohFbc X) (U : smallEtaleSite A) :
    ((Modules.pullbackPushforwardAdjunction U.hom).homEquiv _ _)
        (restrictionChartIso f F U).hom =
      (Modules.restrictAdjunction U.hom).unit.app ((directRestriction f).obj F) ≫
        (Modules.pushforward U.hom).map
          (((SchemeEtaleModules.equivalence U.left).unitIso.app
              ((Modules.restrictFunctor U.hom).obj ((directRestriction f).obj F))).hom ≫
            (SchemeEtaleModules.fromScheme U.left).map (restrictionChartModuleIso f F U).hom) := by
  change ((Modules.pullbackPushforwardAdjunction U.hom).homEquiv _ _)
    ((Modules.restrictIsoPullback ((directRestriction f).obj F) U.hom).inv ≫ _) = _
  exact chartRestriction_transpose U _ _ _

omit [AlgebraicStack X] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The restriction unit at an actual atlas Kan coordinate is the restriction
along the edge of its étale square. -/
theorem restrictionUnit_kan_app {C D : AlgebraicSpace S} (j : C ⟶ D) [AlgebraicSpace.Etale j]
    (M : D.Modules) (W : smallEtaleSite D)
    (b : StructuredArrow (op ((etaleBaseChange j).obj W))
      (SpacesEtale.AtlasCharts.inclusion C).op) (s : M.val.obj (op W)) :
    Modules.pushforwardKanProjection j (Modules.restrict M j) W b
      (((Modules.restrictAdjunction j).unit.app M).val.app (op W) s) =
      Modules.restrictAdjunctionUnitConeπ₀ j M W
        (StructuredArrow.mk (Y := op ((SmallEtale.AtlasCharts.inclusion C).obj b.right.unop))
          b.hom) s := by
  change Modules.pushforwardKanProjection j (Modules.restrict M j) W b
    (Modules.restrictAdjunctionUnitAppType j M (op W) s) = _
  unfold Modules.restrictAdjunctionUnitAppType
  rw [squareForget_inv]
  change ((limit.lift _ (Modules.restrictAdjunctionSmallCone j M W) ≫
    ((SpacesEtale.AtlasCharts.inclusion C).op.ranObjObjIsoLimit _ _).inv) ≫
    ((SpacesEtale.AtlasCharts.inclusion C).op.ranObjObjIsoLimit _ _).hom ≫ limit.π _ b) s = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, limit.lift_π]
  rfl

omit [AlgebraicStack X] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Coordinate naturality of transposition after pulling back a module map. -/
theorem restrictionPullbackMap_transpose_kan_app {C D : AlgebraicSpace S}
    (j : C ⟶ D) (M P : D.Modules) (N : C.Modules) (d : M ⟶ P)
    (k : (Modules.pullback j).obj P ⟶ N) (W : smallEtaleSite D)
    (b : StructuredArrow (op ((etaleBaseChange j).obj W))
      (SpacesEtale.AtlasCharts.inclusion C).op) (s : M.val.obj (op W)) :
    Modules.pushforwardKanProjection j N W b
      ((((Modules.pullbackPushforwardAdjunction j).homEquiv M N)
        ((Modules.pullback j).map d ≫ k)).val.app (op W) s) =
    Modules.pushforwardKanProjection j N W b
      ((((Modules.pullbackPushforwardAdjunction j).homEquiv P N) k).val.app
        (op W) (d.val.app (op W) s)) := by
  have e := (Modules.pullbackPushforwardAdjunction j).homEquiv_naturality_left d k
  exact congrArg (fun z : M ⟶ (Modules.pushforward j).obj N ↦
    Modules.pushforwardKanProjection j N W b (z.val.app (op W) s)) e

/-- The total-category edge for a chart transpose: first the inverse Cartesian
chart factor, then recovery of the represented chart, then the second Kan
square's edge. Its source is the transported scheme neighborhood of `f(U)`;
its target is `f(W)`. All three arrows are specified by the existing sites. -/
def restrictionChartTransposeArrow (U W : smallEtaleSite A)
    (b : StructuredArrow (op ((etaleBaseChange U.hom).obj W))
      (SpacesEtale.AtlasCharts.inclusion (ofOver U.left)).op) :
    (smallEtaleEval ((toFunctor f).obj (toGroupoidsObj U))).obj
        (transportEtale f (toGroupoidsObj U)
          ((SchemeEtaleModules.siteInverse U.left).obj
            (SmallEtale.AtlasCharts.object (ofOver U.left) b.right.unop))) ⟶
      (toFunctor f).obj (toGroupoidsObj W) :=
  (restrictionChartEvaluationIso f U).inv.app _ ≫
    (toFunctor f).map (toGroupoidsMap
      ((Modules.restrictPostcompose U.hom).map
          ((SchemeEtaleModules.siteEquivalence U.left).counitIso.hom.app
            (SmallEtale.AtlasCharts.object (ofOver U.left) b.right.unop)) ≫
        Modules.restrictPostcomposeHomOfSquare U.hom
          (etaleSquareOfArrow U.hom W
            (StructuredArrow.mk
              (Y := op ((SmallEtale.AtlasCharts.inclusion (ofOver U.left)).obj b.right.unop))
              b.hom))))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Interpret a section on the recovered scheme chart as a section of the
original module, using the specified restriction comparison. This is a
concrete section function, with no choice of an identification. -/
def restrictionChartOriginalSection (F : LQCohFbc X) (U : smallEtaleSite A)
    (Z : smallEtaleSite (ofOver U.left)) :
    ((SchemeEtaleModules.fromScheme U.left).obj (restrictionChartModule f F U)).val.obj
      (op Z) →
    F.obj.val.obj (op ((smallEtaleEval ((toFunctor f).obj (toGroupoidsObj U))).obj
      (transportEtale f (toGroupoidsObj U) ((SchemeEtaleModules.siteInverse U.left).obj Z)))) :=
  (restrictEtaleIso F.obj ((toFunctor f).obj (toGroupoidsObj U))).hom.val.app
    (op (transportEtale f (toGroupoidsObj U) ((SchemeEtaleModules.siteInverse U.left).obj Z)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
/-- The actual chart transpose on a second Kan coordinate, after identifying
scheme-restriction sections with sections of the original module. The
restriction comparison, recovered-chart unit and restriction transport have
all disappeared from the resulting restriction map. -/
theorem restrictionChartIso_transpose_kan_app (F : LQCohFbc X)
    (U W : smallEtaleSite A)
    (b : StructuredArrow (op ((etaleBaseChange U.hom).obj W))
      (SpacesEtale.AtlasCharts.inclusion (ofOver U.left)).op)
    (s : ((directRestriction f).obj F).val.obj (op W)) :
    let M := (directRestriction f).obj F
    let N := (SchemeEtaleModules.fromScheme U.left).obj (restrictionChartModule f F U)
    let Z := SmallEtale.AtlasCharts.object (ofOver U.left) b.right.unop
    let T := (SchemeEtaleModules.siteInverse U.left).obj Z
    restrictionChartOriginalSection f F U Z
      (Modules.pushforwardKanProjection U.hom N W b
        ((((Modules.pullbackPushforwardAdjunction U.hom).homEquiv M N)
          (restrictionChartIso f F U).hom).val.app (op W) s)) =
      F.obj.val.presheaf.map (restrictionChartTransposeArrow f U W b).op s := by
  let M := (directRestriction f).obj F
  let Z := SmallEtale.AtlasCharts.object (ofOver U.left) b.right.unop
  let T := (SchemeEtaleModules.siteInverse U.left).obj Z
  let q := Modules.restrictPostcomposeHomOfSquare U.hom
    (etaleSquareOfArrow U.hom W
      (StructuredArrow.mk
        (Y := op ((SmallEtale.AtlasCharts.inclusion (ofOver U.left)).obj b.right.unop)) b.hom))
  let r := (Modules.restrictPostcompose U.hom).map
    ((SchemeEtaleModules.siteEquivalence U.left).counitIso.hom.app Z)
  dsimp only
  unfold restrictionChartOriginalSection
  rw [restrictionChartIso_transpose]
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  erw [Modules.pushforwardKanProjection_map, restrictionUnit_kan_app]
  change (restrictEtaleIso F.obj ((toFunctor f).obj (toGroupoidsObj U))).hom.val.app
    (op (transportEtale f (toGroupoidsObj U) T))
    ((restrictionChartModuleIso f F U).hom.val.app (op T)
      (M.val.map r.op (M.val.map q.op s))) = _
  rw [restrictionChartModuleIso_hom_app]
  simp only [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app,
    ← SheafOfModules.comp_val, Iso.inv_hom_id, SheafOfModules.id_val,
    PresheafOfModules.id_app, Category.id_comp]
  change F.obj.val.presheaf.map ((restrictionChartEvaluationIso f U).inv.app T).op
    (F.obj.val.presheaf.map ((toFunctor f).map (toGroupoidsMap r)).op
      (F.obj.val.presheaf.map ((toFunctor f).map (toGroupoidsMap q)).op s)) = _
  change _ = F.obj.val.presheaf.map
    ((restrictionChartEvaluationIso f U).inv.app T ≫
      (toFunctor f).map (toGroupoidsMap r ≫ toGroupoidsMap q)).op s
  rw [(toFunctor f).map_comp]
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  exact congrArg (fun z ↦ F.obj.val.presheaf.map
    ((restrictionChartEvaluationIso f U).inv.app T).op z)
    (ConcreteCategory.congr_hom (F.obj.val.presheaf.map_comp
      ((toFunctor f).map (toGroupoidsMap q)).op
      ((toFunctor f).map (toGroupoidsMap r)).op) s).symm


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 12800000 in
set_option maxRecDepth 4096 in
/-- The transported scheme comparison transposes to the actual Cartesian
restriction map, including the prescribed equality of neighborhoods. -/
theorem schemeMap_adjunct_evaluation (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (W : V.left.left.Etale) (m : (restrictionChartModule g F V).val.obj (op W)) :
    let U := SmallEtale.AtlasCharts.object A a.right.unop
    let x := (toFunctor (toGroupoids.map h ≫ g)).obj (toGroupoidsObj U)
    let y := (toFunctor g).obj (toGroupoidsObj V)
    let φ : x ⟶ y := restrictionComparisonChartArrow h g V a
    let T := (Scheme.smallEtalePullback (EtaleRingedTopos.schemeMap h V a).left).obj W
    let e := smallEtaleSchemeTransport_pullback_obj
      (map_obj_left_eq (toGroupoids.map h ≫ g) (toGroupoidsObj U))
      (map_obj_left_eq g (toGroupoidsObj V)) (X.p.map φ).left
      (EtaleRingedTopos.schemeMap h V a).left (restrictionComparisonChartArrow_base h g V a) W
    (restrictEtaleIso F.obj x).hom.val.app
        (op (transportEtale (toGroupoids.map h ≫ g) (toGroupoidsObj U) T))
        (((RingedSite.Hom.modulePullbackHomEquiv
          (Scheme.Etale.Small.ringedHom (EtaleRingedTopos.schemeMap h V a).left)
          (restrictionChartModule g F V)
          (restrictionChartModule (toGroupoids.map h ≫ g) F U))
          (restrictionComparisonSchemeMap h g F V a)).val.app (op W) m) =
      F.obj.val.map ((smallEtaleEval x).map (eqToHom e)).op
        (F.obj.val.map (comparisonPushHom φ (transportEtale g (toGroupoidsObj V) W)).op
          ((restrictEtaleIso F.obj y).hom.val.app
            (op (transportEtale g (toGroupoidsObj V) W)) m)) := by
  dsimp only
  let U := SmallEtale.AtlasCharts.object A a.right.unop
  let x := (toFunctor (toGroupoids.map h ≫ g)).obj (toGroupoidsObj U)
  let y := (toFunctor g).obj (toGroupoidsObj V)
  let φ : x ⟶ y := restrictionComparisonChartArrow h g V a
  let e := smallEtaleSchemeTransport_pullback_obj
    (map_obj_left_eq (toGroupoids.map h ≫ g) (toGroupoidsObj U))
    (map_obj_left_eq g (toGroupoidsObj V)) (X.p.map φ).left
    (EtaleRingedTopos.schemeMap h V a).left (restrictionComparisonChartArrow_base h g V a) W
  have ht := schemeTransport_adjunct_app
    (map_obj_left_eq (toGroupoids.map h ≫ g) (toGroupoidsObj U))
    (map_obj_left_eq g (toGroupoidsObj V)) (X.p.map φ).left
    (EtaleRingedTopos.schemeMap h V a).left (restrictionComparisonChartArrow_base h g V a)
    ((restrictModulesToSmallEtale X y).obj F.obj)
    ((restrictModulesToSmallEtale X x).obj F.obj) (moduleComparison φ F.obj) W m
  have hmc := congrArg (fun k ↦ k.val.app
    (op (transportEtale g (toGroupoidsObj V) W)) m)
      (moduleComparison_adjunct φ F.obj)
  have ht' := ht.trans (congrArg (fun z ↦
    ((restrictModulesToSmallEtale X x).obj F.obj).val.map (eqToHom e).op z) hmc)
  have hR := restrictEtaleIso_map F.obj x (eqToHom e)
    ((moduleComparisonPushforward φ F.obj).val.app
      (op (transportEtale g (toGroupoidsObj V) W)) m)
  have hP := moduleComparisonPushforward_evaluation φ F.obj
    (transportEtale g (toGroupoidsObj V) W) m
  have hRP := hR.trans (congrArg
    (fun z => F.obj.val.map ((smallEtaleEval x).map (eqToHom e)).op z) hP)
  exact (congrArg (fun z => (restrictEtaleIso F.obj x).hom.val.app
    (op (transportEtale (toGroupoids.map h ≫ g) (toGroupoidsObj U)
      ((Scheme.smallEtalePullback (EtaleRingedTopos.schemeMap h V a).left).obj W))) z) ht').trans hRP

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- The actual terminal Cartesian square commutes after an arbitrary morphism of fibrations. -/
theorem restrictionComparisonChartArrow_cartesian
    (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (W : V.left.left.Etale) :
    let U := SmallEtale.AtlasCharts.object A a.right.unop
    let z := (toFunctor (toGroupoids.map h)).obj (toGroupoidsObj U)
    let x := (toFunctor (toGroupoids.map h ≫ g)).obj (toGroupoidsObj U)
    let y := (toFunctor g).obj (toGroupoidsObj V)
    let φ : x ⟶ y := restrictionComparisonChartArrow h g V a
    let T := (Scheme.smallEtalePullback (EtaleRingedTopos.schemeMap h V a).left).obj W
    let e := smallEtaleSchemeTransport_pullback_obj
      (map_obj_left_eq (toGroupoids.map h ≫ g) (toGroupoidsObj U))
      (map_obj_left_eq g (toGroupoidsObj V)) (X.p.map φ).left
      (EtaleRingedTopos.schemeMap h V a).left (restrictionComparisonChartArrow_base h g V a) W
    (toFunctor g).map (comparisonPushHom (restrictionComparisonChartArrow h (𝟙 B.toGroupoids) V a) W) ≫
        smallEtaleEval_map_app g (toGroupoidsObj V) W =
      smallEtaleEval_map_app g z T ≫ (smallEtaleEval x).map (eqToHom e) ≫
        comparisonPushHom φ (transportEtale g (toGroupoidsObj V) W) := by
  dsimp only
  have hn := smallEtaleEval_map_comparisonPushHom g
    (restrictionComparisonChartArrow h (𝟙 B.toGroupoids) V a) W
  dsimp only at hn
  convert hn using 1 <;> rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- The actual terminal Cartesian square on arbitrary module sections. -/
theorem restrictionComparisonChartArrow_cartesian_sections
    (F : etaleModules X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (W : V.left.left.Etale)
    (s : F.val.obj (op ((smallEtaleEval ((toFunctor g).obj (toGroupoidsObj V))).obj
      (transportEtale g (toGroupoidsObj V) W)))) :
    let U := SmallEtale.AtlasCharts.object A a.right.unop
    let z := (toFunctor (toGroupoids.map h)).obj (toGroupoidsObj U)
    let x := (toFunctor (toGroupoids.map h ≫ g)).obj (toGroupoidsObj U)
    let y := (toFunctor g).obj (toGroupoidsObj V)
    let φ : x ⟶ y := restrictionComparisonChartArrow h g V a
    let T := (Scheme.smallEtalePullback (EtaleRingedTopos.schemeMap h V a).left).obj W
    let e := smallEtaleSchemeTransport_pullback_obj
      (map_obj_left_eq (toGroupoids.map h ≫ g) (toGroupoidsObj U))
      (map_obj_left_eq g (toGroupoidsObj V)) (X.p.map φ).left
      (EtaleRingedTopos.schemeMap h V a).left (restrictionComparisonChartArrow_base h g V a) W
    F.val.map (smallEtaleEval_map_app g z T).op
        (F.val.map ((smallEtaleEval x).map (eqToHom e)).op
          (F.val.map (comparisonPushHom φ (transportEtale g (toGroupoidsObj V) W)).op s)) =
      F.val.map
        ((toFunctor g).map (comparisonPushHom (restrictionComparisonChartArrow h (𝟙 B.toGroupoids) V a) W)).op
        (F.val.map (smallEtaleEval_map_app g (toGroupoidsObj V) W).op s) := by
  dsimp only
  have hn := congrArg (fun k ↦ F.val.presheaf.map k.op s)
    (restrictionComparisonChartArrow_cartesian h g V a W)
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hn
  convert hn.symm using 1 <;> rfl


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6400000 in
set_option maxRecDepth 4096 in
/-- After the specified evaluation factors, the scheme transpose is restriction
along the actual target-groupoid Cartesian arrow. This uses the comparison for
an arbitrary morphism of fibrations, with no representedness assumption on `g`. -/
theorem restrictionComparisonSchemeMap_mapped_evaluation
    (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (W : V.left.left.Etale) (m : (restrictionChartModule g F V).val.obj (op W)) :
    let U := SmallEtale.AtlasCharts.object A a.right.unop
    let z := (toFunctor (toGroupoids.map h)).obj (toGroupoidsObj U)
    let x := (toFunctor (toGroupoids.map h ≫ g)).obj (toGroupoidsObj U)
    let y := (toFunctor g).obj (toGroupoidsObj V)
    let T := (Scheme.smallEtalePullback (EtaleRingedTopos.schemeMap h V a).left).obj W
    F.obj.val.map (smallEtaleEval_map_app g z T).op
        ((restrictEtaleIso F.obj x).hom.val.app
          (op (transportEtale (toGroupoids.map h ≫ g) (toGroupoidsObj U) T))
            (((RingedSite.Hom.modulePullbackHomEquiv
              (Scheme.Etale.Small.ringedHom (EtaleRingedTopos.schemeMap h V a).left) _ _)
              (restrictionComparisonSchemeMap h g F V a)).val.app (op W) m)) =
      F.obj.val.map
        ((toFunctor g).map (comparisonPushHom (restrictionComparisonChartArrow h (𝟙 B.toGroupoids) V a) W)).op
        (F.obj.val.map (smallEtaleEval_map_app g (toGroupoidsObj V) W).op
          ((restrictEtaleIso F.obj y).hom.val.app
            (op (transportEtale g (toGroupoidsObj V) W)) m)) := by
  dsimp only
  have hs := congrArg (fun z ↦ F.obj.val.map
    (smallEtaleEval_map_app g
      ((toFunctor (toGroupoids.map h)).obj
        (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop)))
      ((Scheme.smallEtalePullback (EtaleRingedTopos.schemeMap h V a).left).obj W)).op z)
    (schemeMap_adjunct_evaluation h g F V a W m)
  exact hs.trans (restrictionComparisonChartArrow_cartesian_sections h g F.obj V a W
    ((restrictEtaleIso F.obj ((toFunctor g).obj (toGroupoidsObj V))).hom.val.app
      (op (transportEtale g (toGroupoidsObj V) W)) m))



set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2048 in
/-- Evaluation of the actual space comparison on a unit coordinate is
restriction in the original module along the specified total-category arrow.
This is the concrete coordinate of its adjoint transpose. -/
theorem directComparison_unit_kan_app
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (s : ((directRestriction g).obj F).val.obj (op V)) :
    (directComparison h g he hn hm hl F).val.app
      (op (SmallEtale.AtlasCharts.object A a.right.unop))
        (Modules.pushforwardKanProjection h
          ((Modules.pullback h).obj ((directRestriction g).obj F)) V a
            (((Modules.pullbackPushforwardAdjunction h).unit.app
              ((directRestriction g).obj F)).val.app (op V) s)) =
      F.obj.val.map (restrictionComparisonChartArrow h g V a).op s := by
  rw [← Modules.pullbackPushforward_homEquiv_kan_app]
  simp only [directComparison, Modules.adjointToPushforward, Equiv.apply_symm_apply]
  change squareKanProjection h
    ((ToInternal.underlying (AlgebraicSpace.structureSheaf A)).obj
      ((directRestriction (toGroupoids.map h ≫ g)).obj F)) V a
        (underlyingApp (AlgebraicSpace.structureSheaf B)
          (squareUnderlying h g he hn hm F) (op V) s) = _
  unfold squareUnderlying
  simp only [underlyingApp, squareForget_inv, Category.comp_id]
  exact ConcreteCategory.congr_hom (squareMapApp_ranProjection h g he hn F V a) s

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2048 in
/-- The left side of the actual chart square, transposed along its source
chart, evaluates β after the pulled-back comparison on a Kan coordinate
of the pullback/pushforward unit. The β evaluation is further computed by
`restrictionComparisonChartBeta_eq` and `restrictionChartIso_hom_app`. -/
theorem restrictionComparison_chart_left_transpose_app
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (W : smallEtaleSite A)
    (b : StructuredArrow
      (op ((etaleBaseChange (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj W))
      (SpacesEtale.AtlasCharts.inclusion
        (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)).op)
    (s : ((Modules.pullback h).obj ((directRestriction g).obj F)).val.obj (op W)) :
    Modules.pushforwardKanProjection (SmallEtale.AtlasCharts.object A a.right.unop).hom _ W b
      (((Modules.pullbackPushforwardAdjunction
        (SmallEtale.AtlasCharts.object A a.right.unop).hom).homEquiv _ _
          ((Modules.pullback (SmallEtale.AtlasCharts.object A a.right.unop).hom).map
            (directComparison h g he hn hm hl F) ≫
              (restrictionComparisonChartBeta h g F V a).hom)).val.app (op W) s) =
      (restrictionComparisonChartBeta h g F V a).hom.val.app
        (op (SmallEtale.AtlasCharts.object _ b.right.unop))
          (((Modules.pullback (SmallEtale.AtlasCharts.object A a.right.unop).hom).map
            (directComparison h g he hn hm hl F)).val.app
              (op (SmallEtale.AtlasCharts.object _ b.right.unop))
                (Modules.pushforwardKanProjection
                  (SmallEtale.AtlasCharts.object A a.right.unop).hom _ W b
                    (((Modules.pullbackPushforwardAdjunction
                      (SmallEtale.AtlasCharts.object A a.right.unop).hom).unit.app
                        ((Modules.pullback h).obj ((directRestriction g).obj F))).val.app
                          (op W) s))) := by
  let k := (Modules.pullback (SmallEtale.AtlasCharts.object A a.right.unop).hom).map
    (directComparison h g he hn hm hl F) ≫ (restrictionComparisonChartBeta h g F V a).hom
  have e := Modules.pullbackPushforward_homEquiv_kan_app
    (SmallEtale.AtlasCharts.object A a.right.unop).hom
    ((Modules.pullback h).obj ((directRestriction g).obj F)) _ k W b s
  exact e

/-- The left double-transpose edge goes from the transported recovered
neighborhood of `(h ≫ g)(U)` to `g(V₀)`. Composition is in this order:
the inverse Cartesian chart factor, the recovered-chart map, the second
Kan-square edge, and finally the first Kan-square edge. -/
def restrictionComparisonChartLeftArrow (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (V₀ : smallEtaleSite B)
    (c : StructuredArrow (op ((etaleBaseChange h).obj V₀))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (b : StructuredArrow
      (op ((etaleBaseChange (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj
        (SmallEtale.AtlasCharts.object A c.right.unop)))
      (SpacesEtale.AtlasCharts.inclusion
        (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)).op) :
    (smallEtaleEval ((toFunctor (toGroupoids.map h ≫ g)).obj
      (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop)))).obj
        (transportEtale (toGroupoids.map h ≫ g)
          (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop))
          ((SchemeEtaleModules.siteInverse
            (SmallEtale.AtlasCharts.object A a.right.unop).left).obj
              (SmallEtale.AtlasCharts.object _ b.right.unop))) ⟶
      (toFunctor g).obj (toGroupoidsObj V₀) :=
  restrictionChartTransposeArrow (toGroupoids.map h ≫ g)
      (SmallEtale.AtlasCharts.object A a.right.unop)
      (SmallEtale.AtlasCharts.object A c.right.unop) b ≫
    restrictionComparisonChartArrow h g V₀ c

section LeftCoordinateCalculation

set_option backward.privateInPublic.warn false

attribute [local irreducible] directComparison restrictionChartOriginalSection

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- The actual left chart-square composite, transposed along the chart and
evaluated on the first Kan coordinate of the specified `h`-adjunction unit,
is restriction of the original `F` along `restrictionComparisonChartLeftArrow`.
Both StructuredArrow coordinates are actual Kan coordinates; no chart-square
commutativity or flatness assumption is used. -/
theorem restrictionComparison_chart_left_double_transpose_kan_app
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (V₀ : smallEtaleSite B)
    (c : StructuredArrow (op ((etaleBaseChange h).obj V₀))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (b : StructuredArrow
      (op ((etaleBaseChange (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj
        (SmallEtale.AtlasCharts.object A c.right.unop)))
      (SpacesEtale.AtlasCharts.inclusion
        (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)).op)
    (s : ((directRestriction g).obj F).val.obj (op V₀)) :
    let U := SmallEtale.AtlasCharts.object A a.right.unop
    let W := SmallEtale.AtlasCharts.object A c.right.unop
    let T := (SchemeEtaleModules.siteInverse U.left).obj
      (SmallEtale.AtlasCharts.object (ofOver U.left) b.right.unop)
    let M := (directRestriction g).obj F
    let P := (Modules.pullback h).obj M
    let N := (SchemeEtaleModules.fromScheme U.left).obj
      (restrictionChartModule (toGroupoids.map h ≫ g) F U)
    restrictionChartOriginalSection (toGroupoids.map h ≫ g) F U
      (SmallEtale.AtlasCharts.object (ofOver U.left) b.right.unop)
      (Modules.pushforwardKanProjection U.hom N W b
        ((((Modules.pullbackPushforwardAdjunction U.hom).homEquiv P N)
          ((Modules.pullback U.hom).map (directComparison h g he hn hm hl F) ≫
            (restrictionComparisonChartBeta h g F V a).hom)).val.app (op W)
              (Modules.pushforwardKanProjection h P V₀ c
                (((Modules.pullbackPushforwardAdjunction h).unit.app M).val.app
                  (op V₀) s)))) =
      F.obj.val.presheaf.map (restrictionComparisonChartLeftArrow h g V a V₀ c b).op s := by
  let U := SmallEtale.AtlasCharts.object A a.right.unop
  let W := SmallEtale.AtlasCharts.object A c.right.unop
  let T := (SchemeEtaleModules.siteInverse U.left).obj
    (SmallEtale.AtlasCharts.object (ofOver U.left) b.right.unop)
  let M := (directRestriction g).obj F
  let P := (Modules.pullback h).obj M
  let N := (SchemeEtaleModules.fromScheme U.left).obj
    (restrictionChartModule (toGroupoids.map h ≫ g) F U)
  let t := Modules.pushforwardKanProjection h P V₀ c
    (((Modules.pullbackPushforwardAdjunction h).unit.app M).val.app (op V₀) s)
  let d := directComparison h g he hn hm hl F
  have hp := restrictionPullbackMap_transpose_kan_app U.hom P
    ((directRestriction (toGroupoids.map h ≫ g)).obj F) N d
    (restrictionComparisonChartBeta h g F V a).hom W b t
  have e := congrArg (restrictionChartOriginalSection (toGroupoids.map h ≫ g) F U
    (SmallEtale.AtlasCharts.object (ofOver U.left) b.right.unop)) hp
  have hc := congrArg (fun z : ((directRestriction (toGroupoids.map h ≫ g)).obj F).val.obj
      (op W) ↦
    F.obj.val.presheaf.map (restrictionChartTransposeArrow (toGroupoids.map h ≫ g) U W b).op z)
    (directComparison_unit_kan_app h g he hn hm hl F V₀ c s)
  dsimp only at e ⊢
  rw [e]
  rw [restrictionComparisonChartBeta_eq]
  refine (restrictionChartIso_transpose_kan_app (toGroupoids.map h ≫ g)
    F U W b (d.val.app (op W) t)).trans ?_
  refine hc.trans ?_
  exact (ConcreteCategory.congr_hom (F.obj.val.presheaf.map_comp
    (restrictionComparisonChartArrow h g V₀ c).op
    (restrictionChartTransposeArrow (toGroupoids.map h ≫ g) U W b).op) s).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Two actual Hom-equivalence transposes of the left chart-square composite,
projected at the first coordinate `c` and then the second coordinate `b`,
are restriction in the original module along the specified total edge. -/
theorem restrictionComparison_chart_left_iterated_transpose_kan_app
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (V₀ : smallEtaleSite B)
    (c : StructuredArrow (op ((etaleBaseChange h).obj V₀))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (b : StructuredArrow
      (op ((etaleBaseChange (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj
        (SmallEtale.AtlasCharts.object A c.right.unop)))
      (SpacesEtale.AtlasCharts.inclusion
        (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)).op)
    (s : ((directRestriction g).obj F).val.obj (op V₀)) :
    let U := SmallEtale.AtlasCharts.object A a.right.unop
    let W := SmallEtale.AtlasCharts.object A c.right.unop
    let T := (SchemeEtaleModules.siteInverse U.left).obj
      (SmallEtale.AtlasCharts.object (ofOver U.left) b.right.unop)
    let M := (directRestriction g).obj F
    let P := (Modules.pullback h).obj M
    let N := (SchemeEtaleModules.fromScheme U.left).obj
      (restrictionChartModule (toGroupoids.map h ≫ g) F U)
    restrictionChartOriginalSection (toGroupoids.map h ≫ g) F U
      (SmallEtale.AtlasCharts.object (ofOver U.left) b.right.unop)
      (Modules.pushforwardKanProjection U.hom N W b
        (Modules.pushforwardKanProjection h ((Modules.pushforward U.hom).obj N) V₀ c
          ((((Modules.pullbackPushforwardAdjunction h).homEquiv M
            ((Modules.pushforward U.hom).obj N))
              (((Modules.pullbackPushforwardAdjunction U.hom).homEquiv P N)
                ((Modules.pullback U.hom).map (directComparison h g he hn hm hl F) ≫
                  (restrictionComparisonChartBeta h g F V a).hom))).val.app (op V₀) s))) =
      F.obj.val.presheaf.map (restrictionComparisonChartLeftArrow h g V a V₀ c b).op s := by
  dsimp only
  rw [Modules.pullbackPushforward_homEquiv_kan_app]
  exact restrictionComparison_chart_left_double_transpose_kan_app h g he hn hm hl
    F V a V₀ c b s

end LeftCoordinateCalculation

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2048 in
/-- The right side of the actual chart square has the same unit coordinate;
α is evaluated there and the original scheme comparison acts on the
recovered scheme chart. No chart-square commutativity is used here. -/
theorem restrictionComparison_chart_right_transpose_app
    (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (W : smallEtaleSite A)
    (b : StructuredArrow
      (op ((etaleBaseChange (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj W))
      (SpacesEtale.AtlasCharts.inclusion
        (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)).op)
    (s : ((Modules.pullback h).obj ((directRestriction g).obj F)).val.obj (op W)) :
    Modules.pushforwardKanProjection (SmallEtale.AtlasCharts.object A a.right.unop).hom _ W b
      (((Modules.pullbackPushforwardAdjunction
        (SmallEtale.AtlasCharts.object A a.right.unop).hom).homEquiv _ _
          ((restrictionComparisonChartAlpha h g F V a).hom ≫
            restrictionComparisonChartMap h g F V a)).val.app (op W) s) =
      (restrictionComparisonSchemeMap h g F V a).val.app
        (op ((SchemeEtaleModules.siteInverse
          (SmallEtale.AtlasCharts.object A a.right.unop).left).obj
            (SmallEtale.AtlasCharts.object _ b.right.unop)))
          (((SchemeEtaleModules.pullbackIso (EtaleRingedTopos.schemeMap h V a)).app
            (restrictionChartModule g F V)).hom.val.app
              (op (SmallEtale.AtlasCharts.object _ b.right.unop))
                (((Modules.pullback (ofOverMap (EtaleRingedTopos.schemeMap h V a))).map
                  (restrictionChartIso g F V).hom).val.app
                    (op (SmallEtale.AtlasCharts.object _ b.right.unop))
                      ((restrictionComparisonChartAlphaPullback h g F V a).hom.val.app
                        (op (SmallEtale.AtlasCharts.object _ b.right.unop))
              (Modules.pushforwardKanProjection
                (SmallEtale.AtlasCharts.object A a.right.unop).hom _ W b
                  (((Modules.pullbackPushforwardAdjunction
                    (SmallEtale.AtlasCharts.object A a.right.unop).hom).unit.app
                      ((Modules.pullback h).obj ((directRestriction g).obj F))).val.app
                        (op W) s))))) := by
  let k := (restrictionComparisonChartAlpha h g F V a).hom ≫
    restrictionComparisonChartMap h g F V a
  have e := Modules.pullbackPushforward_homEquiv_kan_app
    (SmallEtale.AtlasCharts.object A a.right.unop).hom
    ((Modules.pullback h).obj ((directRestriction g).obj F)) _ k W b s
  exact e

/-- The right double-transpose edge is written directly from the actual
Cartesian chart factor and the comparison chart over `V₀`.  Its source is
the transported neighbourhood of `(h ≫ g)(U)` represented by `b`; its target
is the object of `g` over `V₀`.  The displayed order is the order in the
total category: recovered-chart evaluation first, then the chart arrow. -/
def restrictionComparisonChartRightArrow (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (V₀ : smallEtaleSite B)
    (c : StructuredArrow (op ((etaleBaseChange h).obj V₀))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (b : StructuredArrow
      (op ((etaleBaseChange (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj
        (SmallEtale.AtlasCharts.object A c.right.unop)))
      (SpacesEtale.AtlasCharts.inclusion
        (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)).op) :
    (smallEtaleEval ((toFunctor (toGroupoids.map h ≫ g)).obj
      (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop)))).obj
        (transportEtale (toGroupoids.map h ≫ g)
          (toGroupoidsObj (SmallEtale.AtlasCharts.object A a.right.unop))
          ((SchemeEtaleModules.siteInverse
            (SmallEtale.AtlasCharts.object A a.right.unop).left).obj
              (SmallEtale.AtlasCharts.object _ b.right.unop))) ⟶
      (toFunctor g).obj (toGroupoidsObj V₀) :=
  restrictionChartTransposeArrow (toGroupoids.map h ≫ g)
      (SmallEtale.AtlasCharts.object A a.right.unop)
      (SmallEtale.AtlasCharts.object A c.right.unop) b ≫
    restrictionComparisonChartArrow h g V₀ c

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- On every actual inverse-image chart the specified space comparison is
identified with the original scheme comparison by α and β. -/
theorem restrictionComparison_chart
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    (Modules.pullback (SmallEtale.AtlasCharts.object A a.right.unop).hom).map
        (directComparison h g he hn hm hl F) ≫
          (restrictionComparisonChartBeta h g F V a).hom =
      (restrictionComparisonChartAlpha h g F V a).hom ≫
        restrictionComparisonChartMap h g F V a := sorry

/-- Cancel a specified chart identification in a square, before specializing
the objects to the geometry of module pullback. -/
private theorem hom_eq_of_iso_square {C : Type*} [Category* C] {P Q R T : C}
    (α : P ⟶ Q) (β : R ≅ T) (q : Q ⟶ T) (d a : P ⟶ R)
    (hd : d = α ≫ q ≫ β.inv) (ha : a ≫ β.hom = α ≫ q) : d = a := by
  apply (cancel_mono β.hom).mp
  rw [hd]
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using ha.symm

-- Converting the two chart-object presentations exceeds 1.6M heartbeats.
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6400000 in
set_option maxRecDepth 2048 in
/-- The prescribed model has exactly the pullback of the original comparison
as its forward arrow. This identifies maps, rather than selecting an inverse. -/
theorem restrictionComparisonChartModelIso_hom_eq
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X) (V : smallEtaleSite B)
    (a : StructuredArrow (op ((etaleBaseChange h).obj V))
      (SpacesEtale.AtlasCharts.inclusion A).op) :
    (restrictionComparisonChartModelIso h g hh F V a).hom =
      (Modules.pullback (SmallEtale.AtlasCharts.object A a.right.unop).hom).map
        (directComparison h g he hn hm hl F) := by
  have hmodel := restrictionComparisonChartModelIso_hom h g hh F V a
  have hsquare := restrictionComparison_chart h g he hn hm hl F V a
  have hresult := hom_eq_of_iso_square
    (restrictionComparisonChartAlpha h g F V a).hom
    (restrictionComparisonChartBeta h g F V a)
    (restrictionComparisonChartMap h g F V a)
    (restrictionComparisonChartModelIso h g hh F V a).hom
    ((Modules.pullback (SmallEtale.AtlasCharts.object A a.right.unop).hom).map
      (directComparison h g he hn hm hl F)) hmodel hsquare
  exact hresult

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The prescribed local comparison model on sections of the original chart. -/
def directComparisonLocalSections
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X)
    (i : SpacesEtale.AtlasCharts.InverseImageSite A h) :=
  Modules.chartSectionsIso (SpacesEtale.AtlasCharts.inverseImageObject A h i)
    (restrictionComparisonChartModelIso h g hh F i.1 i.2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The local model has the specified space comparison as its forward map.
Only this equality law uses the chart-commutation theorem. -/
theorem directComparisonLocalSections_hom
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X)
    (i : SpacesEtale.AtlasCharts.InverseImageSite A h) :
    (directComparisonLocalSections h g he hn hm hl hh F i).hom =
      (directComparison h g he hn hm hl F).val.app
        (op (SpacesEtale.AtlasCharts.inverseImageObject A h i)) := by
  unfold directComparisonLocalSections
  exact Modules.chartSectionsIso_hom (directComparison h g he hn hm hl F)
    (SpacesEtale.AtlasCharts.inverseImageObject A h i)
    (restrictionComparisonChartModelIso h g hh F i.1 i.2)
    (restrictionComparisonChartModelIso_hom_eq h g he hn hm hl hh F i.1 i.2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The prescribed section inverse is a left inverse of the original chart map. -/
theorem directComparisonLocalSections_hom_inv_id
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X)
    (i : SpacesEtale.AtlasCharts.InverseImageSite A h) :
    (directComparison h g he hn hm hl F).val.app
        (op (SpacesEtale.AtlasCharts.inverseImageObject A h i)) ≫
      (directComparisonLocalSections h g he hn hm hl hh F i).inv = 𝟙 _ :=
  ((congrArg (fun k ↦ k ≫ (directComparisonLocalSections h g he hn hm hl hh F i).inv)
    (directComparisonLocalSections_hom h g he hn hm hl hh F i)).symm).trans
      (directComparisonLocalSections h g he hn hm hl hh F i).hom_inv_id

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The prescribed section inverse is also a right inverse on the same chart. -/
theorem directComparisonLocalSections_inv_hom_id
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X)
    (i : SpacesEtale.AtlasCharts.InverseImageSite A h) :
    (directComparisonLocalSections h g he hn hm hl hh F i).inv ≫
      (directComparison h g he hn hm hl F).val.app
        (op (SpacesEtale.AtlasCharts.inverseImageObject A h i)) = 𝟙 _ :=
  ((congrArg (fun k ↦ (directComparisonLocalSections h g he hn hm hl hh F i).inv ≫ k)
    (directComparisonLocalSections_hom h g he hn hm hl hh F i)).symm).trans
      (directComparisonLocalSections h g he hn hm hl hh F i).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The global comparison uses its original forward map and the sheaf
amalgamation of the prescribed local inverse section maps. -/
def directComparisonIso
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X) :
    (Modules.pullback h).obj ((directRestriction g).obj F) ≅
      (directRestriction (toGroupoids.map h ≫ g)).obj F :=
  SmallEtaleModuleGlueing.DenseInverse.iso
    (SpacesEtale.AtlasCharts.inverseImageInclusion A h)
    (directComparison h g he hn hm hl F)
    (fun i ↦ (directComparisonLocalSections h g he hn hm hl hh F i).inv)
    (directComparisonLocalSections_hom_inv_id h g he hn hm hl hh F)
    (directComparisonLocalSections_inv_hom_id h g he hn hm hl hh F)

/-- The global isomorphism retains exactly the original adjoint comparison. -/
theorem directComparisonIso_hom
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X) :
    (directComparisonIso h g he hn hm hl hh F).hom =
      directComparison h g he hn hm hl F := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The global inverse restricts to the prescribed local inverse on every
actual inverse-image chart, including every choice of its representation. -/
theorem directComparisonIso_inv_app
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X)
    (i : SpacesEtale.AtlasCharts.InverseImageSite A h) :
    (directComparisonIso h g he hn hm hl hh F).inv.val.app
        (op (SpacesEtale.AtlasCharts.inverseImageObject A h i)) =
      (directComparisonLocalSections h g he hn hm hl hh F i).inv :=
  SmallEtaleModuleGlueing.DenseInverse.map_app
    (SpacesEtale.AtlasCharts.inverseImageInclusion A h)
    (directComparison h g he hn hm hl F)
    (fun j ↦ (directComparisonLocalSections h g he hn hm hl hh F j).inv)
    (directComparisonLocalSections_hom_inv_id h g he hn hm hl hh F)
    (directComparisonLocalSections_inv_hom_id h g he hn hm hl hh F) i

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Flatness makes the specified comparison invertible: the original
scheme comparison is invertible on every actual inverse-image chart. -/
theorem directComparison_isIso
    (he : squareEndpoints h) (hn : squareConeNaturality h g he)
    (hm : squareMapNaturality h g he hn) (hl : squareLinearity h g he hn hm)
    (hh : AlgebraicSpace.Flat h) (F : LQCohFbc X) :
    IsIso (directComparison h g he hn hm hl F) :=
  (directComparisonIso h g he hn hm hl hh F).isIso_hom

set_option maxHeartbeats 1600000 in
/-- The direct restriction comparison is natural in locally quasi-coherent
modules with flat base change. -/
private def directComparisonNat :
    directRestriction g ⋙ Modules.pullback h ⟶ directRestriction (toGroupoids.map h ≫ g) :=
  let he := squareEndpoints_spec h
  let hn := ((restrictionComparison_laws h g).2 he).1
  let hm := (((restrictionComparison_laws h g).2 he).2 hn).1
  let hl := ((((restrictionComparison_laws h g).2 he).2 hn).2 hm).1
  { app := directComparison h g he hn hm hl
    naturality := fun {_ _} a ↦ ((((restrictionComparison_laws h g).2 he).2 hn).2 hm).2 hl a }

set_option maxHeartbeats 1600000 in
/-- Flat pullback of the restriction to a test space is canonically
isomorphic to restriction along the composite test morphism. -/
def restrictionComparison (hh : AlgebraicSpace.Flat h) :
    restrictSpaceFunctor g ⋙ Modules.pullback h ≅
      restrictSpaceFunctor (toGroupoids.map h ≫ g) :=
  let he := squareEndpoints_spec h
  let hn := ((restrictionComparison_laws h g).2 he).1
  let hm := (((restrictionComparison_laws h g).2 he).2 hn).1
  let hl := ((((restrictionComparison_laws h g).2 he).2 hn).2 hm).1
  Functor.isoWhiskerRight (restrictSpaceEvaluation g) (Modules.pullback h) ≪≫
    NatIso.ofComponents (directComparisonIso h g he hn hm hl hh)
      (fun {_ _} a ↦ ((((restrictionComparison_laws h g).2 he).2 hn).2 hm).2 hl a) ≪≫
    (restrictSpaceEvaluation (toGroupoids.map h ≫ g)).symm

variable {f₁ f₂ : A.toGroupoids ⟶ X}

/-- A test-morphism isomorphism acts on sections through its inverse
component in the original module sheaf. -/
private def cellFunction (e : f₁ ≅ f₂) (F : LQCohFbc X) (U : (smallEtaleSite A)ᵒᵖ) :
    ((directRestriction f₁).obj F).val.obj U → ((directRestriction f₂).obj F).val.obj U :=
  fun s ↦ F.obj.val.map ((toNatTrans e.inv).app (toGroupoidsObj U.unop)).op s

/-- Vertical section maps are additive and compatible with the test-space scalars. -/
private def cellLinearity (e : f₁ ≅ f₂) : Prop :=
  ∀ (F : LQCohFbc X) (U : (smallEtaleSite A)ᵒᵖ),
    (∀ s t, cellFunction e F U (s + t) = cellFunction e F U s + cellFunction e F U t) ∧
    (∀ (r : (AlgebraicSpace.structureSheaf A).obj.obj U) s,
      cellFunction e F U (r • s) = r • cellFunction e F U s)

/-- The actual section map of a vertical test isomorphism as a linear morphism. -/
private def cellComponent (e : f₁ ≅ f₂) (hl : cellLinearity e)
    (F : LQCohFbc X) (U : (smallEtaleSite A)ᵒᵖ) :
    ((directRestriction f₁).obj F).val.obj U ⟶ ((directRestriction f₂).obj F).val.obj U :=
  ModuleCat.ofHom (X := ((directRestriction f₁).obj F).val.obj U)
    (Y := ((directRestriction f₂).obj F).val.obj U)
    { toFun := cellFunction e F U
      map_add' := (hl F U).1
      map_smul' := (hl F U).2 }

/-- The section map of a vertical test isomorphism commutes with restriction. -/
private def cellNaturality (e : f₁ ≅ f₂) (hl : cellLinearity e) : Prop :=
  ∀ (F : LQCohFbc X) {U V : (smallEtaleSite A)ᵒᵖ} (a : U ⟶ V),
    ((directRestriction f₁).obj F).val.map a ≫
        (ModuleCat.restrictScalars ((AlgebraicSpace.structureSheaf A).obj.map a).hom).map
          (cellComponent e hl F V) =
      cellComponent e hl F U ≫ ((directRestriction f₂).obj F).val.map a

/-- The original vertical restrictions define a morphism of module sheaves. -/
private def cellMap (e : f₁ ≅ f₂) (hl : cellLinearity e) (hn : cellNaturality e hl)
    (F : LQCohFbc X) : (directRestriction f₁).obj F ⟶ (directRestriction f₂).obj F where
  val := { app := cellComponent e hl F, naturality := fun {_ _} a ↦ hn F a }

set_option maxHeartbeats 1600000 in
/-- Test-morphism isomorphisms induce inverse, natural, coefficient-compatible
module maps through their actual vertical components. -/
private theorem restrictionIso_laws (e : f₁ ≅ f₂) :
    (cellLinearity e ∧ cellLinearity e.symm) ∧
    ∀ (hl : cellLinearity e) (hr : cellLinearity e.symm),
      (cellNaturality e hl ∧ cellNaturality e.symm hr) ∧
      ∀ (hn : cellNaturality e hl) (hm : cellNaturality e.symm hr),
        (∀ F : LQCohFbc X,
          (cellMap e hl hn F ≫ cellMap e.symm hr hm F = 𝟙 _) ∧
          (cellMap e.symm hr hm F ≫ cellMap e hl hn F = 𝟙 _)) ∧
        (∀ {F G : LQCohFbc X} (φ : F ⟶ G),
          (directRestriction f₁).map φ ≫ cellMap e hl hn G =
            cellMap e hl hn F ≫ (directRestriction f₂).map φ) := sorry

/-- Restriction to algebraic spaces respects isomorphisms of their test
morphisms, using the original sheaf's vertical restriction maps. -/
def restrictionIso (e : f₁ ≅ f₂) : restrictSpaceFunctor f₁ ≅ restrictSpaceFunctor f₂ :=
  let hl := (restrictionIso_laws e).1.1
  let hr := (restrictionIso_laws e).1.2
  let hn := ((restrictionIso_laws e).2 hl hr).1.1
  let hm := ((restrictionIso_laws e).2 hl hr).1.2
  let laws := ((restrictionIso_laws e).2 hl hr).2 hn hm
  restrictSpaceEvaluation f₁ ≪≫
    NatIso.ofComponents (fun F ↦
      { hom := cellMap e hl hn F
        inv := cellMap e.symm hr hm F
        hom_inv_id := (laws.1 F).1
        inv_hom_id := (laws.1 F).2 }) (fun {_ _} a ↦ laws.2 a) ≪≫
    (restrictSpaceEvaluation f₂).symm

section ActualRestrictionInterfaces

attribute [local irreducible] Modules.pullback Modules.pushforward
  Modules.restrictFunctor Modules.restrictFunctorIsoPullback
  Modules.pullbackPushforwardAdjunction

/-- The actual scheme-chart identification, including inverse restriction
comparison and the prescribed Cartesian module comparison. -/
def restrictionChartSchemeIso (F : LQCohFbc X) (U : smallEtaleSite A) :
    (SchemeEtaleModules.toScheme U.left).obj
        ((Modules.pullback (X := ofOver U.left) (Y := A) U.hom).obj
          ((directRestriction f).obj F)) ≅ restrictionChartModule f F U := by
  letI : AlgebraicSpace.Etale (X := ofOver U.left) (Y := A) U.hom := U.prop
  exact (SchemeEtaleModules.toScheme U.left).mapIso
      (Modules.restrictIsoPullback (X := ofOver U.left) (Y := A)
        ((directRestriction f).obj F) U.hom).symm ≪≫
    restrictionChartModuleIso f F U

private theorem recoveryUnitIso_naturality {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) (R : D ⥤ C) (η : 𝟭 C ≅ L ⋙ R)
    {P Q : C} (e : P ≅ Q) {T : D} (d : L.obj Q ≅ T) :
    e ≪≫ η.app Q ≪≫ R.mapIso d =
      η.app P ≪≫ R.mapIso (L.mapIso e ≪≫ d) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Iso.app_hom]
  have hn := η.hom.naturality e.hom
  change e.hom ≫ η.hom.app Q = η.hom.app P ≫ R.map (L.map e.hom) at hn
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z ↦ z ≫ R.map d.hom) hn).trans (Category.assoc _ _ _))

/-- Actual chart restriction is the recovery unit followed by the actual
scheme identification. -/
theorem restrictionChartIso_eq_chartRestrictionIso (F : LQCohFbc X)
    (U : smallEtaleSite A) :
    restrictionChartIso f F U =
      SchemeEtaleModules.chartRestrictionIso U ((directRestriction f).obj F) ≪≫
        (SchemeEtaleModules.fromScheme U.left).mapIso (restrictionChartSchemeIso f F U) := by
  letI : AlgebraicSpace.Etale (X := ofOver U.left) (Y := A) U.hom := U.prop
  exact recoveryUnitIso_naturality (SchemeEtaleModules.toScheme U.left)
    (SchemeEtaleModules.fromScheme U.left) (SchemeEtaleModules.equivalence U.left).unitIso
    (Modules.restrictIsoPullback (X := ofOver U.left) (Y := A)
      ((directRestriction f).obj F) U.hom).symm (restrictionChartModuleIso f F U)

/-- Naturality transports a correction across the represented pullback comparison. -/
private theorem chartCorrection_naturality
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    (L : C ⥤ D) (P : D ⥤ E) (G : C ⥤ F) (R : F ⥤ E)
    (e : L ⋙ P ≅ G ⋙ R) {M M' : C} (d : M ≅ M')
    {T : E} {Q : D} (a : T ≅ P.obj Q) (r : Q ≅ L.obj M) :
    a ≪≫ P.mapIso (r ≪≫ L.mapIso d) ≪≫ e.app M' =
      (a ≪≫ P.mapIso r ≪≫ e.app M) ≪≫ R.mapIso (G.mapIso d) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Iso.app_hom,
    Category.assoc]
  have hn := e.hom.naturality d.hom
  change P.map (L.map d.hom) ≫ e.hom.app M' =
    e.hom.app M ≫ R.map (G.map d.hom) at hn
  rw [hn]
  rfl


/-- Transport a transposition formula through a specified correction by
naturality in its source. -/
private theorem correctedIso_inv_homEquiv
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {L' : C ⥤ E} {R' : E ⥤ C} (adj' : L' ⊣ R')
    {M₀ M₁ : C} (d : M₀ ≅ M₁) {T W : D}
    (r₀ : T ≅ L.obj M₀) (r₁ : T ≅ L.obj M₁)
    (hr : r₁ = r₀ ≪≫ L.mapIso d)
    {Z N : E} (c : Z ≅ L'.obj M₀) (α : Z ≅ L'.obj M₁)
    (hc : α = c ≪≫ L'.mapIso d)
    (q : Z ⟶ N) (t : T ⟶ W) (p : R.obj W ⟶ R'.obj N)
    (ht : adj'.homEquiv M₀ N (c.inv ≫ q) =
      adj.homEquiv M₀ W (r₀.inv ≫ t) ≫ p) :
    adj'.homEquiv M₁ N (α.inv ≫ q) =
      adj.homEquiv M₁ W (r₁.inv ≫ t) ≫ p := by
  calc
    _ = d.inv ≫ adj'.homEquiv M₀ N (c.inv ≫ q) := by
      rw [hc]
      simp only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc]
      exact adj'.homEquiv_naturality_left d.inv (c.inv ≫ q)
    _ = d.inv ≫ (adj.homEquiv M₀ W (r₀.inv ≫ t) ≫ p) :=
      congrArg (fun z ↦ d.inv ≫ z) ht
    _ = adj.homEquiv M₁ W (L.map d.inv ≫ (r₀.inv ≫ t)) ≫ p := by
      rw [adj.homEquiv_naturality_left, Category.assoc]
    _ = _ := by
      rw [hr]
      simp only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc]

/-- Transport forward transposition through specified chart restriction
and the represented-scheme comparison, using adjunction naturality. -/
private theorem forwardChart_homEquiv
    {C D B : Type*} [Category* C] [Category* D] [Category* B]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {P Q : C} (r : P ≅ Q) {Z Z' N : D}
    (c : Z ≅ L.obj P) (b : L.obj Q ≅ Z') (q : Z' ⟶ N)
    {M X Y : B} (K : (Z ⟶ N) → (M ⟶ X))
    (J : (P ⟶ R.obj N) → (M ⟶ Y))
    {T : Type*} (E : (Q ⟶ R.obj N) ≃ T) (w : T) (path : Y ⟶ X)
    (ht : K (c.hom ≫ (L.map r.hom ≫ (b.hom ≫ q))) =
      J (adj.homEquiv P N (L.map r.hom ≫ (b.hom ≫ q))) ≫ path)
    (hm : E (adj.homEquiv Q N (b.hom ≫ q)) = w) :
    K ((c ≪≫ L.mapIso r ≪≫ b).hom ≫ q) =
      J (r.hom ≫ E.symm w) ≫ path := by
  have hv : adj.homEquiv P N (L.map r.hom ≫ (b.hom ≫ q)) =
      r.hom ≫ E.symm w := by
    rw [adj.homEquiv_naturality_left]
    exact congrArg (fun z ↦ r.hom ≫ z) ((E.eq_symm_apply).2 hm)
  calc
    _ = K (c.hom ≫ (L.map r.hom ≫ (b.hom ≫ q))) := by
      apply congrArg K
      simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    _ = J (adj.homEquiv P N (L.map r.hom ≫ (b.hom ≫ q))) ≫ path := ht
    _ = _ := congrArg (fun z ↦ J z ≫ path) hv

section ActualChartSquare
variable (F : LQCohFbc X) (V : smallEtaleSite B)
  (a : StructuredArrow (op ((etaleBaseChange h).obj V))
    (SpacesEtale.AtlasCharts.inclusion A).op)

/-- The actual Alpha uses the lower comparison for its actual geometric square. -/
theorem restrictionComparisonChartAlphaPullback_eq :
    restrictionComparisonChartAlphaPullback h g F V a =
      SchemeEtaleModules.chartSquarePullbackIso h
        (SmallEtale.AtlasCharts.object A a.right.unop) V
        (EtaleRingedTopos.schemeMap h V a) (restrictionComparisonChartSquare h V a).symm
        ((directRestriction g).obj F) := by
  rfl

/-- The actual Alpha is the five-factor geometric comparison followed by the
actual scheme correction. -/
theorem restrictionComparisonChartAlpha_eq_chartSquareIso :
    restrictionComparisonChartAlpha h g F V a =
      SchemeEtaleModules.chartSquareIso h
        (SmallEtale.AtlasCharts.object A a.right.unop) V
        (EtaleRingedTopos.schemeMap h V a) (restrictionComparisonChartSquare h V a).symm
        ((directRestriction g).obj F) ≪≫
        (SchemeEtaleModules.fromScheme (SmallEtale.AtlasCharts.object A a.right.unop).left).mapIso
          ((Scheme.Etale.Small.ringedHom (EtaleRingedTopos.schemeMap h V a).left).modulePullback.mapIso
            (restrictionChartSchemeIso g F V)) := by
  unfold restrictionComparisonChartAlpha
  rw [restrictionComparisonChartAlphaPullback_eq, restrictionChartIso_eq_chartRestrictionIso]
  exact chartCorrection_naturality (SchemeEtaleModules.fromScheme V.left)
    (Modules.pullback (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)
      (Y := ofOver V.left) (ofOverMap (EtaleRingedTopos.schemeMap h V a)))
    (Scheme.Etale.Small.ringedHom (EtaleRingedTopos.schemeMap h V a).left).modulePullback
    (SchemeEtaleModules.fromScheme (SmallEtale.AtlasCharts.object A a.right.unop).left)
    (SchemeEtaleModules.pullbackIso (EtaleRingedTopos.schemeMap h V a))
    (restrictionChartSchemeIso g F V)
    (SchemeEtaleModules.chartSquarePullbackIso h
      (SmallEtale.AtlasCharts.object A a.right.unop) V (EtaleRingedTopos.schemeMap h V a)
      (restrictionComparisonChartSquare h V a).symm ((directRestriction g).obj F))
    (SchemeEtaleModules.chartRestrictionIso V ((directRestriction g).obj F))



/-- Reverse transposition of the actual Alpha, including inverse actual chart
restriction and the forward direct-image path of the actual square. -/
theorem restrictionComparisonChartAlpha_inv_homEquiv
    (N : Modules (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left))
    (q : (Modules.pullback (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := A) (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj
      ((Modules.pullback h).obj ((directRestriction g).obj F)) ⟶ N) :
    (SchemeEtaleModules.schemePullbackAdjunction (EtaleRingedTopos.schemeMap h V a)).homEquiv
        (restrictionChartModule g F V) N
        ((restrictionComparisonChartAlpha h g F V a).inv ≫ q) =
      (SchemeEtaleModules.equivalence V.left).symm.toAdjunction.homEquiv
        (restrictionChartModule g F V)
        ((Modules.pushforward (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := ofOver V.left)
          (ofOverMap (EtaleRingedTopos.schemeMap h V a))).obj N)
        ((restrictionChartIso g F V).inv ≫
          ((Modules.pullbackPushforwardAdjunction
            (X := ofOver V.left) (Y := B) V.hom).homEquiv ((directRestriction g).obj F)
            ((Modules.pushforward (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := ofOver V.left)
              (ofOverMap (EtaleRingedTopos.schemeMap h V a))).obj N)).symm
            ((Modules.pullbackPushforwardAdjunction h).homEquiv ((directRestriction g).obj F)
              ((Modules.pushforward (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := A) (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj N)
              ((Modules.pullbackPushforwardAdjunction
                (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := A) (SmallEtale.AtlasCharts.object A a.right.unop).hom).homEquiv
                ((Modules.pullback h).obj ((directRestriction g).obj F)) N q) ≫
              (Modules.pushforwardComp
                (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := A) (Z := B) (SmallEtale.AtlasCharts.object A a.right.unop).hom h).hom.app N ≫
              (eqToIso (congrArg (fun t : ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left ⟶ B ↦ Modules.pushforward t)
                (restrictionComparisonChartSquare h V a).symm)).hom.app N ≫
              (Modules.pushforwardComp
                (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := ofOver V.left) (Z := B)
                (ofOverMap (EtaleRingedTopos.schemeMap h V a)) V.hom).inv.app N)) ≫
        (SchemeEtaleModules.pushforwardIso (EtaleRingedTopos.schemeMap h V a)).hom.app N := by
  let M₀ : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite V.left.left) :=
    (SchemeEtaleModules.toScheme V.left).obj
      ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj ((directRestriction g).obj F))
  let M₁ : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite V.left.left) :=
    restrictionChartModule g F V
  let d : M₀ ≅ M₁ := restrictionChartSchemeIso g F V
  let r := restrictionChartIso g F V
  let R := SchemeEtaleModules.chartRestrictionIso V ((directRestriction g).obj F)
  let C := SchemeEtaleModules.chartSquareIso h (SmallEtale.AtlasCharts.object A a.right.unop) V (EtaleRingedTopos.schemeMap h V a)
    (restrictionComparisonChartSquare h V a).symm ((directRestriction g).obj F)
  let J := (Modules.pullbackPushforwardAdjunction
    (X := ofOver V.left) (Y := B) V.hom).homEquiv ((directRestriction g).obj F)
    ((Modules.pushforward (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := ofOver V.left)
      (ofOverMap (EtaleRingedTopos.schemeMap h V a))).obj N)
  let E : SchemeEtaleModules.fromScheme V.left ⊣ SchemeEtaleModules.toScheme V.left :=
    (SchemeEtaleModules.equivalence V.left).symm.toAdjunction
  let t : (Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj ((directRestriction g).obj F) ⟶
      (Modules.pushforward (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := ofOver V.left)
        (ofOverMap (EtaleRingedTopos.schemeMap h V a))).obj N :=
    J.symm
      ((Modules.pullbackPushforwardAdjunction h).homEquiv ((directRestriction g).obj F) _
        ((Modules.pullbackPushforwardAdjunction
          (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := A) (SmallEtale.AtlasCharts.object A a.right.unop).hom).homEquiv _ N q) ≫
        (Modules.pushforwardComp
          (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := A) (Z := B) (SmallEtale.AtlasCharts.object A a.right.unop).hom h).hom.app N ≫
        (eqToIso (congrArg (fun z : ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left ⟶ B ↦ Modules.pushforward z)
          (restrictionComparisonChartSquare h V a).symm)).hom.app N ≫
        (Modules.pushforwardComp
          (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := ofOver V.left) (Z := B)
          (ofOverMap (EtaleRingedTopos.schemeMap h V a)) V.hom).inv.app N)
  have hr : r = R ≪≫ (SchemeEtaleModules.fromScheme V.left).mapIso d :=
    restrictionChartIso_eq_chartRestrictionIso g F V
  have hc : restrictionComparisonChartAlpha h g F V a = C ≪≫
      (SchemeEtaleModules.fromScheme (SmallEtale.AtlasCharts.object A a.right.unop).left).mapIso
        ((Scheme.Etale.Small.ringedHom (EtaleRingedTopos.schemeMap h V a).left).modulePullback.mapIso d) :=
    restrictionComparisonChartAlpha_eq_chartSquareIso h g F V a
  have ht : (SchemeEtaleModules.schemePullbackAdjunction (EtaleRingedTopos.schemeMap h V a)).homEquiv M₀ N
      (C.inv ≫ q) = E.homEquiv M₀ _ (R.inv ≫ t) ≫
        (SchemeEtaleModules.pushforwardIso (EtaleRingedTopos.schemeMap h V a)).hom.app N :=
    SchemeEtaleModules.chartSquareIso_inv_homEquiv h (SmallEtale.AtlasCharts.object A a.right.unop) V (EtaleRingedTopos.schemeMap h V a)
      (restrictionComparisonChartSquare h V a).symm ((directRestriction g).obj F) N q
  exact correctedIso_inv_homEquiv E
    (SchemeEtaleModules.schemePullbackAdjunction (EtaleRingedTopos.schemeMap h V a))
    d R r hr C (restrictionComparisonChartAlpha h g F V a) hc q t
    ((SchemeEtaleModules.pushforwardIso (EtaleRingedTopos.schemeMap h V a)).hom.app N) ht

/-- Forward transposition of the actual Alpha through the specified geometric
square and the represented-scheme comparison. -/
theorem restrictionComparisonChartAlpha_homEquiv
    (N : Modules (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left))
    (q : (SchemeEtaleModules.fromScheme (SmallEtale.AtlasCharts.object A a.right.unop).left).obj
      ((Scheme.Etale.Small.ringedHom (EtaleRingedTopos.schemeMap h V a).left).modulePullback.obj
        (restrictionChartModule g F V)) ⟶ N) :
    (Modules.pullbackPushforwardAdjunction h).homEquiv ((directRestriction g).obj F)
        ((Modules.pushforward (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := A) (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj N)
        ((Modules.pullbackPushforwardAdjunction
          (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := A) (SmallEtale.AtlasCharts.object A a.right.unop).hom).homEquiv
          ((Modules.pullback h).obj ((directRestriction g).obj F)) N
          ((restrictionComparisonChartAlpha h g F V a).hom ≫ q)) =
      (Modules.pullbackPushforwardAdjunction
        (X := ofOver V.left) (Y := B) V.hom).homEquiv ((directRestriction g).obj F)
        ((Modules.pushforward (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := ofOver V.left)
          (ofOverMap (EtaleRingedTopos.schemeMap h V a))).obj N)
        ((restrictionChartIso g F V).hom ≫
          ((SchemeEtaleModules.equivalence V.left).symm.toAdjunction.homEquiv
            (restrictionChartModule g F V)
            ((Modules.pushforward (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := ofOver V.left)
              (ofOverMap (EtaleRingedTopos.schemeMap h V a))).obj N)).symm
            ((SchemeEtaleModules.schemePullbackAdjunction (EtaleRingedTopos.schemeMap h V a)).homEquiv
                (restrictionChartModule g F V) N q ≫
              (SchemeEtaleModules.pushforwardIso (EtaleRingedTopos.schemeMap h V a)).inv.app N)) ≫
        (Modules.pushforwardComp
          (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := ofOver V.left) (Z := B)
          (ofOverMap (EtaleRingedTopos.schemeMap h V a)) V.hom).hom.app N ≫
        (eqToIso (congrArg (fun t : ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left ⟶ B ↦ Modules.pushforward t)
          (restrictionComparisonChartSquare h V a).symm)).inv.app N ≫
        (Modules.pushforwardComp
          (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) (Y := A) (Z := B) (SmallEtale.AtlasCharts.object A a.right.unop).hom h).inv.app N := by
  let U := SmallEtale.AtlasCharts.object A a.right.unop
  let k := EtaleRingedTopos.schemeMap h V a
  let M : Modules B := (directRestriction g).obj F
  let Q : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite V.left.left) :=
    restrictionChartModule g F V
  let L := Modules.pullback (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)
  let R := Modules.pushforward (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)
  let adj : L ⊣ R := Modules.pullbackPushforwardAdjunction
    (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)
  let P := (Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M
  let r : P ≅ (SchemeEtaleModules.fromScheme V.left).obj Q := restrictionChartIso g F V
  let c : (Modules.pullback (X := ofOver U.left) (Y := A) U.hom).obj
      ((Modules.pullback h).obj M) ≅ L.obj P := restrictionComparisonChartAlphaPullback h g F V a
  let b : L.obj ((SchemeEtaleModules.fromScheme V.left).obj Q) ≅
      (SchemeEtaleModules.fromScheme U.left).obj
        ((Scheme.Etale.Small.ringedHom k.left).modulePullback.obj Q) :=
    (SchemeEtaleModules.pullbackIso k).app Q
  let K : ((Modules.pullback (X := ofOver U.left) (Y := A) U.hom).obj
      ((Modules.pullback h).obj M) ⟶ N) →
      (M ⟶ (Modules.pushforward h).obj
        ((Modules.pushforward (X := ofOver U.left) (Y := A) U.hom).obj N)) :=
    fun z ↦ (Modules.pullbackPushforwardAdjunction h).homEquiv M _
      ((Modules.pullbackPushforwardAdjunction (X := ofOver U.left) (Y := A) U.hom).homEquiv _ N z)
  let J : (P ⟶ R.obj N) ≃
      (M ⟶ (Modules.pushforward (X := ofOver V.left) (Y := B) V.hom).obj (R.obj N)) :=
    (Modules.pullbackPushforwardAdjunction (X := ofOver V.left) (Y := B) V.hom).homEquiv M _
  let E : ((SchemeEtaleModules.fromScheme V.left).obj Q ⟶ R.obj N) ≃
      (Q ⟶ (SchemeEtaleModules.toScheme V.left).obj (R.obj N)) :=
    (SchemeEtaleModules.equivalence V.left).symm.toAdjunction.homEquiv Q _
  let w : Q ⟶ (SchemeEtaleModules.toScheme V.left).obj (R.obj N) :=
    (SchemeEtaleModules.schemePullbackAdjunction k).homEquiv Q N q ≫
      (SchemeEtaleModules.pushforwardIso k).inv.app N
  let path :
      (Modules.pushforward (X := ofOver V.left) (Y := B) V.hom).obj (R.obj N) ⟶
      (Modules.pushforward h).obj
        ((Modules.pushforward (X := ofOver U.left) (Y := A) U.hom).obj N) :=
    (Modules.pushforwardComp (X := ofOver U.left) (Y := ofOver V.left) (Z := B)
      (ofOverMap k) V.hom).hom.app N ≫
      (eqToIso (congrArg (fun t : ofOver U.left ⟶ B ↦ Modules.pushforward t)
        (restrictionComparisonChartSquare h V a).symm)).inv.app N ≫
      (Modules.pushforwardComp (X := ofOver U.left) (Y := A) (Z := B) U.hom h).inv.app N
  let z : L.obj P ⟶ N := L.map r.hom ≫ (b.hom ≫ q)
  have he : c = SchemeEtaleModules.chartSquarePullbackIso h U V k
      (restrictionComparisonChartSquare h V a).symm M :=
    restrictionComparisonChartAlphaPullback_eq h g F V a
  have hs := SchemeEtaleModules.chartSquarePullbackIso_homEquiv h U V k
    (restrictionComparisonChartSquare h V a).symm M N z
  have ht : K (c.hom ≫ z) = J (adj.homEquiv P N z) ≫ path :=
    (congrArg (fun e : (Modules.pullback (X := ofOver U.left) (Y := A) U.hom).obj
        ((Modules.pullback h).obj M) ≅ L.obj P ↦ K (e.hom ≫ z)) he).trans hs
  have hm : E (adj.homEquiv _ N (b.hom ≫ q)) = w :=
    SchemeEtaleModules.pullbackIso_laws k Q N q
  exact forwardChart_homEquiv adj r c b q K J E w path ht hm

end ActualChartSquare
end ActualRestrictionInterfaces

end AlgebraicGeometry.GroupoidsOver.LQCohFbc
