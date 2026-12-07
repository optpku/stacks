module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import Mathlib.CategoryTheory.PUnit
public import ReasLib.CategoryTheory.Sites.Chaotic

/-!
# The punctual model of global sections

For a ringed site `X`, this file makes the one-object ringed site with coefficient
ring `Γ(X, 𝒪_X)`.  The map from the constant presheaf of global sections to
`𝒪_X` is the limit cone projection, so the resulting ringed-topos morphism is
canonical.  The module comparison is then the explicit comparison from
`GlobalSections`, with both directions retained as actual linear maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MorphismOfTopoiIn

noncomputable section

universe uX vX w z

namespace RingedSite.ToposHom

/-- The one-object site used for the punctual presentation of `X`. -/
abbrev punctualSite := Discrete PUnit.{1}

/-- The unique object of the punctual site. -/
abbrev punctualPoint : punctualSite := ⟨PUnit.unit⟩

/-- The unique point is initial in the opposite punctual category. -/
def punctualPointIsInitial : IsInitial (op (punctualPoint : punctualSite)) :=
  IsInitial.ofUniqueHom
    (fun U : punctualSiteᵒᵖ ↦ eqToHom (Subsingleton.elim (op punctualPoint) U)) (by
      intro U f
      exact Subsingleton.elim _ _)

/-- The chaotic (bottom) topology on the punctual site. -/
abbrev punctualTopology : GrothendieckTopology punctualSite := ⊥

/-- The constant sheaf with value the actual global-sections ring of `X`. -/
noncomputable abbrev punctualStructureSheaf
    (X : RingedSite.{uX, vX, w})
    [UnivLE.{uX, w}] :
    Sheaf punctualTopology RingCat.{w} :=
  ⟨(Functor.const _).obj (Hom.globalSectionsRing X), Presheaf.isSheaf_bot _⟩

/-- The punctual ringed site attached to `X`. -/
noncomputable abbrev punctualRingedSite
    (X : RingedSite.{uX, vX, w})
    [UnivLE.{uX, w}] : RingedSite.{0, 0, w} :=
  RingedSite.ofRingSheaf punctualTopology (punctualStructureSheaf X)

/-- Evaluation identifies the global sections of the punctual structure sheaf
with the original global-sections ring.  The inverse is the constant cone. -/
noncomputable def punctualGlobalSectionsRingIso
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}] :
    Hom.globalSectionsRing (punctualRingedSite X) ≅ Hom.globalSectionsRing X where
  hom := limit.π (punctualStructureSheaf X).obj (op punctualPoint)
  inv := limit.lift (punctualStructureSheaf X).obj
    ⟨Hom.globalSectionsRing X, 𝟙 _⟩
  hom_inv_id := by
    apply limit.hom_ext
    intro U
    have hU : U = op punctualPoint := Subsingleton.elim _ _
    subst U
    simp only [Category.assoc, limit.lift_π, NatTrans.id_app,
      Category.id_comp]
    exact Category.comp_id _
  inv_hom_id := by exact limit.lift_π _ _

/-- The forward ring map is literal evaluation at the unique point. -/
@[simp]
theorem punctualGlobalSectionsRingIso_hom
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}] :
    (punctualGlobalSectionsRingIso X).hom =
      limit.π (punctualStructureSheaf X).obj (op punctualPoint) := rfl

/-- Every component of the inverse ring map is the identity. -/
@[reassoc (attr := simp)]
theorem punctualGlobalSectionsRingIso_inv_π
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    (U : (punctualRingedSite X).carrierᵒᵖ) :
    (punctualGlobalSectionsRingIso X).inv ≫
      limit.π (punctualStructureSheaf X).obj U = 𝟙 _ := by
  exact limit.lift_π _ U

/-- Transport between modules over the two canonically identified rings.
Both functors are restriction of scalars along the displayed ring maps. -/
noncomputable def punctualGlobalSectionsModuleEquivalence
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}] :
    _root_.ModuleCat.{z} (Hom.globalSectionsRing (punctualRingedSite X)) ≌
      _root_.ModuleCat.{z} (Hom.globalSectionsRing X) :=
  _root_.ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (punctualGlobalSectionsRingIso X).symm.ringCatIsoToRingEquiv

/-- Forward transport uses the constant-cone ring map. -/
@[simp]
theorem punctualGlobalSectionsModuleEquivalence_functor
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}] :
    (punctualGlobalSectionsModuleEquivalence X).functor =
      _root_.ModuleCat.restrictScalars.{z} (punctualGlobalSectionsRingIso X).inv.hom := rfl

/-- Reverse transport uses the evaluation ring map. -/
@[simp]
theorem punctualGlobalSectionsModuleEquivalence_inverse
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}] :
    (punctualGlobalSectionsModuleEquivalence X).inverse =
      _root_.ModuleCat.restrictScalars.{z} (punctualGlobalSectionsRingIso X).hom.hom := rfl

/-- A module sheaf on the point is evaluated over the actual ring `Γ(X, 𝒪_X)`. -/
noncomputable def punctualModuleEvaluation
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}] :
    SheafOfModules.{z} (punctualRingedSite X).structureSheaf ⥤
      _root_.ModuleCat.{z} (Hom.globalSectionsRing X) :=
  SheafOfModules.evaluation _ (op punctualPoint)

/-- The constant module sheaf attached to an actual global-sections module. -/
noncomputable def punctualConstantModule
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    (M : _root_.ModuleCat.{z} (Hom.globalSectionsRing X)) :
    SheafOfModules.{z} (punctualRingedSite X).structureSheaf where
  val :=
    { obj := fun _ ↦ M
      map := fun _ ↦ _root_.ModuleCat.ofHom
        { toFun := fun x ↦ x
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_id := by intro U; ext x; rfl
      map_comp := by intros; ext x; rfl }
  isSheaf := Presheaf.isSheaf_bot _

/-- Constant module sheaves, on objects and on linear maps. -/
noncomputable def punctualConstantModuleFunctor
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}] :
    _root_.ModuleCat.{z} (Hom.globalSectionsRing X) ⥤
      SheafOfModules.{z} (punctualRingedSite X).structureSheaf where
  obj := punctualConstantModule X
  map f := ⟨{ app := fun _ ↦ f, naturality := by intros; ext x; rfl }⟩
  map_id := by intro M; rfl
  map_comp := by intros; rfl

/-- The forward map from a punctual module sheaf to its constant value. -/
noncomputable def punctualModuleToConstant
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    (M : SheafOfModules.{z} (punctualRingedSite X).structureSheaf) :
    M ⟶ punctualConstantModule X ((punctualModuleEvaluation X).obj M) where
  val :=
    { app := fun U ↦ _root_.ModuleCat.ofHom
        (M.val.map (eqToHom (Subsingleton.elim U (op punctualPoint)))).hom
      naturality := by
        intro U V f
        have hU : U = op punctualPoint := Subsingleton.elim _ _
        have hV : V = op punctualPoint := Subsingleton.elim _ _
        subst U V
        have hf : f = 𝟙 (op punctualPoint) := Subsingleton.elim _ _
        subst f
        ext x
        simp }

/-- The reverse map from the constant value to a punctual module sheaf. -/
noncomputable def punctualModuleFromConstant
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    (M : SheafOfModules.{z} (punctualRingedSite X).structureSheaf) :
    punctualConstantModule X ((punctualModuleEvaluation X).obj M) ⟶ M where
  val :=
    { app := fun U ↦ _root_.ModuleCat.ofHom
        (M.val.map (eqToHom (Subsingleton.elim (op punctualPoint) U))).hom
      naturality := by
        intro U V f
        have hU : U = op punctualPoint := Subsingleton.elim _ _
        have hV : V = op punctualPoint := Subsingleton.elim _ _
        subst U V
        have hf : f = 𝟙 (op punctualPoint) := Subsingleton.elim _ _
        subst f
        ext x
        simp }

/-- The forward unit component is the module's restriction to the point. -/
@[simp]
theorem punctualModuleToConstant_app_apply
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    (M : SheafOfModules.{z} (punctualRingedSite X).structureSheaf)
    (U : (punctualRingedSite X).carrierᵒᵖ) (x : M.val.obj U) :
    (punctualModuleToConstant X M).val.app U x =
      M.val.map (eqToHom (Subsingleton.elim U (op punctualPoint))) x := rfl

/-- The reverse unit component is restriction from the point. -/
@[simp]
theorem punctualModuleFromConstant_app_apply
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    (M : SheafOfModules.{z} (punctualRingedSite X).structureSheaf)
    (U : (punctualRingedSite X).carrierᵒᵖ) (x : M.val.obj (op punctualPoint)) :
    (punctualModuleFromConstant X M).val.app U x =
      M.val.map (eqToHom (Subsingleton.elim (op punctualPoint) U)) x := rfl

/-- An arbitrary punctual module sheaf is its constant value at the point.
Both maps are the restriction maps along the unique arrows to and from the point. -/
noncomputable def punctualModuleUnitIso
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    (M : SheafOfModules.{z} (punctualRingedSite X).structureSheaf) :
    M ≅ punctualConstantModule X ((punctualModuleEvaluation X).obj M) where
  hom := punctualModuleToConstant X M
  inv := punctualModuleFromConstant X M
  hom_inv_id := by
    ext U x
    have hU : U = op punctualPoint := Subsingleton.elim _ _
    subst U
    simp [punctualModuleToConstant, punctualModuleFromConstant]
    rfl
  inv_hom_id := by
    ext U x
    have hU : U = op punctualPoint := Subsingleton.elim _ _
    subst U
    simp [punctualModuleToConstant, punctualModuleFromConstant]
    rfl

/-- The punctual module category and modules over the actual global-sections
ring are equivalent, with explicit evaluation and constant-sheaf functors. -/
noncomputable def punctualModuleEquivalence
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}] :
    SheafOfModules.{z} (punctualRingedSite X).structureSheaf ≌
      _root_.ModuleCat.{z} (Hom.globalSectionsRing X) where
  functor := punctualModuleEvaluation X
  inverse := punctualConstantModuleFunctor X
  unitIso := NatIso.ofComponents (punctualModuleUnitIso X) (by
    intro M N f
    ext U x
    have hU : U = op punctualPoint := Subsingleton.elim _ _
    subst U
    simp [punctualModuleUnitIso, punctualModuleToConstant, punctualModuleFromConstant]
    rfl)
  counitIso := Iso.refl _
  functor_unitIso_comp := by
    intro M
    ext x
    simp [punctualModuleUnitIso, punctualModuleToConstant, punctualModuleFromConstant,
      punctualModuleEvaluation]
    rfl

/-- Evaluation of a punctual module-sheaf morphism is its component at the point. -/
@[simp]
theorem punctualModuleEvaluation_map
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    {M N : SheafOfModules.{z} (punctualRingedSite X).structureSheaf} (f : M ⟶ N) :
    (punctualModuleEvaluation X).map f = f.val.app (op punctualPoint) := rfl

/-- The constant-sheaf functor retains each prescribed module literally. -/
@[simp]
theorem punctualConstantModule_obj
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    (M : _root_.ModuleCat.{z} (Hom.globalSectionsRing X))
    (U : (punctualRingedSite X).carrierᵒᵖ) :
    (punctualConstantModule X M).val.obj U = M := rfl

/-- Each component of a constant module-sheaf morphism is the given linear map. -/
@[simp]
theorem punctualConstantModuleFunctor_map_app
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    {M N : _root_.ModuleCat.{z} (Hom.globalSectionsRing X)} (f : M ⟶ N)
    (U : (punctualRingedSite X).carrierᵒᵖ) :
    ((punctualConstantModuleFunctor X).map f).val.app U = f := rfl

/-- Punctual global sections, as modules over the punctual limit ring, are
evaluation with scalars restricted along the explicit evaluation ring map. -/
noncomputable def punctualModuleGlobalSectionsIso
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    (M : SheafOfModules.{w} (punctualRingedSite X).structureSheaf) :
    Hom.moduleGlobalSectionsObject.{w} (punctualRingedSite X) M ≅
      (punctualGlobalSectionsModuleEquivalence X).inverse.obj
        ((punctualModuleEvaluation X).obj M) :=
  IsLimit.conePointUniqueUpToIso
    (limit.isLimit (Hom.moduleGlobalSectionsDiagram (punctualRingedSite X) M))
    (limitOfDiagramInitial punctualPointIsInitial _)

/-- The forward module map is the actual limit projection at the point. -/
@[simp]
theorem punctualModuleGlobalSectionsIso_hom
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    (M : SheafOfModules.{w} (punctualRingedSite X).structureSheaf) :
    (punctualModuleGlobalSectionsIso X M).hom =
      limit.π (Hom.moduleGlobalSectionsDiagram (punctualRingedSite X) M)
        (op punctualPoint) := rfl

/-- The inverse module map is the cone whose components are restriction
along the unique arrows from the point. -/
@[reassoc (attr := simp)]
theorem punctualModuleGlobalSectionsIso_inv_π
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    (M : SheafOfModules.{w} (punctualRingedSite X).structureSheaf)
    (U : (punctualRingedSite X).carrierᵒᵖ) :
    (punctualModuleGlobalSectionsIso X M).inv ≫
        limit.π (Hom.moduleGlobalSectionsDiagram (punctualRingedSite X) M) U =
      (Hom.moduleGlobalSectionsDiagram (punctualRingedSite X) M).map
        (punctualPointIsInitial.to U) := by
  exact limit.lift_π (coneOfDiagramInitial punctualPointIsInitial _) U

/-- The limit-projection comparison is natural in punctual module sheaves. -/
noncomputable def punctualModuleGlobalSectionsComparison
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}] :
    Hom.moduleGlobalSectionsFunctor.{w} (punctualRingedSite X) ≅
      punctualModuleEvaluation X ⋙
        (punctualGlobalSectionsModuleEquivalence X).inverse :=
  NatIso.ofComponents (punctualModuleGlobalSectionsIso X) (by
    intro M N f
    letI := Hom.moduleGlobalSectionsHasLimitsOfShape.{w} (punctualRingedSite X)
    exact limMap_π (Hom.moduleGlobalSectionsDiagramMap (punctualRingedSite X) f)
      (op punctualPoint))

/-- After the explicit ring equivalence, punctual global sections are simply
the evaluation functor into modules over `Γ(X, 𝒪_X)`. -/
noncomputable def punctualModuleGlobalSectionsEvaluationIso
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}] :
    Hom.moduleGlobalSectionsFunctor.{w} (punctualRingedSite X) ⋙
        (punctualGlobalSectionsModuleEquivalence X).functor ≅
      punctualModuleEvaluation X :=
  Functor.isoWhiskerRight (punctualModuleGlobalSectionsComparison X) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (punctualGlobalSectionsModuleEquivalence X).counitIso ≪≫
    Functor.rightUnitor _

/-- The unique functor from the site of `X` to the punctual site. -/
noncomputable def punctualBase (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}] :
    X.carrier ⥤ (punctualRingedSite X).carrier :=
  { obj := fun _ ↦
      punctualPoint
    map := fun _ ↦ 𝟙 _
    map_id := by intro; rfl
    map_comp := by intros; simp }

/-- A covering sieve on the point is maximal, and its inverse image is
maximal for every source topology. -/
theorem punctualBase_isCocontinuous
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}] :
    (punctualBase X).IsCocontinuous X.siteTopology
      (punctualRingedSite X).siteTopology where
  cover_lift {U} {S} hS := by
    have hS' : S = ⊤ := GrothendieckTopology.bot_covering.mp hS
    rw [hS', Sieve.functorPullback_top]
    exact X.siteTopology.top_mem U

/-- Type-valued pointwise right Kan extensions along the punctual base are
available from the ordinary limits in `Type`. -/
instance punctualBase_op_hasPointwiseRightKanExtension
    (X : RingedSite.{uX, vX, w}) [UnivLE.{uX, w}]
    (P : X.carrierᵒᵖ ⥤ Type w) :
    (punctualBase X).op.HasPointwiseRightKanExtension P := by
  intro Y
  change HasLimit (StructuredArrow.proj Y (punctualBase X).op ⋙ P)
  infer_instance

/-- The structure map of the punctual morphism is the limit cone of `𝒪_X`. -/
noncomputable def punctualStructureMap
    (X : RingedSite.{uX, vX, w})
    [UnivLE.{uX, w}] :
    (punctualBase X).op ⋙ (punctualRingedSite X).structureSheaf.obj ⟶ X.structureSheaf.obj :=
  by
    change Hom.globalSectionsRingPresheaf X ⟶ X.structureSheaf.obj
    exact Hom.globalSectionsRingHom X

/-- The canonical morphism of ringed topoi from `X` to its punctual model. -/
noncomputable def punctualToposHom
    (X : RingedSite.{uX, vX, w})
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [HasSheafify X.siteTopology (Type w)]
    [UnivLE.{uX, w}] :
    ToposHom X (punctualRingedSite X) := by
  letI := punctualBase_isCocontinuous X
  exact RingedSite.Cocontinuous.toRingedTopos
    (punctualBase X) (punctualStructureMap X)

variable {X : RingedSite.{uX, vX, w}}

/-- Ordinary direct image to the punctual model, expressed in modules over
the actual ring `Γ(X, 𝒪_X)`.  Scalar change remains the existing
`globalSectionsRestriction`, transported through the explicit punctual ring
equivalence. -/
noncomputable def punctualGlobalSectionsComparison
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [HasSheafify X.siteTopology (Type w)]
    [UnivLE.{uX, w}] :
    (punctualToposHom X).modulePushforward ⋙ punctualModuleEvaluation X ≅
      (Hom.moduleGlobalSectionsFunctor.{w} X ⋙
        (punctualToposHom X).globalSectionsRestriction) ⋙
        (punctualGlobalSectionsModuleEquivalence X).functor :=
  Functor.isoWhiskerLeft (punctualToposHom X).modulePushforward
      (punctualModuleGlobalSectionsEvaluationIso X).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (punctualToposHom X).moduleGlobalSectionsPushforwardIso _

/-- The forward comparison is a linear map over the actual global-sections ring. -/
noncomputable def punctualGlobalSectionsHom
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [HasSheafify X.siteTopology (Type w)]
    [UnivLE.{uX, w}]
    (M : SheafOfModules.{w} X.structureSheaf) :
    (punctualModuleEvaluation X).obj ((punctualToposHom X).modulePushforward.obj M) ⟶
      (punctualGlobalSectionsModuleEquivalence X).functor.obj
        ((punctualToposHom X).globalSectionsRestriction.obj
          (Hom.moduleGlobalSectionsObject.{w} X M)) :=
  (punctualModuleGlobalSectionsEvaluationIso X).inv.app
      ((punctualToposHom X).modulePushforward.obj M) ≫
    (punctualGlobalSectionsModuleEquivalence X).functor.map
      ((punctualToposHom X).moduleGlobalSectionsPushforwardHom M)

/-- The reverse module map supplied by the inverse section function. -/
noncomputable def punctualGlobalSectionsInv
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [HasSheafify X.siteTopology (Type w)]
    [UnivLE.{uX, w}]
    (M : SheafOfModules.{w} X.structureSheaf) :
    (punctualGlobalSectionsModuleEquivalence X).functor.obj
        ((punctualToposHom X).globalSectionsRestriction.obj
          (Hom.moduleGlobalSectionsObject.{w} X M)) ⟶
      (punctualModuleEvaluation X).obj ((punctualToposHom X).modulePushforward.obj M) :=
  (punctualGlobalSectionsModuleEquivalence X).functor.map
      ((punctualToposHom X).moduleGlobalSectionsPushforwardInv M) ≫
    (punctualModuleGlobalSectionsEvaluationIso X).hom.app
      ((punctualToposHom X).modulePushforward.obj M)

/-- The two explicit linear maps form the punctual global-sections comparison. -/
noncomputable def punctualGlobalSectionsIso
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [HasSheafify X.siteTopology (Type w)]
    [UnivLE.{uX, w}]
    (M : SheafOfModules.{w} X.structureSheaf) :
    (punctualModuleEvaluation X).obj ((punctualToposHom X).modulePushforward.obj M) ≅
      (punctualGlobalSectionsModuleEquivalence X).functor.obj
        ((punctualToposHom X).globalSectionsRestriction.obj
          (Hom.moduleGlobalSectionsObject.{w} X M)) :=
  ((punctualModuleGlobalSectionsEvaluationIso X).app
      ((punctualToposHom X).modulePushforward.obj M)).symm ≪≫
    (punctualGlobalSectionsModuleEquivalence X).functor.mapIso
      ((punctualToposHom X).moduleGlobalSectionsPushforwardIso.app M)

/-- The packaged comparison uses the specified forward linear map. -/
@[simp]
theorem punctualGlobalSectionsIso_hom
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [HasSheafify X.siteTopology (Type w)] [UnivLE.{uX, w}]
    (M : SheafOfModules.{w} X.structureSheaf) :
    (punctualGlobalSectionsIso M).hom = punctualGlobalSectionsHom M := rfl

/-- The packaged comparison uses the specified reverse linear map. -/
@[simp]
theorem punctualGlobalSectionsIso_inv
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [HasSheafify X.siteTopology (Type w)] [UnivLE.{uX, w}]
    (M : SheafOfModules.{w} X.structureSheaf) :
    (punctualGlobalSectionsIso M).inv = punctualGlobalSectionsInv M := rfl

/-- The functor-level comparison has the specified forward components. -/
@[simp]
theorem punctualGlobalSectionsComparison_hom_app
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [HasSheafify X.siteTopology (Type w)] [UnivLE.{uX, w}]
    (M : SheafOfModules.{w} X.structureSheaf) :
    (punctualGlobalSectionsComparison (X := X)).hom.app M =
      punctualGlobalSectionsHom M := by
  simp [punctualGlobalSectionsComparison, punctualGlobalSectionsHom]
  exact congrArg
    (fun g ↦ (punctualModuleGlobalSectionsEvaluationIso X).inv.app
      ((punctualToposHom X).modulePushforward.obj M) ≫ g)
    (Category.id_comp ((punctualGlobalSectionsModuleEquivalence X).functor.map
      ((punctualToposHom X).moduleGlobalSectionsPushforwardHom M)))

/-- The functor-level comparison has the specified reverse components. -/
@[simp]
theorem punctualGlobalSectionsComparison_inv_app
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [HasSheafify X.siteTopology (Type w)] [UnivLE.{uX, w}]
    (M : SheafOfModules.{w} X.structureSheaf) :
    (punctualGlobalSectionsComparison (X := X)).inv.app M =
      punctualGlobalSectionsInv M := by
  simp [punctualGlobalSectionsComparison, punctualGlobalSectionsInv]
  exact congrArg
    (fun g ↦ (punctualGlobalSectionsModuleEquivalence X).functor.map
      ((punctualToposHom X).moduleGlobalSectionsPushforwardInv M) ≫ g)
    (Category.id_comp ((punctualModuleGlobalSectionsEvaluationIso X).hom.app
      ((punctualToposHom X).modulePushforward.obj M)))

end RingedSite.ToposHom
