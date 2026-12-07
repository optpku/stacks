module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.CategoryTheory.Sites.Topos.TwoMorphism
public import ReasLib.CategoryTheory.Sites.Topos.EqualizerFunctor
public import ReasLib.CategoryTheory.Sites.Simplicial.Augmentation
public import ReasLib.CategoryTheory.Sites.Simplicial.SheafComparison
public import ReasLib.CategoryTheory.Sites.Simplicial.Stage

/-!
# Augmentation morphisms of topoi, covariant case

An exact-site augmentation `u0` of a morphism diagram induces stage morphisms of
topoi `a_n` and a total morphism `a : Sh(C_total) ⟶ Sh(D)` whose inverse image is
the sheaf system of the functors `a_n⁻¹` and whose direct image is the equalizer of
the two coface maps `a_{0,*} F_0 ⇉ a_{1,*} F_1`.
-/

-- Public constructions use private component maps without adding public implementation API.
set_option backward.privateInPublic true

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MorphismOfTopoiIn Simplicial

noncomputable section

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable {D : Type u} [Category.{v} D] (K : Precoverage D)
variable (u0 : D ⥤ C.obj ⦋0⦌)
variable [HasWeakSheafify K.toGrothendieck (Type w)]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology C J) (Type w)]
variable [∀ P : Dᵒᵖ ⥤ Type w, u0.op.HasLeftKanExtension P]
variable [∀ (n : SimplexCategory) (P : Dᵒᵖ ⥤ Type w),
    (IsAugmentation.stageFunctor C u0 n).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [HasEqualizers (Sheaf K.toGrothendieck (Type w))]
variable [h_morphism : IsMorphismDiagram C J]
variable [h_aug : IsAugmentation C J K u0]
include h_morphism
include h_aug



namespace IsAugmentation

/-- The common composite `u_n = u_φ ∘ u0` is an exact morphism of sites
`(D, K) ⟶ (C.obj n, J n)`. -/
instance stageFunctor_isExactMorphism (n : SimplexCategory) :
    IsExactMorphismOfSites K.toGrothendieck (J n).toGrothendieck
      (stageFunctor C u0 n) := by
  letI : ∀ P : Dᵒᵖ ⥤ Type w,
      (u0 ⋙ (C.map (SimplexCategory.const ⦋0⦌ n 0)).toFunctor).op.HasLeftKanExtension P :=
    fun P ↦ inferInstanceAs ((stageFunctor C u0 n).op.HasLeftKanExtension P)
  exact IsExactMorphismOfSites.comp (J ⦋0⦌).toGrothendieck u0
    (C.map (SimplexCategory.const ⦋0⦌ n 0)).toFunctor

/-- Sheaf pullback along the stage functor `u_n` preserves finite limits. -/
instance stageFunctor_preservesFiniteLimits_sheafPullback
    (n : SimplexCategory) :
    PreservesFiniteLimits
      ((stageFunctor C u0 n).sheafPullback (Type w)
        K.toGrothendieck (J n).toGrothendieck) :=
  (stageFunctor_isExactMorphism C J K u0 n).preservesFiniteLimits_sheafPullback

/-- Identification `u_m ⋙ u_φ ≅ u_n` of presenting functors along a simplex operator. -/
def stageFunctor_compIso {m n : SimplexCategory} (φ : m ⟶ n) :
    stageFunctor C u0 m ⋙ (C.map φ).toFunctor ≅
      stageFunctor C u0 n :=
  Functor.associator u0 ((C.map (SimplexCategory.const ⦋0⦌ m 0)).toFunctor)
      (C.map φ).toFunctor ≪≫
    NatIso.hcomp (Iso.refl u0)
      (map_comp_toFunctor C (SimplexCategory.const ⦋0⦌ m 0) φ) ≪≫
    eqToIso (h_aug.map_eq (SimplexCategory.const ⦋0⦌ m 0 ≫ φ)
      (SimplexCategory.const ⦋0⦌ n 0))

/-- The morphism of topoi `a_n : Sh(C.obj n) ⟶ Sh(D)` presented by the common
composite `u_n`. -/
def stageTopos (n : SimplexCategory) :
    MorphismOfTopoiIn K.toGrothendieck (J n).toGrothendieck :=
  (stageFunctor C u0 n).morphismOfTopoiInOfContinuous
    K.toGrothendieck (J n).toGrothendieck

/-- Inverse image of `a_n` is sheaf pullback along `u_n`. -/
theorem stageTopos_inverseImage (n : SimplexCategory) :
    (stageTopos C J K u0 n)⁻¹ =
      (stageFunctor C u0 n).sheafPullback (Type w)
        K.toGrothendieck (J n).toGrothendieck :=
  rfl

/-- Direct image of `a_n` is continuous sheaf pushforward along `u_n`. -/
theorem stageTopos_pushforward (n : SimplexCategory) :
    (stageTopos C J K u0 n).pushforward =
      (stageFunctor C u0 n).sheafPushforwardContinuous (Type w)
        K.toGrothendieck (J n).toGrothendieck :=
  rfl

/-- Inverse-image form of `a_m ∘ f_φ = a_n`. -/
def stageTopos_comp {m n : SimplexCategory} (φ : m ⟶ n) :
    (stageTopos C J K u0 m)⁻¹ ⋙ (SimplicialSites.toposMap C J φ)⁻¹ ≅
      (stageTopos C J K u0 n)⁻¹ :=
  Adjunction.leftAdjointUniq
    ((Adjunction.comp
        ((stageFunctor C u0 m).sheafAdjunctionContinuous (Type w)
          K.toGrothendieck (J m).toGrothendieck)
        ((C.map φ).toFunctor.sheafAdjunctionContinuous (Type w)
          (J m).toGrothendieck (J n).toGrothendieck)).ofNatIsoRight
      (Functor.sheafPushforwardContinuousComp'
        (stageFunctor_compIso C J K u0 φ) (Type w)
        K.toGrothendieck (J m).toGrothendieck (J n).toGrothendieck))
    ((stageFunctor C u0 n).sheafAdjunctionContinuous (Type w)
      K.toGrothendieck (J n).toGrothendieck)

/-- Direct-image mate of `a_m ∘ f_φ = a_n`. -/
def stageTopos_pushforward_comp {m n : SimplexCategory} (φ : m ⟶ n) :
    (SimplicialSites.toposMap C J φ).pushforward ⋙ (stageTopos C J K u0 m).pushforward ≅
      (stageTopos C J K u0 n).pushforward :=
  MorphismOfTopoiIn.pushforwardIsoOfInverseImageIso
    (MorphismOfTopoiIn.comp (stageTopos C J K u0 m) (SimplicialSites.toposMap C J φ))
    (stageTopos C J K u0 n)
    (stageTopos_comp C J K u0 φ)

/-- Pushforward-form transition of the inverse-image sheaf system at a simplex operator. -/
private def inverseImageSystemMap (G : Sheaf K.toGrothendieck (Type w))
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (stageTopos C J K u0 m)⁻¹.obj G ⟶
      (SimplicialSites.toposMap C J φ).pushforward.obj
        ((stageTopos C J K u0 n)⁻¹.obj G) :=
  ((SimplicialSites.toposMap C J φ).adjunction.homEquiv
      ((stageTopos C J K u0 m)⁻¹.obj G)
      ((stageTopos C J K u0 n)⁻¹.obj G))
    ((stageTopos_comp C J K u0 φ).hom.app G)

/-- The stagewise inverse-image transitions respect identities and composition. -/
private theorem inverseImageSystem_obj_laws
    (G : Sheaf K.toGrothendieck (Type w)) :
    (∀ n : SimplexCategory,
      inverseImageSystemMap C J K u0 G (𝟙 n) =
        (HasPushforwardFunctoriality.pushforwardIdIso
          (J := fun n ↦ (J n).toGrothendieck) (fHom := fun φ ↦ SimplicialSites.toposMap C J φ) n).inv.app
            ((stageTopos C J K u0 n)⁻¹.obj G)) ∧
    (∀ {l m n : SimplexCategory} (ψ : l ⟶ m) (φ : m ⟶ n),
      inverseImageSystemMap C J K u0 G (ψ ≫ φ) =
        inverseImageSystemMap C J K u0 G ψ ≫ (SimplicialSites.toposMap C J ψ).pushforward.map
          (inverseImageSystemMap C J K u0 G φ) ≫
          (HasPushforwardFunctoriality.pushforwardCompIso
            (J := fun n ↦ (J n).toGrothendieck) (fHom := fun φ ↦ SimplicialSites.toposMap C J φ)
            ψ φ).hom.app ((stageTopos C J K u0 n)⁻¹.obj G)) := by
  sorry

/-- Stage inverse images of a sheaf morphism commute with the system transitions. -/
private theorem inverseImageSystem_map_naturality
    {G H : Sheaf K.toGrothendieck (Type w)} (α : G ⟶ H)
    {m n : SimplexCategory} (φ : m ⟶ n) :
    inverseImageSystemMap C J K u0 G φ ≫ (SimplicialSites.toposMap C J φ).pushforward.map
        ((stageTopos C J K u0 n)⁻¹.map α) =
      (stageTopos C J K u0 m)⁻¹.map α ≫
        inverseImageSystemMap C J K u0 H φ := by
  unfold inverseImageSystemMap
  rw [← Adjunction.homEquiv_naturality_right,
    ← Adjunction.homEquiv_naturality_left]
  exact congrArg ((SimplicialSites.toposMap C J φ).adjunction.homEquiv _ _)
    ((stageTopos_comp C J K u0 φ).hom.naturality α).symm

/-- The sheaf system whose stage sheaves are `a_n⁻¹ G` and whose transitions are the
identifications `f_φ⁻¹ a_m⁻¹ G ≅ a_n⁻¹ G`. -/
def inverseImageSystem :
    Sheaf K.toGrothendieck (Type w) ⥤
      SheafSystem (fun n ↦ (J n).toGrothendieck) (fun φ ↦ SimplicialSites.toposMap C J φ) where
  obj G :=
    SheafSystem.of (fun n ↦ (stageTopos C J K u0 n)⁻¹.obj G)
      (fun {m n} φ ↦ inverseImageSystemMap C J K u0 G φ) ((inverseImageSystem_obj_laws C J K u0 G).1)
      ((inverseImageSystem_obj_laws C J K u0 G).2)
  map {G H} α :=
    SheafSystem.homMk (fun n ↦ (stageTopos C J K u0 n)⁻¹.map α) (inverseImageSystem_map_naturality C J K u0 α)
  map_id := by
    intro G
    apply SheafSystem.Hom.ext
    intro n
    exact (stageTopos C J K u0 n)⁻¹.map_id G
  map_comp := by
    intro G H L α β
    apply SheafSystem.Hom.ext
    intro n
    exact (stageTopos C J K u0 n)⁻¹.map_comp α β

/-- The stage sheaf of `inverseImageSystem.obj G` at `n` is `a_n⁻¹ G`. -/
theorem inverseImageSystem_obj (G : Sheaf K.toGrothendieck (Type w))
    (n : SimplexCategory) :
    ((inverseImageSystem C J K u0).obj G).obj n =
      (stageTopos C J K u0 n)⁻¹.obj G :=
  rfl

/-- Inverse image `a⁻¹` of the total augmentation morphism, sending `G` to the sheaf
on `C_total` assembled from the system of the sheaves `a_n⁻¹ G`. -/
def inverseImage :
    Sheaf K.toGrothendieck (Type w) ⥤ Sheaf (topology C J) (Type w) :=
  inverseImageSystem C J K u0 ⋙ ofSheafSystem C J

/-- Inverse image of a sheaf `G` is `ofSheafSystem` of the system of the sheaves `a_n⁻¹ G`. -/
theorem inverseImage_obj (G : Sheaf K.toGrothendieck (Type w)) :
    (inverseImage C J K u0).obj G =
      (ofSheafSystem C J).obj ((inverseImageSystem C J K u0).obj G) :=
  rfl

/-- Inverse image `a⁻¹` preserves finite limits. -/
instance inverseImage_preservesFiniteLimits :
    PreservesFiniteLimits (inverseImage C J K u0) := by
  constructor
  intro I _ _
  haveI : PreservesLimitsOfShape I
      (inverseImage C J K u0 ⋙ sheafToPresheaf (topology C J) (Type w)) := by
    apply preservesLimitsOfShape_of_evaluation
    intro W
    change PreservesLimitsOfShape I
      ((stageTopos C J K u0 (degree W.unop))⁻¹ ⋙
        sheafToPresheaf (J (degree W.unop)).toGrothendieck (Type w) ⋙
        (evaluation (C.obj (degree W.unop))ᵒᵖ (Type w)).obj
          (op W.unop.unop.fiber.unop))
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves
    (inverseImage C J K u0) (sheafToPresheaf (topology C J) (Type w))

/-- The two maps `a_{0,*} F_0 ⇉ a_{1,*} F_1` induced by the coface operators `δ i`. -/
def pushforwardParallel (F : Sheaf (topology C J) (Type w)) (i : Fin 2) :
    (stageTopos C J K u0 ⦋0⦌).pushforward.obj
      (((toSheafSystem C J).obj F).obj ⦋0⦌) ⟶
      (stageTopos C J K u0 ⦋1⦌).pushforward.obj
        (((toSheafSystem C J).obj F).obj ⦋1⦌) :=
  (stageTopos C J K u0 ⦋0⦌).pushforward.map
      ((SimplicialSites.toposMap C J (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).adjunction.unit.app
        (((toSheafSystem C J).obj F).obj ⦋0⦌)) ≫
    (stageTopos C J K u0 ⦋0⦌).pushforward.map
      ((SimplicialSites.toposMap C J (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).pushforward.map
        (SheafSystem.mapInverseImage ((toSheafSystem C J).obj F)
          (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌))) ≫
    (stageTopos_pushforward_comp C J K u0
        (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).hom.app
      (((toSheafSystem C J).obj F).obj ⦋1⦌)

/-- The stage direct image of the restriction to a fixed degree. -/
private def pushforwardStage (n : SimplexCategory) :
    Sheaf (topology C J) (Type w) ⥤ Sheaf K.toGrothendieck (Type w) :=
  restrictToDegree C J n ⋙ (stageTopos C J K u0 n).pushforward

set_option backward.isDefEq.respectTransparency false in
/-- The adjunction unit followed by the mate recovers the system transition. -/
private theorem pushforwardParallel_eq (F : Sheaf (topology C J) (Type w)) (i : Fin 2) :
    pushforwardParallel C J K u0 F i =
      (stageTopos C J K u0 ⦋0⦌).pushforward.map
        (((toSheafSystem C J).obj F).map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)) ≫
      (stageTopos_pushforward_comp C J K u0
        (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).hom.app
          (((toSheafSystem C J).obj F).obj ⦋1⦌) := by
  unfold pushforwardParallel
  rw [← Category.assoc, ← Functor.map_comp, ← Adjunction.homEquiv_unit,
    SheafSystem.mapInverseImage_homEquiv]

/-- The coface maps form natural transformations between the stage direct images. -/
private def pushforwardCoface (i : Fin 2) :
    pushforwardStage C J K u0 ⦋0⦌ ⟶ pushforwardStage C J K u0 ⦋1⦌ where
  app F := pushforwardParallel C J K u0 F i
  naturality := by
    intro F G α
    change (stageTopos C J K u0 ⦋0⦌).pushforward.map
        (((toSheafSystem C J).map α).app ⦋0⦌) ≫ _ =
      _ ≫ (stageTopos C J K u0 ⦋1⦌).pushforward.map
        (((toSheafSystem C J).map α).app ⦋1⦌)
    rw [pushforwardParallel_eq, pushforwardParallel_eq, ← Category.assoc,
      ← Functor.map_comp, ← ((toSheafSystem C J).map α).naturality,
      Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg ((stageTopos C J K u0 ⦋0⦌).pushforward.map
        (((toSheafSystem C J).obj F).map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)) ≫ ·)
      ((stageTopos_pushforward_comp C J K u0
        (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).hom.naturality
          (((toSheafSystem C J).map α).app ⦋1⦌))

/-- Direct image `a_*`, sending a sheaf on `C_total` to the equalizer of
`a_{0,*} F_0 ⇉ a_{1,*} F_1`. -/
def pushforward :
    Sheaf (topology C J) (Type w) ⥤ Sheaf K.toGrothendieck (Type w) :=
  pointwiseEqualizer (pushforwardCoface C J K u0 0) (pushforwardCoface C J K u0 1)

/-- The object `a_* F` is the equalizer of the two coface maps. -/
theorem pushforward_obj (F : Sheaf (topology C J) (Type w)) :
    (pushforward C J K u0).obj F =
      equalizer (pushforwardParallel C J K u0 F 0)
        (pushforwardParallel C J K u0 F 1) :=
  rfl

/-- The comparison `a_* F ⟶ a_{0,*} F_0`. -/
def pushforwardι (F : Sheaf (topology C J) (Type w)) :
    (pushforward C J K u0).obj F ⟶
      (stageTopos C J K u0 ⦋0⦌).pushforward.obj
        (((toSheafSystem C J).obj F).obj ⦋0⦌) :=
  equalizer.ι (pushforwardParallel C J K u0 F 0)
    (pushforwardParallel C J K u0 F 1)

/-- The equalizer inclusion is natural in the total sheaf. -/
@[reassoc (attr := simp)]
theorem pushforward_map_ι {F G : Sheaf (topology C J) (Type w)} (α : F ⟶ G) :
    (pushforward C J K u0).map α ≫ pushforwardι C J K u0 G =
      pushforwardι C J K u0 F ≫ (stageTopos C J K u0 ⦋0⦌).pushforward.map
        (((toSheafSystem C J).map α).app ⦋0⦌) :=
  pointwiseEqualizer_map_ι (pushforwardCoface C J K u0 0)
    (pushforwardCoface C J K u0 1) α

/-- The fork presenting `a_* F` as equalizer of `a_{0,*} F_0 ⇉ a_{1,*} F_1`. -/
def pushforwardFork (F : Sheaf (topology C J) (Type w)) :
    Fork (pushforwardParallel C J K u0 F 0)
      (pushforwardParallel C J K u0 F 1) :=
  equalizer.fork (pushforwardParallel C J K u0 F 0)
    (pushforwardParallel C J K u0 F 1)

/-- The two coface maps coequalize `pushforwardι`. -/
theorem pushforwardFork_condition (F : Sheaf (topology C J) (Type w)) :
    pushforwardι C J K u0 F ≫
        pushforwardParallel C J K u0 F 0 =
      pushforwardι C J K u0 F ≫
        pushforwardParallel C J K u0 F 1 :=
  equalizer.condition _ _

/-- `a_* F` is the equalizer of the two maps `a_{0,*} F_0 ⇉ a_{1,*} F_1`. -/
def pushforwardFork_isLimit (F : Sheaf (topology C J) (Type w)) :
    IsLimit (pushforwardFork C J K u0 F) :=
  limit.isLimit
    (parallelPair (pushforwardParallel C J K u0 F 0)
      (pushforwardParallel C J K u0 F 1))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A system map from the stage inverse images has compatible stagewise adjoints. -/
private theorem stageHomEquiv_transition
    (G : Sheaf K.toGrothendieck (Type w))
    (S : SheafSystem (fun n ↦ (J n).toGrothendieck) (fun φ ↦ toposMap C J φ))
    (α : (inverseImageSystem C J K u0).obj G ⟶ S)
    {m n : SimplexCategory} (φ : m ⟶ n) :
    ((stageTopos C J K u0 m).adjunction.homEquiv G (S.obj m) (α.app m)) ≫
        (stageTopos C J K u0 m).pushforward.map (S.map φ) ≫
        (stageTopos_pushforward_comp C J K u0 φ).hom.app (S.obj n) =
      (stageTopos C J K u0 n).adjunction.homEquiv G (S.obj n) (α.app n) := by
  rw [← Category.assoc, ← Adjunction.homEquiv_naturality_right, ← α.naturality]
  change ((stageTopos C J K u0 m).adjunction.homEquiv _ _
    (inverseImageSystemMap C J K u0 G φ ≫
      (toposMap C J φ).pushforward.map (α.app n))) ≫ _ = _
  unfold inverseImageSystemMap
  rw [← Adjunction.homEquiv_naturality_right]
  have h := Adjunction.homEquiv_rightAdjointUniq
    (((stageTopos C J K u0 m).adjunction.comp (toposMap C J φ).adjunction).ofNatIsoLeft
      (stageTopos_comp C J K u0 φ))
    (stageTopos C J K u0 n).adjunction (α.app n)
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv] at h
  exact h

/-- The degree-zero adjoint of a total sheaf map satisfies the coface equality. -/
private theorem homEquivToFun_condition (G : Sheaf K.toGrothendieck (Type w))
    (F : Sheaf (topology C J) (Type w))
    (α : (inverseImage C J K u0).obj G ⟶ F) :
    (((stageTopos C J K u0 ⦋0⦌).adjunction.homEquiv G
        (((toSheafSystem C J).obj F).obj ⦋0⦌))
      (((counitIso C J).inv.app ((inverseImageSystem C J K u0).obj G) ≫
          (toSheafSystem C J).map α).app ⦋0⦌)) ≫ pushforwardParallel C J K u0 F 0 =
      (((stageTopos C J K u0 ⦋0⦌).adjunction.homEquiv G
        (((toSheafSystem C J).obj F).obj ⦋0⦌))
      (((counitIso C J).inv.app ((inverseImageSystem C J K u0).obj G) ≫
          (toSheafSystem C J).map α).app ⦋0⦌)) ≫ pushforwardParallel C J K u0 F 1 := by
  let α' := (counitIso C J).inv.app ((inverseImageSystem C J K u0).obj G) ≫
    (toSheafSystem C J).map α
  rw [pushforwardParallel_eq, pushforwardParallel_eq, ← Category.assoc, ← Category.assoc]
  exact (stageHomEquiv_transition C J K u0 G ((toSheafSystem C J).obj F) α'
    (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌)).trans
      (stageHomEquiv_transition C J K u0 G ((toSheafSystem C J).obj F) α'
        (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌)).symm

/-- Degree-zero adjoint of a map `a⁻¹ G ⟶ F`, as a map `G ⟶ a_{0,*} F_0`. -/
private def homEquivToFun (G : Sheaf K.toGrothendieck (Type w))
    (F : Sheaf (topology C J) (Type w))
    (α : (inverseImage C J K u0).obj G ⟶ F) :
    G ⟶ (pushforward C J K u0).obj F :=
  equalizer.lift
    (((stageTopos C J K u0 ⦋0⦌).adjunction.homEquiv G
        (((toSheafSystem C J).obj F).obj ⦋0⦌))
      (((counitIso C J).inv.app ((inverseImageSystem C J K u0).obj G) ≫
          (toSheafSystem C J).map α).app ⦋0⦌))
    (homEquivToFun_condition C J K u0 G F α)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Taking the degree-zero adjoint is natural in the source sheaf. -/
private theorem homEquivToFun_naturality_left
    {G H : Sheaf K.toGrothendieck (Type w)}
    (F : Sheaf (topology C J) (Type w)) (f : G ⟶ H)
    (α : (inverseImage C J K u0).obj H ⟶ F) :
    homEquivToFun C J K u0 G F ((inverseImage C J K u0).map f ≫ α) =
      f ≫ homEquivToFun C J K u0 H F α := by
  apply equalizer.hom_ext
  rw [Category.assoc]
  simp only [homEquivToFun, equalizer.lift_ι]
  change ((stageTopos C J K u0 ⦋0⦌).adjunction.homEquiv _ _) _ =
    f ≫ ((stageTopos C J K u0 ⦋0⦌).adjunction.homEquiv _ _) _
  rw [← Adjunction.homEquiv_naturality_left]
  congr 1

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Taking the degree-zero adjoint is natural in the target sheaf. -/
private theorem homEquivToFun_naturality_right
    (G : Sheaf K.toGrothendieck (Type w))
    {F H : Sheaf (topology C J) (Type w)}
    (α : (inverseImage C J K u0).obj G ⟶ F) (f : F ⟶ H) :
    homEquivToFun C J K u0 G H (α ≫ f) =
      homEquivToFun C J K u0 G F α ≫ (pushforward C J K u0).map f := by
  apply equalizer.hom_ext
  change homEquivToFun C J K u0 G H (α ≫ f) ≫ pushforwardι C J K u0 H =
    (homEquivToFun C J K u0 G F α ≫ (pushforward C J K u0).map f) ≫
      pushforwardι C J K u0 H
  rw [Category.assoc, pushforward_map_ι, ← Category.assoc]
  dsimp only [homEquivToFun, pushforwardι]
  erw [equalizer.lift_ι, equalizer.lift_ι]
  change ((stageTopos C J K u0 ⦋0⦌).adjunction.homEquiv _ _) _ =
    ((stageTopos C J K u0 ⦋0⦌).adjunction.homEquiv _ _) _ ≫
      (stageTopos C J K u0 ⦋0⦌).pushforward.map (((toSheafSystem C J).map f).app ⦋0⦌)
  rw [← Adjunction.homEquiv_naturality_right]
  congr 1

/-- Stage-`n` component of the system map associated to a map `G ⟶ a_* F`. -/
private def homEquivInvFunApp (G : Sheaf K.toGrothendieck (Type w))
    (F : Sheaf (topology C J) (Type w))
    (β : G ⟶ (pushforward C J K u0).obj F) (n : SimplexCategory) :
    (stageTopos C J K u0 n)⁻¹.obj G ⟶
      ((toSheafSystem C J).obj F).obj n :=
  (stageTopos_comp C J K u0 (SimplexCategory.const ⦋0⦌ n 0)).inv.app G ≫
    (SimplicialSites.toposMap C J (SimplexCategory.const ⦋0⦌ n 0)).inverseImage.map
      (((stageTopos C J K u0 ⦋0⦌).adjunction.homEquiv G
          (((toSheafSystem C J).obj F).obj ⦋0⦌)).symm
        (β ≫ pushforwardι C J K u0 F)) ≫
    SheafSystem.mapInverseImage ((toSheafSystem C J).obj F)
      (SimplexCategory.const ⦋0⦌ n 0)

/-- The components reconstructed from an equalizer map commute with simplex transitions. -/
private theorem homEquivInvFun_naturality (G : Sheaf K.toGrothendieck (Type w))
    (F : Sheaf (topology C J) (Type w))
    (β : G ⟶ (pushforward C J K u0).obj F)
    {m n : SimplexCategory} (φ : m ⟶ n) :
    ((inverseImageSystem C J K u0).obj G).map φ ≫
        (SimplicialSites.toposMap C J φ).pushforward.map
          (homEquivInvFunApp C J K u0 G F β n) =
      homEquivInvFunApp C J K u0 G F β m ≫
        ((toSheafSystem C J).obj F).map φ := by
  sorry

/-- The inverse adjunction map, assembling a morphism `a⁻¹ G ⟶ F` from `G ⟶ a_* F`. -/
private def homEquivInvFun (G : Sheaf K.toGrothendieck (Type w))
    (F : Sheaf (topology C J) (Type w))
    (β : G ⟶ (pushforward C J K u0).obj F) :
    (inverseImage C J K u0).obj G ⟶ F :=
  (ofSheafSystem C J).map
      (SheafSystem.homMk (homEquivInvFunApp C J K u0 G F β) (homEquivInvFun_naturality C J K u0 G F β)) ≫
    (unitIso C J).inv.app F

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Reconstructing the stage adjoints of a total map recovers every component. -/
private theorem homEquivInvFunApp_toFun
    (G : Sheaf K.toGrothendieck (Type w))
    (F : Sheaf (topology C J) (Type w))
    (α : (inverseImage C J K u0).obj G ⟶ F) (n : SimplexCategory) :
    homEquivInvFunApp C J K u0 G F (homEquivToFun C J K u0 G F α) n =
      ((counitIso C J).inv.app ((inverseImageSystem C J K u0).obj G) ≫
        (toSheafSystem C J).map α).app n := by
  let α' := (counitIso C J).inv.app ((inverseImageSystem C J K u0).obj G) ≫
    (toSheafSystem C J).map α
  have hzero : ((stageTopos C J K u0 ⦋0⦌).adjunction.homEquiv _ _).symm
      (homEquivToFun C J K u0 G F α ≫ pushforwardι C J K u0 F) = α'.app ⦋0⦌ := by
    unfold homEquivToFun pushforwardι
    erw [equalizer.lift_ι]
    exact ((stageTopos C J K u0 ⦋0⦌).adjunction.homEquiv _ _).symm_apply_apply (α'.app ⦋0⦌)
  unfold homEquivInvFunApp
  rw [hzero]
  apply (cancel_epi ((stageTopos_comp C J K u0
    (SimplexCategory.const ⦋0⦌ n 0)).hom.app G)).mp
  simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  apply ((toposMap C J (SimplexCategory.const ⦋0⦌ n 0)).adjunction.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, SheafSystem.mapInverseImage_homEquiv,
    Adjunction.homEquiv_naturality_right]
  exact (α'.naturality (SimplexCategory.const ⦋0⦌ n 0)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Reconstruction at degree zero is the original degree-zero adjoint. -/
private theorem homEquivInvFunApp_zero
    (G : Sheaf K.toGrothendieck (Type w))
    (F : Sheaf (topology C J) (Type w))
    (β : G ⟶ (pushforward C J K u0).obj F) :
    homEquivInvFunApp C J K u0 G F β ⦋0⦌ =
      ((stageTopos C J K u0 ⦋0⦌).adjunction.homEquiv _ _).symm
        (β ≫ pushforwardι C J K u0 F) := by
  let h := ((stageTopos C J K u0 ⦋0⦌).adjunction.homEquiv _ _).symm
    (β ≫ pushforwardι C J K u0 F)
  have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  unfold homEquivInvFunApp
  rw [hc]
  apply (cancel_epi ((stageTopos_comp C J K u0 (𝟙 ⦋0⦌)).hom.app G)).mp
  simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  apply ((toposMap C J (𝟙 ⦋0⦌)).adjunction.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, SheafSystem.mapInverseImage_homEquiv,
    Adjunction.homEquiv_naturality_right]
  change h ≫ ((toSheafSystem C J).obj F).map (𝟙 ⦋0⦌) =
    ((inverseImageSystem C J K u0).obj G).map (𝟙 ⦋0⦌) ≫
      (toposMap C J (𝟙 ⦋0⦌)).pushforward.map h
  rw [SheafSystem.Obj.map_id, SheafSystem.Obj.map_id]
  exact (toposMap_pushforward_id C J ⦋0⦌).inv.naturality h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit total adjunction maps are inverse to each other. -/
private theorem totalToposHomEquiv_laws (G : Sheaf K.toGrothendieck (Type w))
    (F : Sheaf (topology C J) (Type w)) :
    Function.LeftInverse (homEquivInvFun C J K u0 G F) (homEquivToFun C J K u0 G F) ∧
      Function.RightInverse (homEquivInvFun C J K u0 G F) (homEquivToFun C J K u0 G F) := by
  constructor
  · intro α
    unfold homEquivInvFun
    have h : SheafSystem.homMk
        (homEquivInvFunApp C J K u0 G F (homEquivToFun C J K u0 G F α))
        (homEquivInvFun_naturality C J K u0 G F (homEquivToFun C J K u0 G F α)) =
        (counitIso C J).inv.app ((inverseImageSystem C J K u0).obj G) ≫
          (toSheafSystem C J).map α := by
      apply SheafSystem.Hom.ext
      exact homEquivInvFunApp_toFun C J K u0 G F α
    rw [h]
    ext W x
    rfl
  · intro β
    apply equalizer.hom_ext
    simp only [homEquivToFun, equalizer.lift_ι]
    change ((stageTopos C J K u0 ⦋0⦌).adjunction.homEquiv _ _)
      (((counitIso C J).inv.app ((inverseImageSystem C J K u0).obj G) ≫
        (toSheafSystem C J).map (homEquivInvFun C J K u0 G F β)).app ⦋0⦌) =
      β ≫ pushforwardι C J K u0 F
    have h : ((counitIso C J).inv.app ((inverseImageSystem C J K u0).obj G) ≫
        (toSheafSystem C J).map (homEquivInvFun C J K u0 G F β)).app ⦋0⦌ =
        homEquivInvFunApp C J K u0 G F β ⦋0⦌ := by
      ext U x
      rfl
    rw [h, homEquivInvFunApp_zero, Equiv.apply_symm_apply]

/-- Hom-set equivalence `Hom(a⁻¹ G, F) ≃ Hom(G, a_* F)` of the total adjunction. -/
private def totalToposHomEquiv (G : Sheaf K.toGrothendieck (Type w))
    (F : Sheaf (topology C J) (Type w)) :
    ((inverseImage C J K u0).obj G ⟶ F) ≃
      (G ⟶ (pushforward C J K u0).obj F) where
  toFun := homEquivToFun C J K u0 G F
  invFun := homEquivInvFun C J K u0 G F
  left_inv := (totalToposHomEquiv_laws C J K u0 G F).1
  right_inv := (totalToposHomEquiv_laws C J K u0 G F).2

/-- The total Hom equivalence is natural in both sheaf arguments. -/
private theorem totalToposAdjunction_laws :
    (∀ {X' X : Sheaf K.toGrothendieck (Type w)}
      {Y : Sheaf (topology C J) (Type w)}
      (f : X' ⟶ X) (g : X ⟶ (pushforward C J K u0).obj Y),
      (totalToposHomEquiv C J K u0 X' Y).symm (f ≫ g) =
        (inverseImage C J K u0).map f ≫ (totalToposHomEquiv C J K u0 X Y).symm g) ∧
    (∀ {X : Sheaf K.toGrothendieck (Type w)}
      {Y Y' : Sheaf (topology C J) (Type w)}
      (f : (inverseImage C J K u0).obj X ⟶ Y) (g : Y ⟶ Y'),
      (totalToposHomEquiv C J K u0 X Y') (f ≫ g) =
        (totalToposHomEquiv C J K u0 X Y) f ≫ (pushforward C J K u0).map g) := by
  constructor
  · intro X' X Y f g
    apply (totalToposHomEquiv C J K u0 X' Y).injective
    rw [Equiv.apply_symm_apply]
    change f ≫ g = homEquivToFun C J K u0 X' Y
      ((inverseImage C J K u0).map f ≫ (totalToposHomEquiv C J K u0 X Y).symm g)
    rw [homEquivToFun_naturality_left]
    exact congrArg (f ≫ ·) ((totalToposHomEquiv C J K u0 X Y).apply_symm_apply g).symm
  · intro X Y Y' f g
    exact homEquivToFun_naturality_right C J K u0 X f g

/-- The morphism of topoi `a : Sh(C_total) ⟶ Sh(D)` induced by the augmentation. -/
def totalTopos :
    MorphismOfTopoiIn K.toGrothendieck (topology C J) where
  inverseImageFunctor := LeftExactFunctor.of (inverseImage C J K u0)
  pushforward := pushforward C J K u0
  adjunction :=
    Adjunction.mkOfHomEquiv
      { homEquiv := totalToposHomEquiv C J K u0
        homEquiv_naturality_left_symm := (totalToposAdjunction_laws C J K u0).1
        homEquiv_naturality_right := (totalToposAdjunction_laws C J K u0).2 }

/-- Inverse image of the total morphism is the assembled sheaf-system inverse image. -/
theorem totalTopos_inverseImage :
    (totalTopos C J K u0)⁻¹ = inverseImage C J K u0 :=
  rfl

/-- Direct image of the total morphism is the equalizer functor `a_*`. -/
theorem totalTopos_pushforward :
    (totalTopos C J K u0).pushforward =
      pushforward C J K u0 :=
  rfl

variable [∀ n, (ofStage C n).IsCocontinuous (J n).toGrothendieck (topology C J)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, ∀ P : (C.obj n)ᵒᵖ ⥤ Type w,
    (ofStage C n).op.HasPointwiseRightKanExtension P]

/-- Restricting the assembled inverse image gives the stage inverse image naturally on sections. -/
private theorem restrictInverseImageIso_naturality
    (G : Sheaf K.toGrothendieck (Type w)) (n : SimplexCategory)
    {U V : (C.obj n)ᵒᵖ} (η : U ⟶ V) :
    (((restrictToDegree C J n).obj
      ((ofSheafSystem C J).obj ((inverseImageSystem C J K u0).obj G))).obj.map η ≫ 𝟙 _ =
      𝟙 _ ≫ ((stageTopos C J K u0 n)⁻¹.obj G).obj.map η) ∧
    (((stageTopos C J K u0 n)⁻¹.obj G).obj.map η ≫ 𝟙 _ =
      𝟙 _ ≫ ((restrictToDegree C J n).obj
      ((ofSheafSystem C J).obj ((inverseImageSystem C J K u0).obj G))).obj.map η) := by
  sorry

/-- Identity-on-sections identification of the degree-`n` restriction of `a⁻¹ G`
with `a_n⁻¹ G`. -/
private def restrictInverseImageIso (G : Sheaf K.toGrothendieck (Type w))
    (n : SimplexCategory) :
    (restrictToDegree C J n).obj
        ((ofSheafSystem C J).obj ((inverseImageSystem C J K u0).obj G)) ≅
      (stageTopos C J K u0 n)⁻¹.obj G where
  hom := ObjectProperty.homMk { app := fun _ ↦ 𝟙 _, naturality := fun _ _ η ↦
    (restrictInverseImageIso_naturality C J K u0 G n η).1 }
  inv := ObjectProperty.homMk
    { app := fun _ ↦ 𝟙 _
      naturality := fun _ _ η ↦
        (restrictInverseImageIso_naturality C J K u0 G n η).2 }
  hom_inv_id := by ext U x; rfl
  inv_hom_id := by ext U x; rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison between total and stage inverse images is natural in the input sheaf. -/
private theorem totalTopos_comp_ofStage_naturality (n : SimplexCategory)
    {G H : Sheaf K.toGrothendieck (Type w)} (α : G ⟶ H) :
    ((totalTopos C J K u0)⁻¹ ⋙ (ofStageMorphism C J n)⁻¹).map α ≫
        ((sheafificationIso
          ((restrictToDegree C J n).obj
            ((ofSheafSystem C J).obj
              ((inverseImageSystem C J K u0).obj H)))).symm ≪≫
        restrictInverseImageIso C J K u0 H n).hom =
      ((sheafificationIso
          ((restrictToDegree C J n).obj
            ((ofSheafSystem C J).obj
              ((inverseImageSystem C J K u0).obj G)))).symm ≪≫
        restrictInverseImageIso C J K u0 G n).hom ≫ (stageTopos C J K u0 n)⁻¹.map α := by
  let α' := (restrictToDegree C J n).map ((inverseImage C J K u0).map α)
  have h := (sheafificationNatIso (J n).toGrothendieck (Type w)).inv.naturality α'
  change (presheafToSheaf (J n).toGrothendieck (Type w)).map α'.hom ≫
      ((sheafificationIso ((restrictToDegree C J n).obj
        ((inverseImage C J K u0).obj H))).inv ≫
        (restrictInverseImageIso C J K u0 H n).hom) =
    (sheafificationIso ((restrictToDegree C J n).obj
      ((inverseImage C J K u0).obj G))).inv ≫
      (restrictInverseImageIso C J K u0 G n).hom ≫ (stageTopos C J K u0 n)⁻¹.map α
  change (presheafToSheaf (J n).toGrothendieck (Type w)).map α'.hom ≫
      (sheafificationIso ((restrictToDegree C J n).obj
        ((inverseImage C J K u0).obj H))).inv =
    (sheafificationIso ((restrictToDegree C J n).obj
      ((inverseImage C J K u0).obj G))).inv ≫ α' at h
  rw [← Category.assoc, h, Category.assoc]
  congr 1

/-- Inverse-image form of `a ∘ g_n = a_n`. -/
def totalTopos_comp_ofStage (n : SimplexCategory) :
    (totalTopos C J K u0)⁻¹ ⋙ (ofStageMorphism C J n)⁻¹ ≅
      (stageTopos C J K u0 n)⁻¹ :=
  NatIso.ofComponents
    (fun G ↦
      (sheafificationIso
          ((restrictToDegree C J n).obj
            ((ofSheafSystem C J).obj
              ((inverseImageSystem C J K u0).obj G)))).symm ≪≫
        restrictInverseImageIso C J K u0 G n)
    (fun α ↦ totalTopos_comp_ofStage_naturality C J K u0 n α)

end IsAugmentation

end CategoryTheory.SimplicialSites
