module

public import Mathlib.Algebra.Homology.Embedding.Connect
public import Mathlib.Algebra.Homology.Single
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.CategoryTheory.Sites.Simplicial.AugmentationAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Augmentation Čech cochains of abelian sheaves

Stage direct images and restriction-induced transitions form a cosimplicial sheaf.
Its alternating-coface complex extends to an integer-indexed cochain with the
equalizer direct image in degree `-1`.
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor AlgebraicTopology
open HomologicalComplex
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable {D : Type u} [Category.{v} D] (K : Precoverage D)
variable (u0 : D ⥤ C.obj ⦋0⦌)
variable [HasWeakSheafify K.toGrothendieck (Type w)]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology C J) (Type w)]
variable [∀ P : Dᵒᵖ ⥤ Type w, u0.op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [h_morphism : IsMorphismDiagram C J]
variable [h_aug : IsAugmentation C J K u0]
variable [∀ (n : SimplexCategory) (P : Dᵒᵖ ⥤ Type w),
    (IsAugmentation.stageFunctor C u0 n).op.HasLeftKanExtension P]
variable [∀ n, (ofStage C n).IsContinuous (J n).toGrothendieck (topology C J)]
variable [∀ n, ∀ P : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasLeftKanExtension P]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [∀ (n : SimplexCategory) (P : Dᵒᵖ ⥤ AddCommGrpCat.{w}),
    (IsAugmentation.stageFunctor C u0 n).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [HasWeakSheafify (topology C J) AddCommGrpCat.{w}]
variable [HasSheafify (topology C J) AddCommGrpCat.{w}]
variable [HasSheafify K.toGrothendieck AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (C.obj n)ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ofStage C n).op.HasLeftKanExtension P]
variable [HasEqualizers (Sheaf K.toGrothendieck AddCommGrpCat.{w})]
include h_morphism
include h_aug

/-- Stage direct image `a_{n,*}` of abelian sheaves, i.e. continuous sheaf
pushforward along the common composite `u_n`. -/
def IsAugmentation.abelianStagePushforward (n : SimplexCategory) :
    Sheaf (J n).toGrothendieck AddCommGrpCat.{w} ⥤
      Sheaf K.toGrothendieck AddCommGrpCat.{w} :=
  (IsAugmentation.stageFunctor C u0 n).sheafPushforwardContinuous AddCommGrpCat.{w}
    K.toGrothendieck (J n).toGrothendieck

/-- `abelianStagePushforward n` is continuous sheaf pushforward along `u_n`. -/
theorem IsAugmentation.abelianStagePushforward_eq (n : SimplexCategory) :
    IsAugmentation.abelianStagePushforward C J K u0 n =
      (IsAugmentation.stageFunctor C u0 n).sheafPushforwardContinuous AddCommGrpCat.{w}
        K.toGrothendieck (J n).toGrothendieck := by
  rfl

/-- Adjunction `a_n⁻¹ ⊣ a_{n,*}` on abelian sheaves. -/
def IsAugmentation.abelianStagePushforward_adjunction (n : SimplexCategory) :
    IsAugmentation.abelianStageInverseImage C J K u0 n ⊣
      IsAugmentation.abelianStagePushforward C J K u0 n :=
  (IsAugmentation.stageFunctor C u0 n).sheafAdjunctionContinuous AddCommGrpCat.{w}
    K.toGrothendieck (J n).toGrothendieck

/-- Direct-image mate of `a_m ∘ f_φ = a_n` on abelian sheaves. -/
def IsAugmentation.abelianStagePushforward_comp {m n : SimplexCategory} (φ : m ⟶ n) :
    (C.map φ).toFunctor.sheafPushforwardContinuous AddCommGrpCat.{w}
        (J m).toGrothendieck (J n).toGrothendieck ⋙
      IsAugmentation.abelianStagePushforward C J K u0 m ≅
    IsAugmentation.abelianStagePushforward C J K u0 n :=
  Functor.sheafPushforwardContinuousComp'
    (IsAugmentation.stageFunctor_compIso C J K u0 φ) AddCommGrpCat.{w}
    K.toGrothendieck (J m).toGrothendieck (J n).toGrothendieck

omit h_morphism h_aug in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction along a total-category simplex arrow is natural within its source stage. -/
private theorem stageRestrictMap_naturality (F : Sheaf (topology C J) AddCommGrpCat.{w})
    {m n : SimplexCategory} (φ : m ⟶ n)
    {V W : (C.obj m)ᵒᵖ} (η : V ⟶ W) :
    ((stageRestrict C J AddCommGrpCat.{w} m).obj F).obj.map η ≫
        F.obj.map (stageHom C φ W.unop).op =
      F.obj.map (stageHom C φ V.unop).op ≫
        ((C.map φ).toFunctor.op ⋙
          ((stageRestrict C J AddCommGrpCat.{w} n).obj F).obj).map η := by
  change F.obj.map ((ofStage C m).map η.unop).op ≫
      F.obj.map (stageHom C φ W.unop).op =
    F.obj.map (stageHom C φ V.unop).op ≫
      F.obj.map ((ofStage C n).map ((C.map φ).toFunctor.map η.unop)).op
  rw [← F.obj.map_comp, ← F.obj.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply Quiver.Hom.unop_inj
  change (ofStageMap C m η.unop).unop ≫ (stageHom C φ W.unop).unop =
    (stageHom C φ V.unop).unop ≫
      (ofStageMap C n ((C.map φ).toFunctor.map η.unop)).unop
  rw [ofStageMap_unop, ofStageMap_unop]
  exact (Grothendieck.ιNatTrans (F := C ⋙ Cat.opFunctor) φ).naturality η

/-- Restriction of `F` along the total-category arrow `(φ, 𝟙) : u_φ(V) ⟶ V`. -/
def stageRestrictMap (F : Sheaf (topology C J) AddCommGrpCat.{w})
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (stageRestrict C J AddCommGrpCat.{w} m).obj F ⟶
      ((C.map φ).toFunctor.sheafPushforwardContinuous AddCommGrpCat.{w}
        (J m).toGrothendieck (J n).toGrothendieck).obj
        ((stageRestrict C J AddCommGrpCat.{w} n).obj F) :=
  ObjectProperty.homMk
    { app := fun V ↦ F.obj.map (stageHom C φ V.unop).op
      naturality := fun _ _ η ↦ stageRestrictMap_naturality C J F φ η }

/-- The structure map `a_{m,*} F_m ⟶ a_{n,*} F_n` induced by a simplex operator
`φ : m ⟶ n`. -/
def abelianStagePushforward_map (F : Sheaf (topology C J) AddCommGrpCat.{w})
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (IsAugmentation.abelianStagePushforward C J K u0 m).obj
      ((stageRestrict C J AddCommGrpCat.{w} m).obj F) ⟶
    (IsAugmentation.abelianStagePushforward C J K u0 n).obj
      ((stageRestrict C J AddCommGrpCat.{w} n).obj F) :=
  (IsAugmentation.abelianStagePushforward C J K u0 m).map (stageRestrictMap C J F φ) ≫
    (IsAugmentation.abelianStagePushforward_comp C J K u0 φ).hom.app
      ((stageRestrict C J AddCommGrpCat.{w} n).obj F)

set_option backward.isDefEq.respectTransparency false in
/-- Simplex transition maps commute with morphisms of total sheaves. -/
private theorem abelianStagePushforward_map_naturality
    {A B : Sheaf (topology C J) AddCommGrpCat.{w}} (α : A ⟶ B)
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (IsAugmentation.abelianStagePushforward C J K u0 m).map
        ((stageRestrict C J AddCommGrpCat.{w} m).map α) ≫
      abelianStagePushforward_map C J K u0 B φ =
    abelianStagePushforward_map C J K u0 A φ ≫
      (IsAugmentation.abelianStagePushforward C J K u0 n).map
        ((stageRestrict C J AddCommGrpCat.{w} n).map α) := by
  have h : (stageRestrict C J AddCommGrpCat.{w} m).map α ≫ stageRestrictMap C J B φ =
      stageRestrictMap C J A φ ≫
        ((C.map φ).toFunctor.sheafPushforwardContinuous AddCommGrpCat.{w}
          (J m).toGrothendieck (J n).toGrothendieck).map
            ((stageRestrict C J AddCommGrpCat.{w} n).map α) := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    exact (α.hom.naturality (stageHom C φ V.unop).op).symm
  unfold abelianStagePushforward_map
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]
  simpa only [Functor.comp_map, Category.assoc] using
    congrArg (fun f ↦ (IsAugmentation.abelianStagePushforward C J K u0 m).map
      (stageRestrictMap C J A φ) ≫ f)
      ((IsAugmentation.abelianStagePushforward_comp C J K u0 φ).hom.naturality
        ((stageRestrict C J AddCommGrpCat.{w} n).map α))

/-- The two maps `a_{0,*} F_0 ⇉ a_{1,*} F_1` induced by the coface operators `δ i`. -/
def abelianPushforwardParallel (F : Sheaf (topology C J) AddCommGrpCat.{w}) (i : Fin 2) :
    (IsAugmentation.abelianStagePushforward C J K u0 ⦋0⦌).obj
      ((stageRestrict C J AddCommGrpCat.{w} ⦋0⦌).obj F) ⟶
    (IsAugmentation.abelianStagePushforward C J K u0 ⦋1⦌).obj
      ((stageRestrict C J AddCommGrpCat.{w} ⦋1⦌).obj F) :=
  abelianStagePushforward_map C J K u0 F (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)

/-- A morphism of total sheaves carries equalizing sections to equalizing sections. -/
private theorem IsAugmentation.abelianPushforwardMap_condition
    {A B : Sheaf (topology C J) AddCommGrpCat.{w}} (α : A ⟶ B) :
    (equalizer.ι (abelianPushforwardParallel C J K u0 A 0)
        (abelianPushforwardParallel C J K u0 A 1) ≫
      (IsAugmentation.abelianStagePushforward C J K u0 ⦋0⦌).map
        ((stageRestrict C J AddCommGrpCat.{w} ⦋0⦌).map α)) ≫
        abelianPushforwardParallel C J K u0 B 0 =
      (equalizer.ι (abelianPushforwardParallel C J K u0 A 0)
        (abelianPushforwardParallel C J K u0 A 1) ≫
      (IsAugmentation.abelianStagePushforward C J K u0 ⦋0⦌).map
        ((stageRestrict C J AddCommGrpCat.{w} ⦋0⦌).map α)) ≫
        abelianPushforwardParallel C J K u0 B 1 := by
  simp only [Category.assoc, abelianPushforwardParallel,
    abelianStagePushforward_map_naturality]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun f ↦ f ≫
    (IsAugmentation.abelianStagePushforward C J K u0 ⦋1⦌).map
      ((stageRestrict C J AddCommGrpCat.{w} ⦋1⦌).map α)) (equalizer.condition _ _)

/-- The equalizer morphism induced by a morphism of total sheaves. -/
private def IsAugmentation.abelianPushforwardMap
    {A B : Sheaf (topology C J) AddCommGrpCat.{w}} (α : A ⟶ B) :
    equalizer (abelianPushforwardParallel C J K u0 A 0)
      (abelianPushforwardParallel C J K u0 A 1) ⟶
      equalizer (abelianPushforwardParallel C J K u0 B 0)
        (abelianPushforwardParallel C J K u0 B 1) :=
  equalizer.lift (equalizer.ι (abelianPushforwardParallel C J K u0 A 0)
        (abelianPushforwardParallel C J K u0 A 1) ≫
      (IsAugmentation.abelianStagePushforward C J K u0 ⦋0⦌).map
        ((stageRestrict C J AddCommGrpCat.{w} ⦋0⦌).map α))
    (IsAugmentation.abelianPushforwardMap_condition C J K u0 α)

set_option backward.isDefEq.respectTransparency false in
/-- The induced equalizer morphisms preserve identities and composition. -/
private theorem IsAugmentation.abelianPushforwardMap_laws :
    (∀ A : Sheaf (topology C J) AddCommGrpCat.{w},
      IsAugmentation.abelianPushforwardMap C J K u0 (𝟙 A) =
        𝟙 (equalizer (abelianPushforwardParallel C J K u0 A 0)
          (abelianPushforwardParallel C J K u0 A 1))) ∧
    (∀ {A B E : Sheaf (topology C J) AddCommGrpCat.{w}} (α : A ⟶ B) (β : B ⟶ E),
      IsAugmentation.abelianPushforwardMap C J K u0 (α ≫ β) =
        IsAugmentation.abelianPushforwardMap C J K u0 α ≫
          IsAugmentation.abelianPushforwardMap C J K u0 β) := by
  constructor
  · intro A
    apply equalizer.hom_ext
    simp [IsAugmentation.abelianPushforwardMap, equalizer.lift_ι]
  · intro A B E α β
    apply equalizer.hom_ext
    simp [IsAugmentation.abelianPushforwardMap, equalizer.lift_ι, Category.assoc]

/-- Direct image `a_*` of abelian sheaves, sending `F` to the equalizer of
`a_{0,*} F_0 ⇉ a_{1,*} F_1`. -/
def IsAugmentation.abelianPushforward :
    Sheaf (topology C J) AddCommGrpCat.{w} ⥤
      Sheaf K.toGrothendieck AddCommGrpCat.{w} where
  obj F :=
    equalizer (abelianPushforwardParallel C J K u0 F 0)
      (abelianPushforwardParallel C J K u0 F 1)
  map α := IsAugmentation.abelianPushforwardMap C J K u0 α
  map_id A := (IsAugmentation.abelianPushforwardMap_laws C J K u0).1 A
  map_comp α β := (IsAugmentation.abelianPushforwardMap_laws C J K u0).2 α β

/-- The object `a_* F` is the equalizer of the two coface maps. -/
theorem IsAugmentation.abelianPushforward_obj
    (F : Sheaf (topology C J) AddCommGrpCat.{w}) :
    (IsAugmentation.abelianPushforward C J K u0).obj F =
      equalizer (abelianPushforwardParallel C J K u0 F 0)
        (abelianPushforwardParallel C J K u0 F 1) := by
  rfl

/-- The comparison `a_* F ⟶ a_{0,*} F_0`. -/
def IsAugmentation.abelianPushforwardι
    (F : Sheaf (topology C J) AddCommGrpCat.{w}) :
    (IsAugmentation.abelianPushforward C J K u0).obj F ⟶
      (IsAugmentation.abelianStagePushforward C J K u0 ⦋0⦌).obj
        ((stageRestrict C J AddCommGrpCat.{w} ⦋0⦌).obj F) :=
  equalizer.ι (abelianPushforwardParallel C J K u0 F 0)
    (abelianPushforwardParallel C J K u0 F 1)

section

omit h_morphism h_aug

private theorem cech_transport_unique {E : Type*} [Category* E] {X Y : E}
    {f g : X ⟶ Y}
    (hf : ∃ p : X = Y, f = eqToHom p) (hg : ∃ p : X = Y, g = eqToHom p) : f = g := by
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  rfl

private theorem cech_transport_eqToHom {E : Type*} [Category* E] {X Y : E}
    (p : X = Y) : ∃ q : X = Y, eqToHom p = eqToHom q := ⟨p, rfl⟩

private theorem cech_transport_id {E : Type*} [Category* E] (X : E) :
    ∃ p : X = X, 𝟙 X = eqToHom p := ⟨rfl, rfl⟩

private theorem cech_transport_comp {E : Type*} [Category* E] {X Y Z : E}
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : ∃ p : X = Y, f = eqToHom p) (hg : ∃ q : Y = Z, g = eqToHom q) :
    ∃ r : X = Z, f ≫ g = eqToHom r := by
  rcases hf with ⟨p, rfl⟩
  rcases hg with ⟨q, rfl⟩
  exact ⟨p.trans q, eqToHom_trans p q⟩

private theorem cech_transport_map {E H : Type*} [Category* E] [Category* H]
    (G : E ⥤ H) {X Y : E} {f : X ⟶ Y} (hf : ∃ p : X = Y, f = eqToHom p) :
    ∃ q : G.obj X = G.obj Y, G.map f = eqToHom q := by
  rcases hf with ⟨p, rfl⟩
  exact ⟨congrArg G.obj p, eqToHom_map G p⟩

end

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The simplex transition maps preserve identities and composition. -/
private theorem pushforwardCosimplicial_laws (F : Sheaf (topology C J) AddCommGrpCat.{w}) :
    (∀ n : SimplexCategory,
      abelianStagePushforward_map C J K u0 F (𝟙 n) =
        𝟙 ((IsAugmentation.abelianStagePushforward C J K u0 n).obj
          ((stageRestrict C J AddCommGrpCat.{w} n).obj F))) ∧
    (∀ {l m n : SimplexCategory} (φ : l ⟶ m) (ψ : m ⟶ n),
      abelianStagePushforward_map C J K u0 F (φ ≫ ψ) =
        abelianStagePushforward_map C J K u0 F φ ≫
          abelianStagePushforward_map C J K u0 F ψ) := by
  constructor
  · intro n
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    change F.obj.map (stageHom C (𝟙 n)
        ((IsAugmentation.stageFunctor C u0 n).obj V.unop)).op ≫
      F.obj.map ((ofStage C n).map
        ((IsAugmentation.stageFunctor_compIso C J K u0 (𝟙 n)).inv.app V.unop)).op = 𝟙 _
    rw [← F.obj.map_comp, ← F.obj.map_id]
    congr 1
    apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    apply Grothendieck.ext _ _ (by simp [stageHom, homMk, ofStage, ofStageMap, ofObj])
    apply Quiver.Hom.unop_inj
    simp [stageHom, ofStage, ofStageMap, homMk,
      IsAugmentation.stageFunctor_compIso, map_comp_toFunctor, Cat.opFunctor, Functor.toCatHom, eqToHom_map, Category.assoc]
    apply cech_transport_unique
    all_goals solve_by_elim (maxDepth := 32) only
      [cech_transport_eqToHom, cech_transport_id, cech_transport_comp, cech_transport_map]
  · intro l m n φ ψ
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    change F.obj.map (stageHom C (φ ≫ ψ)
        ((IsAugmentation.stageFunctor C u0 l).obj V.unop)).op ≫
      F.obj.map ((ofStage C n).map
        ((IsAugmentation.stageFunctor_compIso C J K u0 (φ ≫ ψ)).inv.app V.unop)).op =
      (F.obj.map (stageHom C φ
        ((IsAugmentation.stageFunctor C u0 l).obj V.unop)).op ≫
        F.obj.map ((ofStage C m).map
          ((IsAugmentation.stageFunctor_compIso C J K u0 φ).inv.app V.unop)).op) ≫
      (F.obj.map (stageHom C ψ
        ((IsAugmentation.stageFunctor C u0 m).obj V.unop)).op ≫
        F.obj.map ((ofStage C n).map
          ((IsAugmentation.stageFunctor_compIso C J K u0 ψ).inv.app V.unop)).op)
    simp only [← F.obj.map_comp]
    congr 1
    apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    apply Grothendieck.ext _ _ (by simp [stageHom, homMk, ofStage, ofStageMap, ofObj])
    apply Quiver.Hom.unop_inj
    simp [stageHom, ofStage, ofStageMap, homMk,
      IsAugmentation.stageFunctor_compIso, map_comp_toFunctor, eqToHom_map, Cat.opFunctor, Functor.toCatHom, Category.assoc]
    apply cech_transport_unique
    all_goals solve_by_elim (maxDepth := 32) only
      [cech_transport_eqToHom, cech_transport_id, cech_transport_comp, cech_transport_map]

/-- The cosimplicial abelian sheaf `n ↦ a_{n,*} F_n` on `D`. -/
def pushforwardCosimplicial (F : Sheaf (topology C J) AddCommGrpCat.{w}) :
    CosimplicialObject (Sheaf K.toGrothendieck AddCommGrpCat.{w}) where
  obj n :=
    (IsAugmentation.abelianStagePushforward C J K u0 n).obj
      ((stageRestrict C J AddCommGrpCat.{w} n).obj F)
  map φ := abelianStagePushforward_map C J K u0 F φ
  map_id n := (pushforwardCosimplicial_laws C J K u0 F).1 n
  map_comp φ ψ := (pushforwardCosimplicial_laws C J K u0 F).2 φ ψ

/-- Degree `n` of `pushforwardCosimplicial` is the abelian sheaf `a_{n,*} F_n`. -/
theorem pushforwardCosimplicial_obj (F : Sheaf (topology C J) AddCommGrpCat.{w})
    (n : SimplexCategory) :
    (pushforwardCosimplicial C J K u0 F).obj n =
      (IsAugmentation.abelianStagePushforward C J K u0 n).obj
        ((stageRestrict C J AddCommGrpCat.{w} n).obj F) := by
  rfl

/-- The unaugmented cochain `a_{0,*} F_0 → a_{1,*} F_1 → ⋯` of abelian sheaves on
`D`. -/
abbrev cechComplex (F : Sheaf (topology C J) AddCommGrpCat.{w}) :
    CochainComplex (Sheaf K.toGrothendieck AddCommGrpCat.{w}) ℕ :=
  (alternatingCofaceMapComplex _).obj (pushforwardCosimplicial C J K u0 F)

/-- Degree `n` of `cechComplex` is `a_{n,*} F_n`. -/
theorem cechComplex_X (F : Sheaf (topology C J) AddCommGrpCat.{w}) (n : ℕ) :
    (cechComplex C J K u0 F).X n = (pushforwardCosimplicial C J K u0 F).obj ⦋n⦌ := by
  rfl

/-- Differentials of `cechComplex` are the alternating sums of coface maps. -/
theorem cechComplex_d_eq (F : Sheaf (topology C J) AddCommGrpCat.{w}) (n : ℕ) :
    (cechComplex C J K u0 F).d n (n + 1) =
      ∑ i : Fin (n + 2),
        (-1 : ℤ) ^ (i : ℕ) • (pushforwardCosimplicial C J K u0 F).δ i := by
  simp [cechComplex, alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
    AlternatingCofaceMapComplex.objD]

/-- The connecting differential `a_* F ⟶ a_{0,*} F_0` from `single₀ (a_* F)` into
the unaugmented cochain. -/
def cechConnect_d₀ (F : Sheaf (topology C J) AddCommGrpCat.{w}) :
    ((ChainComplex.single₀ _).obj
        ((IsAugmentation.abelianPushforward C J K u0).obj F)).X 0 ⟶
      (cechComplex C J K u0 F).X 0 :=
  IsAugmentation.abelianPushforwardι C J K u0 F

/-- The connecting differential is the equalizer comparison `a_* F ⟶ a_{0,*} F_0`. -/
theorem cechConnect_d₀_eq (F : Sheaf (topology C J) AddCommGrpCat.{w}) :
    cechConnect_d₀ C J K u0 F = IsAugmentation.abelianPushforwardι C J K u0 F := by
  rfl

/-- The connecting differential annihilates the outgoing differential of
`single₀ (a_* F)`. -/
theorem cechConnect_comp_d₀ (F : Sheaf (topology C J) AddCommGrpCat.{w}) :
    ((ChainComplex.single₀ _).obj
          ((IsAugmentation.abelianPushforward C J K u0).obj F)).d 1 0 ≫
        cechConnect_d₀ C J K u0 F = 0 := by
  simp only [HomologicalComplex.single_obj_d, zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The connecting differential equalizes the first coface of the unaugmented
cochain. -/
theorem cechConnect_d₀_comp (F : Sheaf (topology C J) AddCommGrpCat.{w}) :
    cechConnect_d₀ C J K u0 F ≫ (cechComplex C J K u0 F).d 0 1 = 0 := by
  rw [cechComplex_d_eq]
  change equalizer.ι (abelianPushforwardParallel C J K u0 F 0)
    (abelianPushforwardParallel C J K u0 F 1) ≫
    (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
      abelianStagePushforward_map C J K u0 F (SimplexCategory.δ i)) = 0
  simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, Fin.val_one, pow_one]
  change equalizer.ι (abelianPushforwardParallel C J K u0 F 0)
    (abelianPushforwardParallel C J K u0 F 1) ≫
    ((1 : ℤ) • abelianPushforwardParallel C J K u0 F 0 +
      (-1 : ℤ) • abelianPushforwardParallel C J K u0 F 1) = 0
  simp only [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, Preadditive.comp_sub,
    sub_eq_zero]
  exact equalizer.condition _ _

/-- Connecting data for the ℤ-indexed cochain, with `a_* F` in degree `-1`. -/
def cechConnect (F : Sheaf (topology C J) AddCommGrpCat.{w}) :
    CochainComplex.ConnectData
      ((ChainComplex.single₀ _).obj ((IsAugmentation.abelianPushforward C J K u0).obj F))
      (cechComplex C J K u0 F) where
  d₀ := cechConnect_d₀ C J K u0 F
  comp_d₀ := cechConnect_comp_d₀ C J K u0 F
  d₀_comp := cechConnect_d₀_comp C J K u0 F

/-- The canonical cochain `0 → a_* F → a_{0,*} F_0 → a_{1,*} F_1 → ⋯` of abelian
sheaves on `D`. -/
def augmentationCechCochain (F : Sheaf (topology C J) AddCommGrpCat.{w}) :
    CochainComplex (Sheaf K.toGrothendieck AddCommGrpCat.{w}) ℤ :=
  (cechConnect C J K u0 F).cochainComplex

/-- Degree `-1` of `augmentationCechCochain` is the abelian sheaf `a_* F`. -/
theorem augmentationCechCochain_X_negOne
    (F : Sheaf (topology C J) AddCommGrpCat.{w}) :
    (augmentationCechCochain C J K u0 F).X (-1) =
      (IsAugmentation.abelianPushforward C J K u0).obj F := by
  rfl

/-- Degree `n ≥ 0` of `augmentationCechCochain` is `a_{n,*} F_n`. -/
theorem augmentationCechCochain_X_ofNat
    (F : Sheaf (topology C J) AddCommGrpCat.{w}) (n : ℕ) :
    (augmentationCechCochain C J K u0 F).X n =
      (IsAugmentation.abelianStagePushforward C J K u0 ⦋n⦌).obj
        ((stageRestrict C J AddCommGrpCat.{w} ⦋n⦌).obj F) := by
  rfl

/-- The differential out of degree `-1` is the comparison `a_* F ⟶ a_{0,*} F_0`. -/
theorem augmentationCechCochain_d_negOne_zero
    (F : Sheaf (topology C J) AddCommGrpCat.{w}) :
    (augmentationCechCochain C J K u0 F).d (-1) 0 = cechConnect_d₀ C J K u0 F := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The augmented Čech cochain is exact in degrees `-1` and `0`. -/
theorem augmentationCechCochain_exactAt_negOne_zero
    (F : Sheaf (topology C J) AddCommGrpCat.{w})
    (n : ℤ) (hn : n = (-1 : ℤ) ∨ n = (0 : ℤ)) :
    (augmentationCechCochain C J K u0 F).ExactAt n := by
  rcases hn with rfl | rfl
  · apply (HomologicalComplex.exactAt_iff' (K := augmentationCechCochain C J K u0 F)
      (i := (-2 : ℤ)) (j := (-1 : ℤ)) (k := 0)
      (by simp) (by simp)).2
    apply (ShortComplex.exact_iff_mono _ ?_).2
    · change Mono (equalizer.ι (abelianPushforwardParallel C J K u0 F 0)
        (abelianPushforwardParallel C J K u0 F 1))
      infer_instance
    · change ((ChainComplex.single₀ _).obj
        ((IsAugmentation.abelianPushforward C J K u0).obj F)).d 1 0 = 0
      rfl
  · apply (HomologicalComplex.exactAt_iff' (K := augmentationCechCochain C J K u0 F)
      (i := (-1 : ℤ)) (j := (0 : ℤ)) (k := 1)
      (by simp) (by simp)).2
    have hd : (cechComplex C J K u0 F).d 0 1 =
        abelianPushforwardParallel C J K u0 F 0 -
          abelianPushforwardParallel C J K u0 F 1 := by
      rw [cechComplex_d_eq]
      change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
        abelianStagePushforward_map C J K u0 F (SimplexCategory.δ i)) = _
      simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, Fin.val_one, pow_one]
      change (1 : ℤ) • abelianPushforwardParallel C J K u0 F 0 +
        (-1 : ℤ) • abelianPushforwardParallel C J K u0 F 1 = _
      simp [sub_eq_add_neg]
    change (ShortComplex.mk
      (equalizer.ι (abelianPushforwardParallel C J K u0 F 0)
        (abelianPushforwardParallel C J K u0 F 1))
      ((cechComplex C J K u0 F).d 0 1) _).Exact
    apply ShortComplex.exact_of_f_is_kernel
    apply KernelFork.IsLimit.ofι'
    intro A k hk
    have heq : k ≫ abelianPushforwardParallel C J K u0 F 0 =
        k ≫ abelianPushforwardParallel C J K u0 F 1 := by
      change k ≫ (cechComplex C J K u0 F).d 0 1 = 0 at hk
      simpa only [hd, Preadditive.comp_sub, sub_eq_zero] using hk
    exact ⟨equalizer.lift k heq, by simp⟩

/-- The augmented Čech cochain of an injective total sheaf is acyclic. -/
theorem augmentationCechCochain_acyclic_of_injective
    (F : Sheaf (topology C J) AddCommGrpCat.{w}) [Injective F] :
    (augmentationCechCochain C J K u0 F).Acyclic := sorry

end CategoryTheory.SimplicialSites
