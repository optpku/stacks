module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Sites.Simplicial.FaceDescent
public import ReasLib.CategoryTheory.Sites.Simplicial.Cartesian

/-!
# Equivalence between cartesian sheaves and face-descent data

Cartesian sheaves on `C_total` are equivalent to pairs `(F, α)` on `C_0` and `C_1`
satisfying the `C_2` cocycle.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites.Sheaf

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [instWeakSheafify : ∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [instLeftKan : ∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [instMorphismDiagram : IsMorphismDiagram.{u, v, w} C J]
variable (A : Type (w + 1)) [Category.{w} A]
variable [instWeakSheafifyA : ∀ n, HasWeakSheafify (J n).toGrothendieck A]
variable [instLeftKanA : ∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ A),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
include instMorphismDiagram instWeakSheafify instLeftKan instWeakSheafifyA instLeftKanA

/-- The object property of being a cartesian sheaf on `C_total`. -/
abbrev cartesianProperty : ObjectProperty (Sheaf (topology C J) A) :=
  fun F ↦ IsCartesian.{u, v, w} C J F

/-- The category of cartesian sheaves on `C_total` with coefficients in `A`. -/
abbrev Cartesian := (cartesianProperty C J A).FullSubcategory

/-- The structure morphism of a cartesian sheaf is cartesian. -/
instance cartesian_isCartesian (F : Cartesian C J A) : IsCartesian.{u, v, w} C J F.obj :=
  F.property

/-- Extract the pair `(F_0, α)` from a cartesian sheaf, with
`α = F(δ 1) ≪≫ F(δ 0).symm`. -/
def toDescent (F : Cartesian C J A) : FaceDescent C J A :=
  FaceDescent.ofIso ((stageRestrict C J A ⦋0⦌).obj F.obj)
    (transitionIso.{u, v, w} C J F.obj (SimplexCategory.δ (1 : Fin 2)) ≪≫
      (transitionIso.{u, v, w} C J F.obj (SimplexCategory.δ (0 : Fin 2))).symm)
    sorry

/-- The sheaf on `C_0` extracted by `toDescent` is the degree-zero component. -/
theorem toDescent_sheaf (F : Cartesian C J A) :
    (toDescent C J A F).sheaf = (stageRestrict C J A ⦋0⦌).obj F.obj :=
  rfl

/-- Restriction of a reconstructed sheaf along a total-category morphism `(φ, g)`. -/
def ofDescentPresheafMap (D : FaceDescent C J A) {U V : totalSite C} (η : U ⟶ V) :
    (((C.map (vertexOp (degree V))).toFunctor.sheafPullback A
      (J ⦋0⦌).toGrothendieck (J (degree V)).toGrothendieck).obj D.sheaf).obj.obj (op (obj V)) ⟶
      (((C.map (vertexOp (degree U))).toFunctor.sheafPullback A
        (J ⦋0⦌).toGrothendieck (J (degree U)).toGrothendieck).obj D.sheaf).obj.obj (op (obj U)) :=
  ((((C.map (homToPair η).1).toFunctor.sheafAdjunctionContinuous A
          (J (degree V)).toGrothendieck (J (degree U)).toGrothendieck).homEquiv
        (((C.map (vertexOp (degree V))).toFunctor.sheafPullback A
          (J ⦋0⦌).toGrothendieck (J (degree V)).toGrothendieck).obj D.sheaf)
        (((C.map (vertexOp (degree U))).toFunctor.sheafPullback A
          (J ⦋0⦌).toGrothendieck (J (degree U)).toGrothendieck).obj D.sheaf))
      (FaceDescent.transitionOf (homToPair η).1 D)).hom.app (op (obj V)) ≫
    (Functor.sheafPushforwardContinuousObjObjIso (C.map (homToPair η).1).toFunctor A
      (((C.map (vertexOp (degree U))).toFunctor.sheafPullback A
        (J ⦋0⦌).toGrothendieck (J (degree U)).toGrothendieck).obj D.sheaf) (obj V)).hom ≫
    (((C.map (vertexOp (degree U))).toFunctor.sheafPullback A
      (J ⦋0⦌).toGrothendieck (J (degree U)).toGrothendieck).obj D.sheaf).obj.map (homToPair η).2.op

/-- The assembled presheaf on `C_total` associated to a pair `(F, α)`: value at `U` is
`(f_{τ^{deg U}_{deg U}})⁻¹ F` at `obj U`. -/
def ofDescentPresheaf (D : FaceDescent C J A) : (totalSite C)ᵒᵖ ⥤ A where
  obj W :=
    (((C.map (vertexOp (degree W.unop))).toFunctor.sheafPullback A
      (J ⦋0⦌).toGrothendieck (J (degree W.unop)).toGrothendieck).obj D.sheaf).obj.obj
      (op (obj W.unop))
  map {W Z} η := ofDescentPresheafMap C J A D η.unop
  map_id := sorry
  map_comp := sorry

/-- Assemble a sheaf on `C_total` from a face-descent pair. -/
def ofDescent (D : FaceDescent C J A) : Sheaf (topology C J) A :=
  ⟨ofDescentPresheaf C J A D, sorry⟩

/-- Sections of `ofDescent D` over `U` are the sections of `(f_{τ^{deg U}_{deg U}})⁻¹ F`
over `obj U`. -/
theorem ofDescent_obj_app (D : FaceDescent C J A) (U : totalSite C) :
    (ofDescent C J A D).obj.obj (op U) =
      (((C.map (vertexOp (degree U))).toFunctor.sheafPullback A
        (J ⦋0⦌).toGrothendieck (J (degree U)).toGrothendieck).obj D.sheaf).obj.obj (op (obj U)) :=
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The last-vertex comparisons commute with morphisms of face-descent data. -/
theorem FaceDescent.transitionOf_naturality {D E : FaceDescent C J A}
    (α : FaceDescent.Hom D E) {n m : SimplexCategory} (φ : n ⟶ m) :
    ((C.map φ).toFunctor.sheafPullback A (J n).toGrothendieck (J m).toGrothendieck).map
        (((C.map (vertexOp n)).toFunctor.sheafPullback A
          (J ⦋0⦌).toGrothendieck (J n).toGrothendieck).map α.hom) ≫
        FaceDescent.transitionOf φ E =
      FaceDescent.transitionOf φ D ≫
        ((C.map (vertexOp m)).toFunctor.sheafPullback A
          (J ⦋0⦌).toGrothendieck (J m).toGrothendieck).map α.hom := by
  dsimp only [FaceDescent.transitionOf]
  simp only [Category.assoc]
  erw [(inverseImageCompIso C J A (vertexOp n) φ).inv.naturality_assoc,
    (recodeInverseImage C J A (vertexOp_comp φ)).hom.naturality_assoc,
    (inverseImageCompIso C J A (SimplexCategory.δ (1 : Fin 2))
      (edgeOp φ)).hom.naturality_assoc]
  dsimp only [Functor.comp_map]
  erw [← Functor.map_comp_assoc, α.comm, Functor.map_comp_assoc,
    (inverseImageCompIso C J A (SimplexCategory.δ (0 : Fin 2))
      (edgeOp φ)).inv.naturality_assoc,
    (recodeInverseImage C J A (edgeOp_comp_δ0 φ)).hom.naturality]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The sheaf morphism on `C_total` induced by a morphism of face-descent pairs. -/
def ofDescentMap {D E : FaceDescent C J A} (α : FaceDescent.Hom D E) :
    ofDescent C J A D ⟶ ofDescent C J A E :=
  ObjectProperty.homMk
    { app := fun W ↦
        (((C.map (vertexOp (degree W.unop))).toFunctor.sheafPullback A
          (J ⦋0⦌).toGrothendieck (J (degree W.unop)).toGrothendieck).map α.hom).hom.app
          (op (obj W.unop))
      naturality W Z η := by
        let φ := (homToPair η.unop).1
        let p := (C.map (vertexOp (degree W.unop))).toFunctor.sheafPullback A
          (J ⦋0⦌).toGrothendieck (J (degree W.unop)).toGrothendieck
        let q := (C.map (vertexOp (degree Z.unop))).toFunctor.sheafPullback A
          (J ⦋0⦌).toGrothendieck (J (degree Z.unop)).toGrothendieck
        let adj := (C.map φ).toFunctor.sheafAdjunctionContinuous A
          (J (degree W.unop)).toGrothendieck (J (degree Z.unop)).toGrothendieck
        have h := adj.homEquiv_naturality_left_square (p.map α.hom)
          (FaceDescent.transitionOf φ E) (FaceDescent.transitionOf φ D) (q.map α.hom)
          (FaceDescent.transitionOf_naturality C J A α φ)
        have he := congrArg (fun a ↦ a.hom.app (op (obj W.unop))) h
        change (p.map α.hom).hom.app (op (obj W.unop)) ≫
            ((adj.homEquiv _ _) (FaceDescent.transitionOf φ E)).hom.app (op (obj W.unop)) =
          ((adj.homEquiv _ _) (FaceDescent.transitionOf φ D)).hom.app (op (obj W.unop)) ≫
            (q.map α.hom).hom.app ((C.map φ).toFunctor.op.obj (op (obj W.unop))) at he
        change (((adj.homEquiv _ _) (FaceDescent.transitionOf φ D)).hom.app
            (op (obj W.unop)) ≫ (𝟙 _ ≫ (q.obj D.sheaf).obj.map (homToPair η.unop).2.op)) ≫
            (q.map α.hom).hom.app (op (obj Z.unop)) =
          (p.map α.hom).hom.app (op (obj W.unop)) ≫
            (((adj.homEquiv _ _) (FaceDescent.transitionOf φ E)).hom.app
              (op (obj W.unop)) ≫ (𝟙 _ ≫ (q.obj E.sheaf).obj.map (homToPair η.unop).2.op))
        simp only [Category.id_comp, Category.assoc]
        erw [(q.map α.hom).hom.naturality, ← Category.assoc]
        simpa only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
          Category.assoc] using congrArg
          (fun a ↦ a ≫ (q.obj E.sheaf).obj.map (homToPair η.unop).2.op) he.symm }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The functor sending a cartesian sheaf to the extracted pair `(F_0, α)`. -/
def toDescentFunctor : Cartesian C J A ⥤ FaceDescent C J A where
  obj F := toDescent C J A F
  map {F G} f := FaceDescent.homMk ((stageRestrict C J A ⦋0⦌).map f.hom) (by
    change _ ≫ ((transitionIso C J G.obj (SimplexCategory.δ (1 : Fin 2))).hom ≫
      (transitionIso C J G.obj (SimplexCategory.δ (0 : Fin 2))).inv) =
      ((transitionIso C J F.obj (SimplexCategory.δ (1 : Fin 2))).hom ≫
        (transitionIso C J F.obj (SimplexCategory.δ (0 : Fin 2))).inv) ≫ _
    apply (cancel_mono (transitionIso C J G.obj (SimplexCategory.δ (0 : Fin 2))).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    erw [sheafTransition_naturality C J A (SimplexCategory.δ (0 : Fin 2)) f.hom]
    simp only [← transitionIso_hom, Iso.inv_hom_id_assoc]
    exact sheafTransition_naturality C J A (SimplexCategory.δ (1 : Fin 2)) f.hom)
  map_id F := by
    apply FaceDescent.Hom.ext_hom
    exact (stageRestrict C J A ⦋0⦌).map_id F.obj
  map_comp f g := by
    apply FaceDescent.Hom.ext_hom
    exact (stageRestrict C J A ⦋0⦌).map_comp f.hom g.hom

/-- On objects, `toDescentFunctor` is `toDescent`. -/
theorem toDescentFunctor_obj (F : Cartesian C J A) :
    (toDescentFunctor C J A).obj F = toDescent C J A F :=
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The functor assembling a cartesian sheaf on `C_total` from a face-descent pair. -/
def ofDescentFunctor : FaceDescent C J A ⥤ Cartesian C J A where
  obj D := ⟨ofDescent C J A D, sorry⟩
  map {D E} α := ObjectProperty.homMk (ofDescentMap C J A α)
  map_id D := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext W
    change (((C.map (vertexOp (degree W.unop))).toFunctor.sheafPullback A
      (J ⦋0⦌).toGrothendieck (J (degree W.unop)).toGrothendieck).map
        (𝟙 D.sheaf)).hom.app (op (obj W.unop)) = 𝟙 _
    simp
  map_comp α β := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext W
    change (((C.map (vertexOp (degree W.unop))).toFunctor.sheafPullback A
      (J ⦋0⦌).toGrothendieck (J (degree W.unop)).toGrothendieck).map
        (α.hom ≫ β.hom)).hom.app (op (obj W.unop)) = _
    simp [ofDescentMap]

/-- On objects, the underlying sheaf of `ofDescentFunctor` is `ofDescent`. -/
theorem ofDescentFunctor_obj_obj (D : FaceDescent C J A) :
    ((ofDescentFunctor C J A).obj D).obj = ofDescent C J A D :=
  rfl

/-- Component of the unit isomorphism on underlying presheaves. -/
def cartesianUnitPresheaf (F : Cartesian C J A) :
    F.obj.obj ⟶ (ofDescent C J A (toDescent C J A F)).obj where
  app W :=
    ((ofStage C (degree W.unop)).sheafPushforwardContinuousObjObjIso A F.obj (obj W.unop)).inv ≫
      (transitionIso.{u, v, w} C J F.obj (vertexOp (degree W.unop))).inv.hom.app
        (op (obj W.unop))
  naturality := sorry

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Component of the inverse unit isomorphism on underlying presheaves. -/
def cartesianUnitPresheafInv (F : Cartesian C J A) :
    (ofDescent C J A (toDescent C J A F)).obj ⟶ F.obj.obj where
  app W :=
    (transitionIso.{u, v, w} C J F.obj (vertexOp (degree W.unop))).hom.hom.app
        (op (obj W.unop)) ≫
      ((ofStage C (degree W.unop)).sheafPushforwardContinuousObjObjIso A F.obj (obj W.unop)).hom
  naturality W Z η := by
    let e (V : (totalSite C)ᵒᵖ) :
        F.obj.obj.obj V ≅ (ofDescent C J A (toDescent C J A F)).obj.obj V :=
      ((ofStage C (degree V.unop)).sheafPushforwardContinuousObjObjIso A
        (J := (J (degree V.unop)).toGrothendieck) (K := topology C J) F.obj
        (obj V.unop)).symm ≪≫
        (((sheafToPresheaf (J (degree V.unop)).toGrothendieck A).mapIso
          (transitionIso C J F.obj (vertexOp (degree V.unop)))).symm.app
          (op (obj V.unop)))
    change _ ≫ (e Z).inv = (e W).inv ≫ _
    apply ((e Z).comp_inv_eq).2
    erw [Category.assoc,
      show F.obj.obj.map η ≫ (e Z).hom =
        (e W).hom ≫ (ofDescent C J A (toDescent C J A F)).obj.map η from
        (cartesianUnitPresheaf C J A F).naturality η]
    simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The unit isomorphism on underlying sheaves of the cartesian / face-descent equivalence. -/
def cartesianUnitSheafIso (F : Cartesian C J A) :
    F.obj ≅ ofDescent C J A (toDescent C J A F) :=
  { hom := ObjectProperty.homMk (cartesianUnitPresheaf C J A F)
    inv := ObjectProperty.homMk (cartesianUnitPresheafInv C J A F)
    hom_inv_id := by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext W
      let e :=
        ((ofStage C (degree W.unop)).sheafPushforwardContinuousObjObjIso A
          (J := (J (degree W.unop)).toGrothendieck) (K := topology C J)
          F.obj (obj W.unop)).symm ≪≫
          (((sheafToPresheaf (J (degree W.unop)).toGrothendieck A).mapIso
            (transitionIso C J F.obj (vertexOp (degree W.unop)))).symm.app
            (op (obj W.unop)))
      exact e.hom_inv_id
    inv_hom_id := by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext W
      let e :=
        ((ofStage C (degree W.unop)).sheafPushforwardContinuousObjObjIso A
          (J := (J (degree W.unop)).toGrothendieck) (K := topology C J)
          F.obj (obj W.unop)).symm ≪≫
          (((sheafToPresheaf (J (degree W.unop)).toGrothendieck A).mapIso
            (transitionIso C J F.obj (vertexOp (degree W.unop)))).symm.app
            (op (obj W.unop)))
      exact e.inv_hom_id }

/-- The unit isomorphism of the cartesian / face-descent equivalence, at an object `F`. -/
def cartesianUnitApp (F : Cartesian C J A) :
    F ≅ (ofDescentFunctor C J A).obj ((toDescentFunctor C J A).obj F) :=
  (cartesianProperty C J A).isoMk (cartesianUnitSheafIso C J A F)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The unit natural isomorphism `𝟭 ≅ toDescentFunctor ⋙ ofDescentFunctor`. -/
def cartesianUnitIso :
    𝟭 (Cartesian C J A) ≅ toDescentFunctor C J A ⋙ ofDescentFunctor C J A :=
  NatIso.ofComponents (fun F ↦ cartesianUnitApp C J A F) (by
    intro F G f
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext W
    let φ := vertexOp (degree W.unop)
    have h : (stageRestrict C J A (degree W.unop)).map f.hom ≫
        (transitionIso C J G.obj φ).inv =
        (transitionIso C J F.obj φ).inv ≫
          ((C.map φ).toFunctor.sheafPullback A
            (J ⦋0⦌).toGrothendieck (J (degree W.unop)).toGrothendieck).map
            ((stageRestrict C J A ⦋0⦌).map f.hom) := by
      apply (cancel_mono (transitionIso C J G.obj φ).hom).1
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      erw [sheafTransition_naturality C J A φ f.hom]
      simp [← transitionIso_hom]
    change f.hom.hom.app W ≫
        (𝟙 _ ≫ (transitionIso C J G.obj φ).inv.hom.app (op (obj W.unop))) =
      (𝟙 _ ≫ (transitionIso C J F.obj φ).inv.hom.app (op (obj W.unop))) ≫
        (((C.map φ).toFunctor.sheafPullback A
          (J ⦋0⦌).toGrothendieck (J (degree W.unop)).toGrothendieck).map
          ((stageRestrict C J A ⦋0⦌).map f.hom)).hom.app (op (obj W.unop))
    simpa [stageRestrict, Functor.sheafPushforwardContinuous, ofStage, ofObj, degree, obj]
      using congrArg (fun a ↦ a.hom.app (op (obj W.unop))) h)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Within one stage, reconstruction uses the restriction maps of the vertex pullback. -/
theorem ofDescentPresheaf_map_ofStage (D : FaceDescent C J A) (n : SimplexCategory)
    {X Y : C.obj n} (f : X ⟶ Y) :
    (ofDescentPresheaf C J A D).map ((ofStage C n).map f).op =
      (((C.map (vertexOp n)).toFunctor.sheafPullback A
        (J ⦋0⦌).toGrothendieck (J n).toGrothendieck).obj D.sheaf).obj.map f.op := by
  have h : ofDescentPresheafMap C J A D ((ofStage C n).map (𝟙 Y)) = 𝟙 _ := by
    change (ofDescentPresheaf C J A D).map ((ofStage C n).map (𝟙 Y)).op = _
    erw [Functor.map_id, op_id]
    exact (ofDescentPresheaf C J A D).map_id _
  change ofDescentPresheafMap C J A D ((ofStage C n).map f) = _
  dsimp only [ofDescentPresheafMap, ofStage, ofStageMap, homToPair, homMk, ofObj, degree, obj] at h ⊢
  simp only [Quiver.Hom.unop, Opposite.unop_op, Opposite.op_unop,
    op_comp, op_id, Functor.map_comp, Functor.map_id,
    Category.id_comp, Category.comp_id] at h ⊢
  simpa only [Category.assoc, Category.id_comp] using congrArg
    (fun a ↦ a ≫ (((C.map (vertexOp n)).toFunctor.sheafPullback A
      (J ⦋0⦌).toGrothendieck (J n).toGrothendieck).obj D.sheaf).obj.map f.op) h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Comparison of the degree-zero restriction of `ofDescent D` with `(f_{τ^0_0})⁻¹ F`. -/
def ofDescentComponentZeroIso (D : FaceDescent C J A) :
    (stageRestrict C J A ⦋0⦌).obj (ofDescent C J A D) ≅
      ((C.map (vertexOp ⦋0⦌)).toFunctor.sheafPullback A
        (J ⦋0⦌).toGrothendieck (J ⦋0⦌).toGrothendieck).obj D.sheaf :=
  { hom := ObjectProperty.homMk
      { app := fun V ↦ ((ofStage C ⦋0⦌).sheafPushforwardContinuousObjObjIso A (ofDescent C J A D) V.unop).hom
        naturality V W η := by
          change (ofDescentPresheaf C J A D).map ((ofStage C ⦋0⦌).map η.unop).op ≫
              𝟙 _ = 𝟙 _ ≫ _
          simpa only [Category.comp_id, Category.id_comp, Quiver.Hom.op_unop] using
            ofDescentPresheaf_map_ofStage C J A D ⦋0⦌ η.unop }
    inv := ObjectProperty.homMk
      { app := fun V ↦ ((ofStage C ⦋0⦌).sheafPushforwardContinuousObjObjIso A (ofDescent C J A D) V.unop).inv
        naturality V W η := by
          change _ ≫ 𝟙 _ = 𝟙 _ ≫
            (ofDescentPresheaf C J A D).map ((ofStage C ⦋0⦌).map η.unop).op
          simpa only [Category.comp_id, Category.id_comp, Quiver.Hom.op_unop] using
            (ofDescentPresheaf_map_ofStage C J A D ⦋0⦌ η.unop).symm }
    hom_inv_id := by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext V
      exact ((ofStage C ⦋0⦌).sheafPushforwardContinuousObjObjIso A
        (ofDescent C J A D) V.unop).hom_inv_id
    inv_hom_id := by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext V
      exact ((ofStage C ⦋0⦌).sheafPushforwardContinuousObjObjIso A
        (ofDescent C J A D) V.unop).inv_hom_id }

/-- Identification of `(f_{τ^0_0})⁻¹ F` with `F` via `τ^0_0 = id`. -/
def vertexOpZeroIso (D : FaceDescent C J A) :
    ((C.map (vertexOp ⦋0⦌)).toFunctor.sheafPullback A
      (J ⦋0⦌).toGrothendieck (J ⦋0⦌).toGrothendieck).obj D.sheaf ≅ D.sheaf :=
  (recodeInverseImage C J A SimplexCategory.const_eq_id).app D.sheaf ≪≫
    (inverseImageIdIso C J A ⦋0⦌).app D.sheaf

/-- Commutation with descent isomorphisms is preserved on taking the inverse of a
sheaf isomorphism. -/
theorem FaceDescent.inverse_comm {D E : FaceDescent C J A} (e : D.sheaf ≅ E.sheaf)
    (h : ((C.map (SimplexCategory.δ (1 : Fin 2))).toFunctor.sheafPullback A
        (J ⦋0⦌).toGrothendieck (J ⦋1⦌).toGrothendieck).map e.hom ≫ E.iso.hom =
      D.iso.hom ≫ ((C.map (SimplexCategory.δ (0 : Fin 2))).toFunctor.sheafPullback A
        (J ⦋0⦌).toGrothendieck (J ⦋1⦌).toGrothendieck).map e.hom) :
    ((C.map (SimplexCategory.δ (1 : Fin 2))).toFunctor.sheafPullback A
        (J ⦋0⦌).toGrothendieck (J ⦋1⦌).toGrothendieck).map e.inv ≫ D.iso.hom =
      E.iso.hom ≫ ((C.map (SimplexCategory.δ (0 : Fin 2))).toFunctor.sheafPullback A
        (J ⦋0⦌).toGrothendieck (J ⦋1⦌).toGrothendieck).map e.inv := by
  apply (cancel_mono (((C.map (SimplexCategory.δ (0 : Fin 2))).toFunctor.sheafPullback A
    (J ⦋0⦌).toGrothendieck (J ⦋1⦌).toGrothendieck).map e.hom)).1
  simp only [Category.assoc, ← Functor.map_comp, e.inv_hom_id,
    Functor.map_id, Category.comp_id]
  rw [← h, ← Category.assoc, ← Functor.map_comp, e.inv_hom_id,
    Functor.map_id, Category.id_comp]

/-- The degree-zero comparison commutes with the coface descent isomorphism.
This is the forward compatibility obligation for the counit. -/
theorem cartesianCounitHom_comm (D : FaceDescent C J A) :
    ((C.map (SimplexCategory.δ (1 : Fin 2))).toFunctor.sheafPullback A
        (J ⦋0⦌).toGrothendieck (J ⦋1⦌).toGrothendieck).map
        ((ofDescentComponentZeroIso C J A D).hom ≫ (vertexOpZeroIso C J A D).hom) ≫
        D.iso.hom =
      (toDescent C J A ((ofDescentFunctor C J A).obj D)).iso.hom ≫
        ((C.map (SimplexCategory.δ (0 : Fin 2))).toFunctor.sheafPullback A
          (J ⦋0⦌).toGrothendieck (J ⦋1⦌).toGrothendieck).map
          ((ofDescentComponentZeroIso C J A D).hom ≫ (vertexOpZeroIso C J A D).hom) := by
  sorry

/-- The counit isomorphism of the cartesian / face-descent equivalence, at a pair `D`. -/
def cartesianCounitApp (D : FaceDescent C J A) :
    (toDescentFunctor C J A).obj ((ofDescentFunctor C J A).obj D) ≅ D :=
  { hom :=
      FaceDescent.homMk
        ((ofDescentComponentZeroIso C J A D).hom ≫ (vertexOpZeroIso C J A D).hom)
        (cartesianCounitHom_comm C J A D)
    inv :=
      FaceDescent.homMk
        ((vertexOpZeroIso C J A D).inv ≫ (ofDescentComponentZeroIso C J A D).inv)
        (FaceDescent.inverse_comm C J A
          (D := (toDescentFunctor C J A).obj ((ofDescentFunctor C J A).obj D))
          (E := D)
          (ofDescentComponentZeroIso C J A D ≪≫ vertexOpZeroIso C J A D)
          (cartesianCounitHom_comm C J A D))
    hom_inv_id := by
      apply FaceDescent.Hom.ext_hom
      change ((ofDescentComponentZeroIso C J A D).hom ≫ (vertexOpZeroIso C J A D).hom) ≫
        ((vertexOpZeroIso C J A D).inv ≫ (ofDescentComponentZeroIso C J A D).inv) = 𝟙 _
      simp [Category.assoc]
    inv_hom_id := by
      apply FaceDescent.Hom.ext_hom
      change ((vertexOpZeroIso C J A D).inv ≫ (ofDescentComponentZeroIso C J A D).inv) ≫
        ((ofDescentComponentZeroIso C J A D).hom ≫ (vertexOpZeroIso C J A D).hom) = 𝟙 _
      simp [Category.assoc] }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The counit natural isomorphism `ofDescentFunctor ⋙ toDescentFunctor ≅ 𝟭`. -/
def cartesianCounitIso :
    ofDescentFunctor C J A ⋙ toDescentFunctor C J A ≅ 𝟭 (FaceDescent C J A) :=
  NatIso.ofComponents (fun D ↦ cartesianCounitApp C J A D) (by
    intro D E α
    apply FaceDescent.Hom.ext_hom
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    change (((C.map (vertexOp ⦋0⦌)).toFunctor.sheafPullback A
      (J ⦋0⦌).toGrothendieck (J ⦋0⦌).toGrothendieck).map α.hom).hom.app V ≫
        (𝟙 _ ≫ (vertexOpZeroIso C J A E).hom.hom.app V) =
      (𝟙 _ ≫ (vertexOpZeroIso C J A D).hom.hom.app V) ≫ α.hom.hom.app V
    let e :
        (C.map (vertexOp ⦋0⦌)).toFunctor.sheafPullback A
          (J ⦋0⦌).toGrothendieck (J ⦋0⦌).toGrothendieck ≅
          𝟭 (Sheaf (J ⦋0⦌).toGrothendieck A) :=
      recodeInverseImage C J A SimplexCategory.const_eq_id ≪≫ inverseImageIdIso C J A ⦋0⦌
    have he (P : FaceDescent C J A) :
        e.hom.app P.sheaf = (vertexOpZeroIso C J A P).hom := by rfl
    erw [← he D, ← he E]
    simpa only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      Functor.id_map, Category.id_comp] using
        congrArg (fun a ↦ a.hom.app V) (e.hom.naturality α.hom))

/-- Cartesian sheaves on `C_total` with coefficients in `A` are equivalent to face-descent
pairs `(F, α)`. -/
def cartesianEquivalence : Cartesian C J A ≌ FaceDescent C J A :=
  Equivalence.mk (toDescentFunctor C J A) (ofDescentFunctor C J A)
    (cartesianUnitIso C J A) (cartesianCounitIso C J A)

/-- The forward functor of `cartesianEquivalence` extracts the pair `(F_0, α)`. -/
theorem cartesianEquivalence_functor :
    (cartesianEquivalence C J A).functor = toDescentFunctor C J A :=
  rfl

/-- The inverse functor of `cartesianEquivalence` assembles a cartesian sheaf from a pair
`(F, α)`. -/
theorem cartesianEquivalence_inverse :
    (cartesianEquivalence C J A).inverse = ofDescentFunctor C J A :=
  rfl

end CategoryTheory.SimplicialSites.Sheaf
