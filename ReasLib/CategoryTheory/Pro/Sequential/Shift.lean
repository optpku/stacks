module

public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Pro.Sequential.Functoriality
public import ReasLib.CategoryTheory.Pro.Sequential.Realization
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Shift and natural-transformation representatives of sequential pro-morphisms

@stack 0G2W

This leaf supplies canonical monotone representatives associated to maps of sequential inverse
systems.  The public API uses `Pro.SequentialHom` directly; it does not retain the former
chapter-local representative spelling.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v uB vB

namespace CategoryTheory

namespace Pro.SequentialHom

variable {A : Type u} [Category.{v} A] {X Y : SequentialInverseSystem A}

/-- Build a sequential pro-morphism representative from a natural transformation out of the
source inverse system shifted by `c`. -/
def ofShiftNatTrans (c : ℕ) (α : X.shift c ⟶ Y) :
    Pro.SequentialHom X Y where
  reindex :=
    { toFun := fun n ↦ c + n
      monotone' := fun _ _ h ↦ Nat.add_le_add_left h c }
  hom := α

/-- The reindexing of `ofShiftNatTrans c α` sends `n` to `c + n`. -/
@[simp]
theorem ofShiftNatTrans_reindex_apply (c : ℕ) (α : X.shift c ⟶ Y) (n : ℕ) :
    (ofShiftNatTrans c α).reindex n = c + n := by
  rfl

/-- The level map of `ofShiftNatTrans c α` is the corresponding component of `α`. -/
@[simp]
theorem ofShiftNatTrans_hom_app (c : ℕ) (α : X.shift c ⟶ Y) (n : ℕᵒᵖ) :
    (ofShiftNatTrans c α).hom.app n = α.app n := by
  rfl

/-- The level maps of `ofShiftNatTrans c α` satisfy the naturality square of `α`. -/
@[reassoc]
theorem ofShiftNatTrans_naturality (c : ℕ) (α : X.shift c ⟶ Y)
    {i j : ℕᵒᵖ} (f : i ⟶ j) :
    ((ofShiftNatTrans c α).reindex.toFunctor.op ⋙ X).map f ≫
        (ofShiftNatTrans c α).hom.app j =
      (ofShiftNatTrans c α).hom.app i ≫ Y.map f := by
  exact α.naturality f

/-- The sequential representative induced by a natural transformation of inverse systems. -/
def ofNatTrans (α : X ⟶ Y) : Pro.SequentialHom X Y where
  reindex := OrderHom.id
  hom := α

/-- The reindexing of a natural-transformation representative is the identity. -/
@[simp]
theorem ofNatTrans_reindex (α : X ⟶ Y) :
    (ofNatTrans α).reindex = OrderHom.id := by
  rfl

/-- The level map of a natural-transformation representative is the original component. -/
theorem ofNatTrans_hom_app (α : X ⟶ Y) (n : ℕᵒᵖ) :
    (ofNatTrans α).hom.app n = α.app n := by
  rfl

/-- The sequential representative of the identity natural transformation is the identity
representative. -/
@[simp]
theorem ofNatTrans_id (X : SequentialInverseSystem A) :
    ofNatTrans (𝟙 X) = id X := by
  rfl

/-- Sequential representatives of natural transformations respect composition. -/
@[simp]
theorem comp_ofNatTrans {Z : SequentialInverseSystem A} (α : X ⟶ Y) (β : Y ⟶ Z) :
    comp (ofNatTrans α) (ofNatTrans β) = ofNatTrans (α ≫ β) := by
  rfl

open Limits Functor in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The pro-morphism represented by a natural transformation is the image of that natural
transformation under the canonical sequential presentation functor. -/
@[simp]
theorem toHom_ofNatTrans (α : X ⟶ Y) :
    (ofNatTrans α).toHom = (Pro.lim (C := A) ℕᵒᵖ).map α := by
  -- Use the same smallification and comparison isomorphisms as `Pro.limHomEquiv`.
  let e : ℕᵒᵖ ≌ ShrinkHoms.{v} (Shrink.{v} ℕᵒᵖ) :=
    (Shrink.equivalence.{v} ℕᵒᵖ).trans (ShrinkHoms.equivalence.{v} (Shrink.{v} ℕᵒᵖ))
  letI : IsCofiltered (ShrinkHoms.{v} (Shrink.{v} ℕᵒᵖ)) := IsCofiltered.of_equivalence e
  let qF : colimit ((e.inverse ⋙ X).op ⋙ yoneda) ≅ colimit (X.op ⋙ yoneda) :=
    (HasColimit.isoOfEquivalence e.op (e.op.funInvIdAssoc (X.op ⋙ yoneda))).symm
  let q := HasLimit.isoOfEquivalence e.op.op
    ((e.op.op.funInvIdAssoc (Y.op.op ⋙ colimit ((e.inverse ⋙ X).op ⋙ yoneda))) ≪≫
      isoWhiskerLeft Y.op.op qF)
  let β : (e.inverse ⋙ Y).op ⟶ (e.inverse ⋙ X).op :=
    NatTrans.op (Functor.whiskerLeft e.inverse α)
  -- Naturality identifies the ind realization with the map on Yoneda colimits.
  have hmap : Ind.limInclusionMap ((Ind.lim _).map β) =
      colim.map (Functor.whiskerRight β yoneda) := by
    change (Ind.limCompInclusion.app _).inv ≫
      (Ind.lim _ ⋙ Ind.inclusion _).map β ≫ (Ind.limCompInclusion.app _).hom = _
    have h := congrArg
      (fun f => (Ind.limCompInclusion.app ((e.inverse ⋙ Y).op)).inv ≫ f)
      ((Ind.limCompInclusion (C := Aᵒᵖ)).hom.naturality β)
    simpa only [← Iso.app_hom, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      Functor.comp_map, whiskeringRight_obj_map] using h
  -- Reindexing the colimit sends each smallified injection to its original stage.
  have hq (k : (ShrinkHoms.{v} (Shrink.{v} ℕᵒᵖ))ᵒᵖ) :
      colimit.ι ((e.inverse ⋙ X).op ⋙ yoneda) k ≫ qF.hom =
        colimit.ι (X.op ⋙ yoneda) (e.op.inverse.obj k) := by
    change colimit.ι (e.op.inverse ⋙ (X.op ⋙ yoneda)) k ≫
      (HasColimit.isoOfEquivalence e.op (e.op.funInvIdAssoc (X.op ⋙ yoneda))).inv = _
    rw [HasColimit.ι_isoOfEquivalence_inv]
    simp only [Equivalence.funInvIdAssoc_hom_app, Functor.comp_map, ← Category.assoc,
      ← Functor.map_comp]
    erw [Equivalence.inverse_counitInv_comp]
    simp
  apply (Pro.limHomEquiv X Y).injective
  unfold Pro.SequentialHom.toHom
  rw [Equiv.apply_symm_apply]
  apply Types.limit_ext
  intro n
  change limit.π (Y.op.op ⋙ colimit (X.op ⋙ yoneda)) n (Types.Limit.mk _ _ _) = _
  rw [Types.Limit.π_mk]
  change (colimit.ι (X.op ⋙ yoneda) (op n.unop.unop)).app
      (op (op (Y.obj n.unop.unop))) (α.app n.unop.unop).op =
    limit.π (Y.op.op ⋙ colimit (X.op ⋙ yoneda)) n
      (q.inv (Ind.limHomEquiv ((e.inverse ⋙ Y).op) ((e.inverse ⋙ X).op)
      ((Ind.lim _).map β)))
  rw [← ConcreteCategory.comp_apply, HasLimit.isoOfEquivalence_inv_π]
  simp only [Iso.trans_hom, Equivalence.funInvIdAssoc_hom_app, isoWhiskerLeft_hom,
    ConcreteCategory.comp_apply, NatTrans.comp_app, Functor.whiskerLeft_app]
  change (colimit.ι (X.op ⋙ yoneda) (op n.unop.unop)).app
      (op (op (Y.obj n.unop.unop))) (α.app n.unop.unop).op =
    (qF.hom.app (op (op (Y.obj n.unop.unop))))
      ((colimit ((e.inverse ⋙ X).op ⋙ yoneda)).map
        (Y.map (e.unitInv.app n.unop.unop)).op.op
        (limit.π ((e.inverse ⋙ Y).op.op ⋙ colimit ((e.inverse ⋙ X).op ⋙ yoneda))
          (op (op (e.functor.obj n.unop.unop)))
          (Ind.limHomEquiv ((e.inverse ⋙ Y).op) ((e.inverse ⋙ X).op)
            ((Ind.lim _).map β))))
  -- Compute the ind Hom formula directly from the proved mathlib Yoneda formula.
  have hπ := colimitYonedaHomEquiv_π_apply ((e.inverse ⋙ Y).op)
    (colimit ((e.inverse ⋙ X).op ⋙ yoneda))
    (Ind.limInclusionMap ((Ind.lim _).map β)) (op (op (e.functor.obj n.unop.unop)))
  change limit.π ((e.inverse ⋙ Y).op.op ⋙ colimit ((e.inverse ⋙ X).op ⋙ yoneda))
    (op (op (e.functor.obj n.unop.unop)))
    (Ind.limHomEquiv ((e.inverse ⋙ Y).op) ((e.inverse ⋙ X).op) ((Ind.lim _).map β)) = _ at hπ
  rw [hπ, hmap]
  let j := n.unop.unop
  let k := e.functor.obj j
  have hc := congrArg
    (fun t => t.app (op (op (Y.obj (e.inverse.obj k)))) (𝟙 (op (Y.obj (e.inverse.obj k)))))
    (colimit.ι_map (Functor.whiskerRight β yoneda) (op k))
  simp only [β, NatTrans.comp_app, ConcreteCategory.comp_apply, whiskerRight_app,
    yoneda_map_app, NatTrans.op_app, whiskerLeft_app, TypeCat.ofHom_apply, Category.id_comp] at hc
  erw [hc]
  have hn := ConcreteCategory.congr_hom
    (qF.hom.naturality (Y.map (e.unitInv.app j)).op.op)
    ((colimit.ι ((e.inverse ⋙ X).op ⋙ yoneda) (op k)).app
      (op (op (Y.obj (e.inverse.obj k)))) (α.app (e.inverse.obj k)).op)
  simp only [ConcreteCategory.comp_apply] at hn
  erw [hn]
  have hqi := congrArg
    (fun t => t.app (op (op (Y.obj (e.inverse.obj k)))) (α.app (e.inverse.obj k)).op)
    (hq (op k))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hqi
  erw [hqi]
  have hnat := ConcreteCategory.congr_hom
    ((colimit.ι (X.op ⋙ yoneda) (op (e.inverse.obj k))).naturality
      (Y.map (e.unitInv.app j)).op.op)
    (α.app (e.inverse.obj k)).op
  simp only [ConcreteCategory.comp_apply] at hnat
  erw [← hnat]
  have hw := congrArg
    (fun t => t.app (op (op (Y.obj j))) (α.app j).op)
    (colimit.w (X.op ⋙ yoneda) (e.unitInv.app j).op)
  simpa only [Functor.comp_map, Functor.op_map, NatTrans.comp_app,
    ConcreteCategory.comp_apply, yoneda_map_app, yoneda_obj_map, TypeCat.ofHom_apply,
    Functor.comp_obj, Functor.op_obj, Functor.id_obj, Quiver.Hom.unop_op,
    ← CategoryTheory.op_comp, α.naturality] using hw.symm

/-- Postcomposing the representative of a natural transformation is the representative of its
whiskering on the right. -/
@[simp, stacks 0G2W "functorial natural-transformation representative"]
theorem map_ofNatTrans {B : Type uB} [Category.{vB} B] (α : X ⟶ Y) (F : A ⥤ B) :
    (ofNatTrans α).map F = ofNatTrans (Functor.whiskerRight α F) := by
  rfl

/-- Realizing a stagewise image of a natural-transformation representative gives the morphism
induced by the whiskered natural transformation between the corresponding pro-objects. -/
@[simp, stacks 0G2W "functorial natural-transformation realization"]
theorem toHom_map_ofNatTrans {B : Type uB} [Category.{vB} B]
    (α : X ⟶ Y) (F : A ⥤ B) :
    ((ofNatTrans α).map F).toHom =
      (Pro.lim (C := B) ℕᵒᵖ).map (Functor.whiskerRight α F) := by
  rw [map_ofNatTrans, toHom_ofNatTrans]

/-- Convert a natural transformation indexed by `OrderDual ℕ` into the canonical sequential
inverse-system presentation. -/
def ofOrderDualNatTrans {X Y : OrderDual ℕ ⥤ A} (α : X ⟶ Y) :
    Pro.SequentialHom
      ((orderDualEquivalence ℕ).inverse ⋙ X)
      ((orderDualEquivalence ℕ).inverse ⋙ Y) :=
  ofNatTrans (Functor.whiskerLeft (orderDualEquivalence ℕ).inverse α)

/-- The level map of an order-dual natural-transformation representative is induced by
whiskering the original transformation along the canonical equivalence. -/
theorem ofOrderDualNatTrans_hom_app {X Y : OrderDual ℕ ⥤ A} (α : X ⟶ Y) (n : ℕᵒᵖ) :
    (ofOrderDualNatTrans α).hom.app n =
      (Functor.whiskerLeft (orderDualEquivalence ℕ).inverse α).app n := by
  rfl

end Pro.SequentialHom

end CategoryTheory
