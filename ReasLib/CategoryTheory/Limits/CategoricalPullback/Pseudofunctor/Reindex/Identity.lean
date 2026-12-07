module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Pseudofunctor.Reindex.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Identity Comparison for Pointwise Pullback Reindexing

This leaf constructs the objectwise and natural identity comparisons for reindexing pointwise
categorical pullbacks.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback Opposite
open scoped CategoricalPullback CategoryTheory.Bicategory

universe uC vC uD vD uF vF uG vG uH vH

namespace CategoryTheory

namespace Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {u : C ⥤ D}
variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF}}
variable {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vG, uG}}
variable {H : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{vH, uH}}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the source-pseudofunctor identity comparisons with the structural
isomorphism of identity pointwise-pullback reindexing. -/
theorem Pullback.Reindex.mapIdIsoApp.w
    (L : IndexedFunctor u F H) (R : IndexedFunctor u G H)
    (U : C) (P : (L.app U) ⊡ (R.app U)) :
    (L.app U).map
          ((Cat.Hom.toNatIso (F.mapIdOp U)).app P.fst).hom ≫
        P.iso.hom =
      (Pullback.Reindex.functor L R (𝟙 U) |>.obj P).iso.hom ≫
        (R.app U).map
          ((Cat.Hom.toNatIso (G.mapIdOp U)).app P.snd).hom := by
  rw [Pullback.Reindex.functor.obj.iso.hom]
  simp only [Category.assoc]
  change (L.app U).map ((F.mapIdOp U).hom.toNatTrans.app P.fst) ≫ P.iso.hom =
    (L.naturality (𝟙 U)).hom.app P.fst ≫
      (H.map (u.map (𝟙 U)).op.toLoc).toFunctor.map P.iso.hom ≫
      (R.naturality (𝟙 U)).inv.app P.snd ≫
      (R.app U).map ((G.mapIdOp U).hom.toNatTrans.app P.snd)
  apply (cancel_epi ((L.app U).map ((F.mapIdOp U).inv.toNatTrans.app P.fst))).1
  let e := Cat.Hom.toNatIso (H.mapIdOp' (u.obj U) (u.map (𝟙 U)) (u.map_id U))
  calc
    _ = P.iso.hom := by simp [← Functor.map_comp_assoc]
    _ = (e.inv.app ((L.app U).obj P.fst) ≫
          (H.map (u.map (𝟙 U)).op.toLoc).toFunctor.map P.iso.hom) ≫
          (R.naturality (𝟙 U)).inv.app P.snd ≫
          (R.app U).map ((G.mapIdOp U).hom.toNatTrans.app P.snd) := by
      rw [← e.inv.naturality P.iso.hom]
      change P.iso.hom = (P.iso.hom ≫
        (H.mapIdOp' (u.obj U) (u.map (𝟙 U)) (u.map_id U)).inv.toNatTrans.app
          ((R.app U).obj P.snd)) ≫ _ ≫ _
      rw [← R.naturality_id U P.snd]
      simp [Category.assoc, ← Functor.map_comp]
    _ = _ := by
      have hL : (L.app U).map ((F.mapIdOp U).inv.toNatTrans.app P.fst) ≫
          (L.naturality (𝟙 U)).hom.app P.fst =
          e.inv.app ((L.app U).obj P.fst) := L.naturality_id U P.fst
      simpa only [Category.assoc] using congrArg
        (fun k ↦ k ≫ (H.map (u.map (𝟙 U)).op.toLoc).toFunctor.map P.iso.hom ≫
          (R.naturality (𝟙 U)).inv.app P.snd ≫
          (R.app U).map ((G.mapIdOp U).hom.toNatTrans.app P.snd)) hL.symm

/-- The objectwise comparison from identity reindexing to the original pointwise-pullback
object. -/
noncomputable def Pullback.Reindex.mapIdIsoApp
    (L : IndexedFunctor u F H) (R : IndexedFunctor u G H)
    (U : C) (P : (L.app U) ⊡ (R.app U)) :
    (Pullback.Reindex.functor L R (𝟙 U)).obj P ≅ P :=
  CategoricalPullback.mkIso
    ((Cat.Hom.toNatIso (F.mapIdOp U)).app P.fst)
    ((Cat.Hom.toNatIso (G.mapIdOp U)).app P.snd)
    (Pullback.Reindex.mapIdIsoApp.w L R U P)

/-- The first component of the forward objectwise identity comparison is the left
pseudofunctor identity comparison. -/
@[simp]
theorem Pullback.Reindex.mapIdIsoApp.hom.fst
    (L : IndexedFunctor u F H) (R : IndexedFunctor u G H)
    (U : C) (P : (L.app U) ⊡ (R.app U)) :
    (Pullback.Reindex.mapIdIsoApp L R U P).hom.fst =
      (F.mapIdOp U).hom.toNatTrans.app P.fst := rfl

/-- The second component of the forward objectwise identity comparison is the right
pseudofunctor identity comparison. -/
@[simp]
theorem Pullback.Reindex.mapIdIsoApp.hom.snd
    (L : IndexedFunctor u F H) (R : IndexedFunctor u G H)
    (U : C) (P : (L.app U) ⊡ (R.app U)) :
    (Pullback.Reindex.mapIdIsoApp L R U P).hom.snd =
      (G.mapIdOp U).hom.toNatTrans.app P.snd := rfl

/-- The first component of the inverse objectwise identity comparison is the inverse left
pseudofunctor identity comparison. -/
@[simp]
theorem Pullback.Reindex.mapIdIsoApp.inv.fst
    (L : IndexedFunctor u F H) (R : IndexedFunctor u G H)
    (U : C) (P : (L.app U) ⊡ (R.app U)) :
    (Pullback.Reindex.mapIdIsoApp L R U P).inv.fst =
      (F.mapIdOp U).inv.toNatTrans.app P.fst := rfl

/-- The second component of the inverse objectwise identity comparison is the inverse right
pseudofunctor identity comparison. -/
@[simp]
theorem Pullback.Reindex.mapIdIsoApp.inv.snd
    (L : IndexedFunctor u F H) (R : IndexedFunctor u G H)
    (U : C) (P : (L.app U) ⊡ (R.app U)) :
    (Pullback.Reindex.mapIdIsoApp L R U P).inv.snd =
      (G.mapIdOp U).inv.toNatTrans.app P.snd := rfl

/-- The forward objectwise identity comparisons are natural. -/
theorem Pullback.Reindex.mapIdIsoApp.naturality.hom
    (L : IndexedFunctor u F H) (R : IndexedFunctor u G H)
    (U : C) {P Q : (L.app U) ⊡ (R.app U)} (φ : P ⟶ Q) :
    (Pullback.Reindex.functor L R (𝟙 U)).map φ ≫
        (Pullback.Reindex.mapIdIsoApp L R U Q).hom =
      (Pullback.Reindex.mapIdIsoApp L R U P).hom ≫ φ  := by
  apply CategoricalPullback.hom_ext
  · exact (F.mapIdOp U).hom.toNatTrans.naturality φ.fst
  · exact (G.mapIdOp U).hom.toNatTrans.naturality φ.snd

/-- The inverse objectwise identity comparisons are natural. -/
theorem Pullback.Reindex.mapIdIsoApp.naturality.inv
    (L : IndexedFunctor u F H) (R : IndexedFunctor u G H)
    (U : C) {P Q : (L.app U) ⊡ (R.app U)} (φ : P ⟶ Q) :
    φ ≫ (Pullback.Reindex.mapIdIsoApp L R U Q).inv =
      (Pullback.Reindex.mapIdIsoApp L R U P).inv ≫
        (Pullback.Reindex.functor L R (𝟙 U)).map φ  := by
  apply CategoricalPullback.hom_ext
  · exact (F.mapIdOp U).inv.toNatTrans.naturality φ.fst
  · exact (G.mapIdOp U).inv.toNatTrans.naturality φ.snd

/-- Identity pointwise-pullback reindexing is naturally isomorphic to the identity functor. -/
@[stacks 0040 "identity comparison for pointwise categorical pseudo-pullback reindexing"]
noncomputable def Pullback.Reindex.mapIdIso
    (L : IndexedFunctor u F H) (R : IndexedFunctor u G H)
    (U : C) :
    Pullback.Reindex.functor L R (𝟙 U) ≅ 𝟭 ((L.app U) ⊡ (R.app U)) :=
  NatIso.ofComponents
    (Pullback.Reindex.mapIdIsoApp L R U)
    (fun φ ↦ Pullback.Reindex.mapIdIsoApp.naturality.hom L R U φ)

/-- The first component of the forward identity-reindexing comparison is the left
pseudofunctor identity comparison. -/
@[simp]
theorem Pullback.Reindex.mapIdIso.hom.app.fst
    (L : IndexedFunctor u F H) (R : IndexedFunctor u G H)
    (U : C) (P : (L.app U) ⊡ (R.app U)) :
    ((Pullback.Reindex.mapIdIso L R U).hom.app P).fst =
      (F.mapIdOp U).hom.toNatTrans.app P.fst := rfl

/-- The second component of the forward identity-reindexing comparison is the right
pseudofunctor identity comparison. -/
@[simp]
theorem Pullback.Reindex.mapIdIso.hom.app.snd
    (L : IndexedFunctor u F H) (R : IndexedFunctor u G H)
    (U : C) (P : (L.app U) ⊡ (R.app U)) :
    ((Pullback.Reindex.mapIdIso L R U).hom.app P).snd =
      (G.mapIdOp U).hom.toNatTrans.app P.snd := rfl

/-- The first component of the inverse identity-reindexing comparison is the inverse left
pseudofunctor identity comparison. -/
@[simp]
theorem Pullback.Reindex.mapIdIso.inv.app.fst
    (L : IndexedFunctor u F H) (R : IndexedFunctor u G H)
    (U : C) (P : (L.app U) ⊡ (R.app U)) :
    ((Pullback.Reindex.mapIdIso L R U).inv.app P).fst =
      (F.mapIdOp U).inv.toNatTrans.app P.fst := rfl

/-- The second component of the inverse identity-reindexing comparison is the inverse right
pseudofunctor identity comparison. -/
@[simp]
theorem Pullback.Reindex.mapIdIso.inv.app.snd
    (L : IndexedFunctor u F H) (R : IndexedFunctor u G H)
    (U : C) (P : (L.app U) ⊡ (R.app U)) :
    ((Pullback.Reindex.mapIdIso L R U).inv.app P).snd =
      (G.mapIdOp U).inv.toNatTrans.app P.snd := rfl

end Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

end CategoryTheory
