module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Pseudofunctor.Construction.Action

/-!
# Pointwise composition comparison of the explicit pseudo-pullback pseudofunctor

Component formulas for the composition comparison and its inverse.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open BasedFunctor
open Functor.IsHomLift
open CategoricalPullback
open scoped Bicategory

universe u v w vB

namespace CategoryTheory

namespace BasedCategory

variable {C : Type u} [Category.{v} C]

namespace PseudoPullback

noncomputable section

/-- The forward component of the bundled composition comparison is the bridge transport followed
by the explicit composition component. -/
@[simp]
theorem pseudofunctor.mapComp.hom.app
    {R S T : Bicategory.Cospan (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
    (ψ : R ⟶ S) (φ : S ⟶ T) (P : (PseudoPullback R.fst R.snd).obj) :
    ((pseudofunctor C).mapComp ψ φ).hom.toNatTrans.app P =
      (eqToIso (congrArg
        (fun theta : BasedCospanTransform R.fst R.snd T.fst T.snd =>
          _root_.CategoryTheory.BasedCategory.PseudoPullback.map theta)
        (Bicategory.Cospan.Hom.toBasedTransform.comp ψ φ))).hom.toNatTrans.app P ≫
        (mapComp.component
          (Bicategory.Cospan.Hom.toBasedTransform ψ)
          (Bicategory.Cospan.Hom.toBasedTransform φ) P).hom := by
  rfl

/-- The inverse component of the bundled composition comparison is the inverse explicit component
followed by the inverse bridge transport. -/
@[simp]
theorem pseudofunctor.mapComp.inv.app
    {R S T : Bicategory.Cospan (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
    (ψ : R ⟶ S) (φ : S ⟶ T) (P : (PseudoPullback R.fst R.snd).obj) :
    ((pseudofunctor C).mapComp ψ φ).inv.toNatTrans.app P =
      (mapComp.component
        (Bicategory.Cospan.Hom.toBasedTransform ψ)
        (Bicategory.Cospan.Hom.toBasedTransform φ) P).inv ≫
        (eqToIso (congrArg
          (fun theta : BasedCospanTransform R.fst R.snd T.fst T.snd =>
            _root_.CategoryTheory.BasedCategory.PseudoPullback.map theta)
          (Bicategory.Cospan.Hom.toBasedTransform.comp ψ φ))).inv.toNatTrans.app P := by
  rfl

/-- The base component of the forward bundled composition comparison is the identity. -/
@[simp]
theorem pseudofunctor.mapComp.hom.app.base
    {R S T : Bicategory.Cospan (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
    (ψ : R ⟶ S) (φ : S ⟶ T) (P : (PseudoPullback R.fst R.snd).obj) :
    baseMap (((pseudofunctor C).mapComp ψ φ).hom.toNatTrans.app P) =
      𝟙 (baseObj (((pseudofunctor C).map ψ ⋙ (pseudofunctor C).map φ).obj P)) := by
  rw [pseudofunctor.mapComp.hom.app]
  let h := congrArg
    _root_.CategoryTheory.BasedCategory.PseudoPullback.map
    (Bicategory.Cospan.Hom.toBasedTransform.comp ψ φ)
  let E :
      (PseudoPullback R.fst R.snd ⟶ PseudoPullback T.fst T.snd) ⥤ C :=
    { obj := fun K => baseObj (K.obj P)
      map := fun η => baseMap (η.toNatTrans.app P)
      map_id := by intro K; rfl
      map_comp := by intros; rfl }
  change E.map (eqToHom h) ≫ 𝟙 _ = _
  refine (Category.comp_id _).trans ?_
  refine (eqToHom_map E h).trans ?_
  exact eqToHom_refl _ _

/-- The first component of the forward bundled composition comparison is the identity. -/
@[simp]
theorem pseudofunctor.mapComp.hom.app.fst
    {R S T : Bicategory.Cospan (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
    (ψ : R ⟶ S) (φ : S ⟶ T) (P : (PseudoPullback R.fst R.snd).obj) :
    fstMap (((pseudofunctor C).mapComp ψ φ).hom.toNatTrans.app P) =
      𝟙 (fstObj (((pseudofunctor C).map ψ ⋙ (pseudofunctor C).map φ).obj P)) := by
  rw [pseudofunctor.mapComp.hom.app]
  let h := congrArg
    _root_.CategoryTheory.BasedCategory.PseudoPullback.map
    (Bicategory.Cospan.Hom.toBasedTransform.comp ψ φ)
  let E :
      (PseudoPullback R.fst R.snd ⟶ PseudoPullback T.fst T.snd) ⥤ T.left.obj :=
    { obj := fun K => fstObj (K.obj P)
      map := fun η => fstMap (η.toNatTrans.app P)
      map_id := by intro K; rfl
      map_comp := by intros; rfl }
  change E.map (eqToHom h) ≫ 𝟙 _ = _
  refine (Category.comp_id _).trans ?_
  refine (eqToHom_map E h).trans ?_
  exact eqToHom_refl _ _

/-- The second component of the forward bundled composition comparison is the identity. -/
@[simp]
theorem pseudofunctor.mapComp.hom.app.snd
    {R S T : Bicategory.Cospan (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
    (ψ : R ⟶ S) (φ : S ⟶ T) (P : (PseudoPullback R.fst R.snd).obj) :
    sndMap (((pseudofunctor C).mapComp ψ φ).hom.toNatTrans.app P) =
      𝟙 (sndObj (((pseudofunctor C).map ψ ⋙ (pseudofunctor C).map φ).obj P)) := by
  rw [pseudofunctor.mapComp.hom.app]
  let h := congrArg
    _root_.CategoryTheory.BasedCategory.PseudoPullback.map
    (Bicategory.Cospan.Hom.toBasedTransform.comp ψ φ)
  let E :
      (PseudoPullback R.fst R.snd ⟶ PseudoPullback T.fst T.snd) ⥤ T.right.obj :=
    { obj := fun K => sndObj (K.obj P)
      map := fun η => sndMap (η.toNatTrans.app P)
      map_id := by intro K; rfl
      map_comp := by intros; rfl }
  change E.map (eqToHom h) ≫ 𝟙 _ = _
  refine (Category.comp_id _).trans ?_
  refine (eqToHom_map E h).trans ?_
  exact eqToHom_refl _ _

/-- The base component of the inverse bundled composition comparison is the identity. -/
@[simp]
theorem pseudofunctor.mapComp.inv.app.base
    {R S T : Bicategory.Cospan (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
    (ψ : R ⟶ S) (φ : S ⟶ T) (P : (PseudoPullback R.fst R.snd).obj) :
    baseMap (((pseudofunctor C).mapComp ψ φ).inv.toNatTrans.app P) =
      𝟙 (baseObj (((pseudofunctor C).map ψ ⋙ (pseudofunctor C).map φ).obj P)) := by
  rw [pseudofunctor.mapComp.inv.app]
  let h := congrArg
    _root_.CategoryTheory.BasedCategory.PseudoPullback.map
    (Bicategory.Cospan.Hom.toBasedTransform.comp ψ φ)
  let E :
      (PseudoPullback R.fst R.snd ⟶ PseudoPullback T.fst T.snd) ⥤ C :=
    { obj := fun K => baseObj (K.obj P)
      map := fun η => baseMap (η.toNatTrans.app P)
      map_id := by intro K; rfl
      map_comp := by intros; rfl }
  change 𝟙 _ ≫ E.map (eqToHom h.symm) = _
  refine (Category.id_comp _).trans ?_
  refine (eqToHom_map E h.symm).trans ?_
  exact eqToHom_refl _ _

/-- The first component of the inverse bundled composition comparison is the identity. -/
@[simp]
theorem pseudofunctor.mapComp.inv.app.fst
    {R S T : Bicategory.Cospan (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
    (ψ : R ⟶ S) (φ : S ⟶ T) (P : (PseudoPullback R.fst R.snd).obj) :
    fstMap (((pseudofunctor C).mapComp ψ φ).inv.toNatTrans.app P) =
      𝟙 (fstObj (((pseudofunctor C).map ψ ⋙ (pseudofunctor C).map φ).obj P)) := by
  rw [pseudofunctor.mapComp.inv.app]
  let h := congrArg
    _root_.CategoryTheory.BasedCategory.PseudoPullback.map
    (Bicategory.Cospan.Hom.toBasedTransform.comp ψ φ)
  let E :
      (PseudoPullback R.fst R.snd ⟶ PseudoPullback T.fst T.snd) ⥤ T.left.obj :=
    { obj := fun K => fstObj (K.obj P)
      map := fun η => fstMap (η.toNatTrans.app P)
      map_id := by intro K; rfl
      map_comp := by intros; rfl }
  change 𝟙 _ ≫ E.map (eqToHom h.symm) = _
  refine (Category.id_comp _).trans ?_
  refine (eqToHom_map E h.symm).trans ?_
  exact eqToHom_refl _ _

/-- The second component of the inverse bundled composition comparison is the identity. -/
@[simp]
theorem pseudofunctor.mapComp.inv.app.snd
    {R S T : Bicategory.Cospan (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
    (ψ : R ⟶ S) (φ : S ⟶ T) (P : (PseudoPullback R.fst R.snd).obj) :
    sndMap (((pseudofunctor C).mapComp ψ φ).inv.toNatTrans.app P) =
      𝟙 (sndObj (((pseudofunctor C).map ψ ⋙ (pseudofunctor C).map φ).obj P)) := by
  rw [pseudofunctor.mapComp.inv.app]
  let h := congrArg
    _root_.CategoryTheory.BasedCategory.PseudoPullback.map
    (Bicategory.Cospan.Hom.toBasedTransform.comp ψ φ)
  let E :
      (PseudoPullback R.fst R.snd ⟶ PseudoPullback T.fst T.snd) ⥤ T.right.obj :=
    { obj := fun K => sndObj (K.obj P)
      map := fun η => sndMap (η.toNatTrans.app P)
      map_id := by intro K; rfl
      map_comp := by intros; rfl }
  change 𝟙 _ ≫ E.map (eqToHom h.symm) = _
  refine (Category.id_comp _).trans ?_
  refine (eqToHom_map E h.symm).trans ?_
  exact eqToHom_refl _ _

/-- Every forward packaged composition-comparison component of the explicit pseudo-pullback
pseudofunctor is vertical over the identity common-base map. -/
theorem pseudofunctor.mapComp.hom.app.isHomLift
    {R S T : Bicategory.Cospan (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
    (ψ : R ⟶ S) (φ : S ⟶ T) (P : (PseudoPullback R.fst R.snd).obj) :
    (PseudoPullback T.fst T.snd).p.IsHomLift
      (𝟙 ((PseudoPullback R.fst R.snd).p.obj P))
      (((pseudofunctor C).mapComp ψ φ).hom.toNatTrans.app P) := by
  infer_instance

/-- Every inverse packaged composition-comparison component of the explicit pseudo-pullback
pseudofunctor is vertical over the identity common-base map. -/
theorem pseudofunctor.mapComp.inv.app.isHomLift
    {R S T : Bicategory.Cospan (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
    (ψ : R ⟶ S) (φ : S ⟶ T) (P : (PseudoPullback R.fst R.snd).obj) :
    (PseudoPullback T.fst T.snd).p.IsHomLift
      (𝟙 ((PseudoPullback R.fst R.snd).p.obj P))
      (((pseudofunctor C).mapComp ψ φ).inv.toNatTrans.app P) := by
  infer_instance

end

end PseudoPullback

end BasedCategory

end CategoryTheory
