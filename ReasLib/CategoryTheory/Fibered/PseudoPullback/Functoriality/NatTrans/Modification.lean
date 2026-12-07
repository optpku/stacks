module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Comparison
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Map.Projection
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Cospan.Basic.Modification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Modification action on explicit pseudo-pullbacks

This leaf owns the `2`-cell action sending a modification of based cospan transformations to the
corresponding based natural transformation between explicit pseudo-pullback maps, including its
projection and vertical-composition formulas.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open BasedFunctor
open BasedNatIso
open Functor.IsHomLift
open Functor.Fiber
open CategoricalPullback
open scoped CategoricalPullback
open scoped Bicategory BasedFunctor

universe u v
universe uX₁ vX₁ uY₁ vY₁ uS₁ vS₁
universe uX₂ vX₂ uY₂ vY₂ uS₂ vS₂

namespace CategoryTheory

open Bicategory

namespace BasedCategory

variable {C : Type u} [Category.{v} C]

namespace PseudoPullback

noncomputable section

variable {X₁ : BasedCategory.{vX₁, uX₁} C}
variable {Y₁ : BasedCategory.{vY₁, uY₁} C}
variable {S₁ : BasedCategory.{vS₁, uS₁} C}
variable {X₂ : BasedCategory.{vX₂, uX₂} C}
variable {Y₂ : BasedCategory.{vY₂, uY₂} C}
variable {S₂ : BasedCategory.{vS₂, uS₂} C}
variable {F₁ : X₁ ⥤ᵇ S₁} {G₁ : Y₁ ⥤ᵇ S₁}
variable {F₂ : X₂ ⥤ᵇ S₂} {G₂ : Y₂ ⥤ᵇ S₂}

/-- The left component of a cospan modification is vertical over the common base object of a
pseudo-pullback object. -/
theorem map₂.component.fst.isHomLift
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ)
    (P : (PseudoPullback F₁ G₁).obj) :
    X₂.p.IsHomLift (𝟙 (baseObj P))
      (Γ.left.toNatTrans.app (fstObj P)) := by
  rw [← (fiberObj P).fst.2]
  exact Γ.left.isHomLift' (fstObj P)

/-- The right component of a cospan modification is vertical over the common base object of a
pseudo-pullback object. -/
theorem map₂.component.snd.isHomLift
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ)
    (P : (PseudoPullback F₁ G₁).obj) :
    Y₂.p.IsHomLift (𝟙 (baseObj P))
      (Γ.right.toNatTrans.app (sndObj P)) := by
  rw [← (fiberObj P).snd.2]
  exact Γ.right.isHomLift' (sndObj P)

/-- The endpoint components of a modification between cospan transformations commute with the
two mapped pseudo-pullback comparisons. -/
theorem map₂.component.comm
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ)
    (P : (PseudoPullback F₁ G₁).obj) :
    CommSq
      (F₂.toFunctor.map
        (Γ.left.toNatTrans.app (fstObj P)))
      (comparison ((map ψ).obj P))
      (comparison ((map φ).obj P))
      (G₂.toFunctor.map
        (Γ.right.toNatTrans.app (sndObj P))) := sorry

/-- The component at a pseudo-pullback object of the `2`-morphism induced by a modification of
cospans. Its base map is the identity and its two component arrows are the corresponding
modification components. -/
def map₂.component
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ)
    (P : (PseudoPullback F₁ G₁).obj) :
    (map ψ).obj P ⟶ (map φ).obj P :=
  PseudoPullback.Hom.mk (𝟙 (baseObj P))
    (Γ.left.toNatTrans.app (fstObj P))
    (map₂.component.fst.isHomLift Γ P)
    (Γ.right.toNatTrans.app (sndObj P))
    (map₂.component.snd.isHomLift Γ P) (map₂.component.comm Γ P)

/-- The explicit pseudo-pullback components induced by a cospan modification are natural in
pseudo-pullback morphisms. -/
theorem map₂.component.naturality
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ)
    {P Q : (PseudoPullback F₁ G₁).obj} (χ : P ⟶ Q) :
    (map ψ).map χ ≫ map₂.component Γ Q =
      map₂.component Γ P ≫ (map φ).map χ := by
  apply PseudoPullback.hom_ext
  · change ψ.left.map (fstMap χ) ≫ Γ.left.toNatTrans.app (fstObj Q) =
      Γ.left.toNatTrans.app (fstObj P) ≫ φ.left.map (fstMap χ)
    exact Γ.left.toNatTrans.naturality (fstMap χ)
  · change ψ.right.map (sndMap χ) ≫ Γ.right.toNatTrans.app (sndObj Q) =
      Γ.right.toNatTrans.app (sndObj P) ≫ φ.right.map (sndMap χ)
    exact Γ.right.toNatTrans.naturality (sndMap χ)

/-- The natural transformation between explicit pseudo-pullback maps induced by a modification
of cospans. -/
def map₂.natTrans
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ) :
    (map ψ).toFunctor ⟶ (map φ).toFunctor where
  app := map₂.component Γ
  naturality := fun {_ _} χ ↦ map₂.component.naturality Γ χ

/-- Every component of the natural transformation induced by a cospan modification is vertical
over the unchanged common base. -/
theorem map₂.component.isHomLift
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ)
    (P : (PseudoPullback F₁ G₁).obj) :
    (PseudoPullback F₂ G₂).p.IsHomLift
      (𝟙 ((PseudoPullback F₁ G₁).p.obj P)) (map₂.component Γ P) := by
  change (PseudoPullback F₂ G₂).p.IsHomLift
    ((PseudoPullback F₂ G₂).p.map (map₂.component Γ P)) (map₂.component Γ P)
  infer_instance

/-- A modification between cospan transformations induces a based natural transformation
between the corresponding explicit pseudo-pullback maps. -/
@[stacks 0040 "modification action on maps of explicit pseudo-pullbacks"]
def map₂
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ) :
    map ψ ⟶ map φ where
  toNatTrans := map₂.natTrans Γ
  isHomLift' := map₂.component.isHomLift Γ

/-- The underlying natural transformation of `map₂ Γ` is its explicit componentwise
construction. -/
@[simp]
theorem map₂.toNatTrans
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ) :
    (map₂ Γ).toNatTrans = map₂.natTrans Γ := by rfl

/-- The component of the induced based natural transformation is the explicit
cospan-modification component. -/
@[simp]
theorem map₂.app
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ)
    (P : (PseudoPullback F₁ G₁).obj) :
    (map₂ Γ).toNatTrans.app P = map₂.component Γ P := by rfl

/-- The base component of the induced pseudo-pullback `2`-morphism is the identity. -/
@[simp]
theorem map₂.base
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ)
    (P : (PseudoPullback F₁ G₁).obj) :
    baseMap ((map₂ Γ).toNatTrans.app P) =
      𝟙 (baseObj P) := by
  rfl

/-- The first component of the induced pseudo-pullback `2`-morphism is the left component of the
cospan modification. -/
@[simp]
theorem map₂.fst
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ)
    (P : (PseudoPullback F₁ G₁).obj) :
    fstMap ((map₂ Γ).toNatTrans.app P) =
      Γ.left.toNatTrans.app (fstObj P) := by
  rfl

/-- The second component of the induced pseudo-pullback `2`-morphism is the right component of
the cospan modification. -/
@[simp]
theorem map₂.snd
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ)
    (P : (PseudoPullback F₁ G₁).obj) :
    sndMap ((map₂ Γ).toNatTrans.app P) =
      Γ.right.toNatTrans.app (sndObj P) := by
  rfl

/-- Naturality of the induced `2`-morphism, exposed at the explicit pseudo-pullback owner. -/
@[reassoc]
theorem map₂.naturality
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ)
    {P Q : (PseudoPullback F₁ G₁).obj} (χ : P ⟶ Q) :
    (map ψ).map χ ≫ (map₂ Γ).toNatTrans.app Q =
      (map₂ Γ).toNatTrans.app P ≫ (map φ).map χ := by
  simpa only [map₂.app] using map₂.component.naturality Γ χ

/-- The first projection comparison is `2`-natural in modifications of cospan
transformations. -/
theorem map₂.fstCommutes
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ) :
    BasedCategory.whiskerRight (map₂ Γ)
        (CategoryTheory.BasedCategory.PseudoPullback.fst F₂ G₂) ≫
        (map.fstIso φ).hom =
      (map.fstIso ψ).hom ≫
        BasedCategory.whiskerLeft (CategoryTheory.BasedCategory.PseudoPullback.fst F₁ G₁)
          Γ.left := by
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext P
  have hψ := map.obj.fst ψ P
  have hφ := map.obj.fst φ P
  have hψ' : (map ψ ⋙ CategoryTheory.BasedCategory.PseudoPullback.fst F₂ G₂).obj P =
      ψ.left.obj (fstObj P) := by simpa using hψ
  have hφ' : (map φ ⋙ CategoryTheory.BasedCategory.PseudoPullback.fst F₂ G₂).obj P =
      φ.left.obj (fstObj P) := by simpa using hφ
  cases hψ
  cases hφ
  cases hψ'
  cases hφ'
  change fstMap ((map₂ Γ).toNatTrans.app P) ≫
      (map.fstIso φ).hom.toNatTrans.app P =
    (map.fstIso ψ).hom.toNatTrans.app P ≫ Γ.left.toNatTrans.app (fstObj P)
  rw [map₂.fst, map.fstIso.hom.app, map.fstIso.hom.app]
  change Γ.left.toNatTrans.app (fstObj P) ≫ 𝟙 (φ.left.obj (fstObj P)) =
    𝟙 (ψ.left.obj (fstObj P)) ≫ Γ.left.toNatTrans.app (fstObj P)
  simp

/-- The second projection comparison is `2`-natural in modifications of cospan
transformations. -/
theorem map₂.sndCommutes
    {ψ φ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ) :
    BasedCategory.whiskerRight (map₂ Γ)
        (CategoryTheory.BasedCategory.PseudoPullback.snd F₂ G₂) ≫
        (map.sndIso φ).hom =
      (map.sndIso ψ).hom ≫
        BasedCategory.whiskerLeft (CategoryTheory.BasedCategory.PseudoPullback.snd F₁ G₁)
          Γ.right := by
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext P
  have hψ := map.obj.snd ψ P
  have hφ := map.obj.snd φ P
  have hψ' : (map ψ ⋙ CategoryTheory.BasedCategory.PseudoPullback.snd F₂ G₂).obj P =
      ψ.right.obj (sndObj P) := by simpa using hψ
  have hφ' : (map φ ⋙ CategoryTheory.BasedCategory.PseudoPullback.snd F₂ G₂).obj P =
      φ.right.obj (sndObj P) := by simpa using hφ
  cases hψ
  cases hφ
  cases hψ'
  cases hφ'
  change sndMap ((map₂ Γ).toNatTrans.app P) ≫
      (map.sndIso φ).hom.toNatTrans.app P =
    (map.sndIso ψ).hom.toNatTrans.app P ≫ Γ.right.toNatTrans.app (sndObj P)
  rw [map₂.snd, map.sndIso.hom.app, map.sndIso.hom.app]
  change Γ.right.toNatTrans.app (sndObj P) ≫ 𝟙 (φ.right.obj (sndObj P)) =
    𝟙 (ψ.right.obj (sndObj P)) ≫ Γ.right.toNatTrans.app (sndObj P)
  simp

/-- The explicit pseudo-pullback action sends the identity cospan modification to the identity
based natural transformation. -/
@[simp]
theorem map₂.id
    (ψ : BasedCospanTransform F₁ G₁ F₂ G₂) :
    map₂ (BasedCospanTransform.Hom.id ψ) = 𝟙 (map ψ) := by
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext P
  apply PseudoPullback.hom_ext
  · change (BasedCospanTransform.Hom.id ψ).left.toNatTrans.app (fstObj P) = 𝟙 _
    rw [BasedCospanTransform.Hom.id.left]
    simp
  · change (BasedCospanTransform.Hom.id ψ).right.toNatTrans.app (sndObj P) = 𝟙 _
    rw [BasedCospanTransform.Hom.id.right]
    simp

/-- The explicit pseudo-pullback action preserves vertical composition of cospan
modifications. -/
@[simp]
theorem map₂.comp
    {ψ φ χ : BasedCospanTransform F₁ G₁ F₂ G₂}
    (Γ : BasedCospanTransform.Hom ψ φ)
    (Δ : BasedCospanTransform.Hom φ χ) :
    map₂ (BasedCospanTransform.Hom.comp Γ Δ) =
      map₂ Γ ≫ map₂ Δ := by
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext P
  apply PseudoPullback.hom_ext
  · change (BasedCospanTransform.Hom.comp Γ Δ).left.toNatTrans.app (fstObj P) =
      Γ.left.toNatTrans.app (fstObj P) ≫ Δ.left.toNatTrans.app (fstObj P)
    rw [BasedCospanTransform.Hom.comp.left]
    rfl
  · change (BasedCospanTransform.Hom.comp Γ Δ).right.toNatTrans.app (sndObj P) =
      Γ.right.toNatTrans.app (sndObj P) ≫ Δ.right.toNatTrans.app (sndObj P)
    rw [BasedCospanTransform.Hom.comp.right]
    rfl

end

end PseudoPullback

end BasedCategory

end CategoryTheory
