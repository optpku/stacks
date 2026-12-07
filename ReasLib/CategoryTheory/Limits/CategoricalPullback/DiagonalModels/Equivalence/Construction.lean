module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.DiagonalModels.Concrete

/-!
# Equivalence of concrete diagonal models

This file constructs the explicit equivalence between the direct diagonal model and the iterated
categorical-pullback model. Computation rules and derived properties are provided in separate
modules.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Prod
open CategoricalPullback
open scoped CategoricalPullback

universe vC vS uC uS

namespace CategoryTheory.Limits

noncomputable section

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]
variable (G₁ G₂ : C ⥤ S)

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

namespace CategoricalPullback.DiagonalModel.equivalence.Implementation

/-- The explicit inverse image of an iterated-pullback object. -/
private def inverseObj
    (X : CategoricalPullback.DiagonalModel.iterated G₁ G₂) :
    CategoricalPullback.DiagonalModel.direct G₁ G₂ :=
  let ψ₁ := (CategoryTheory.Prod.fst C C).mapIso X.iso
  let ψ₂ := (CategoryTheory.Prod.snd C C).mapIso X.iso
  { fst := X.snd
    snd := G₁.obj X.fst.fst
    iso := Iso.prod (G₁.mapIso ψ₁.symm)
      (G₂.mapIso ψ₂.symm ≪≫ X.fst.iso.symm) }

/-- Compatibility of the explicit inverse map with the diagonal-model structural isomorphisms. -/
private theorem inverseMapCompatibility
    {X Y : CategoricalPullback.DiagonalModel.iterated G₁ G₂} (f : X ⟶ Y) :
    (G₁.prod' G₂).map f.snd ≫ (inverseObj G₁ G₂ Y).iso.hom =
      (inverseObj G₁ G₂ X).iso.hom ≫
        (Functor.diag S).map (G₁.map f.fst.fst) := by
  have h₁ := congrArg (fun g => g.1) f.w'
  have h₂ := congrArg (fun g => g.2) f.w'
  change f.snd ≫ Y.iso.inv.1 = X.iso.inv.1 ≫ f.fst.fst at h₁
  change f.snd ≫ Y.iso.inv.2 = X.iso.inv.2 ≫ f.fst.snd at h₂
  apply CategoryTheory.Prod.hom_ext
  · change G₁.map f.snd ≫ G₁.map Y.iso.inv.1 =
      G₁.map X.iso.inv.1 ≫ G₁.map f.fst.fst
    simpa only [← G₁.map_comp] using congrArg G₁.map h₁
  · change G₂.map f.snd ≫ (G₂.map Y.iso.inv.2 ≫ Y.fst.iso.inv) =
      (G₂.map X.iso.inv.2 ≫ X.fst.iso.inv) ≫ G₁.map f.fst.fst
    rw [← Category.assoc, ← G₂.map_comp, h₂, G₂.map_comp,
      Category.assoc, f.fst.w', ← Category.assoc]

/-- The explicit inverse action on morphisms. -/
private def inverseMap
    {X Y : CategoricalPullback.DiagonalModel.iterated G₁ G₂} (f : X ⟶ Y) :
    inverseObj G₁ G₂ X ⟶ inverseObj G₁ G₂ Y where
  fst := f.snd
  snd := G₁.map f.fst.fst
  w := inverseMapCompatibility G₁ G₂ f

/-- The explicit inverse action preserves identity morphisms. -/
private theorem inverseMapId
    (X : CategoricalPullback.DiagonalModel.iterated G₁ G₂) :
    inverseMap G₁ G₂ (𝟙 X) =
      𝟙 (inverseObj G₁ G₂ X) := by
  ext <;> simp [inverseMap, inverseObj]

/-- The explicit inverse action preserves composition. -/
private theorem inverseMapComp
    {X Y Z : CategoricalPullback.DiagonalModel.iterated G₁ G₂}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    inverseMap G₁ G₂ (f ≫ g) =
      inverseMap G₁ G₂ f ≫ inverseMap G₁ G₂ g := by
  ext
  · rfl
  · change G₁.map (f.fst.fst ≫ g.fst.fst) = G₁.map f.fst.fst ≫ G₁.map g.fst.fst
    exact G₁.map_comp _ _

/-- The explicit inverse functor from the iterated model to the diagonal model. -/
private def inverse :
    CategoricalPullback.DiagonalModel.iterated G₁ G₂ ⥤
      CategoricalPullback.DiagonalModel.direct G₁ G₂ where
  obj := inverseObj G₁ G₂
  map := inverseMap G₁ G₂
  map_id := inverseMapId G₁ G₂
  map_comp := inverseMapComp G₁ G₂

/-- Compatibility needed for the unit component of the concrete model equivalence. -/
private theorem unitAppCompatibility
    (X : CategoricalPullback.DiagonalModel.direct G₁ G₂) :
    (G₁.prod' G₂).map (𝟙 X.fst) ≫
        ((CategoricalPullback.DiagonalModel.comparison G₁ G₂ ⋙ inverse G₁ G₂).obj X).iso.hom =
      X.iso.hom ≫
        (Functor.diag S).map (((CategoryTheory.Prod.fst S S).mapIso X.iso).symm.hom) := by
  apply CategoryTheory.Prod.hom_ext
  · change G₁.map (𝟙 X.fst) ≫ G₁.map (𝟙 X.fst) =
      X.iso.hom.1 ≫ X.iso.inv.1
    have h : X.iso.hom.1 ≫ X.iso.inv.1 = 𝟙 (G₁.obj X.fst) :=
      congrArg (fun g => g.1) X.iso.hom_inv_id
    simpa only [Functor.map_id, Category.id_comp] using h.symm
  · change G₂.map (𝟙 X.fst) ≫
        (G₂.map (𝟙 X.fst) ≫
          ((CategoricalPullback.DiagonalModel.comparison G₁ G₂).obj X).fst.iso.inv) =
      X.iso.hom.2 ≫ X.iso.inv.1
    rw [CategoricalPullback.DiagonalModel.comparison.obj.fstIso]
    simp

/-- The unit component for the concrete model equivalence. -/
private def unitApp
    (X : CategoricalPullback.DiagonalModel.direct G₁ G₂) :
    X ≅ (CategoricalPullback.DiagonalModel.comparison G₁ G₂ ⋙ inverse G₁ G₂).obj X :=
  CategoricalPullback.mkIso (Iso.refl _)
    ((CategoryTheory.Prod.fst S S).mapIso X.iso).symm (unitAppCompatibility G₁ G₂ X)

/-- Naturality of the concrete model equivalence unit. -/
private theorem unitNaturality
    {X Y : CategoricalPullback.DiagonalModel.direct G₁ G₂} (f : X ⟶ Y) :
    (𝟭 (CategoricalPullback.DiagonalModel.direct G₁ G₂)).map f ≫
        (unitApp G₁ G₂ Y).hom =
      (unitApp G₁ G₂ X).hom ≫
        (CategoricalPullback.DiagonalModel.comparison G₁ G₂ ⋙ inverse G₁ G₂).map f := by
  apply CategoricalPullback.hom_ext
  · change f.fst ≫ 𝟙 Y.fst = 𝟙 X.fst ≫ f.fst
    simp
  · change f.snd ≫ ((CategoryTheory.Prod.fst S S).mapIso Y.iso).symm.hom =
      ((CategoryTheory.Prod.fst S S).mapIso X.iso).symm.hom ≫ G₁.map f.fst
    have h := congrArg (fun k => (CategoryTheory.Prod.fst S S).map k) f.w'
    change f.snd ≫ Y.iso.inv.1 = X.iso.inv.1 ≫ G₁.map f.fst at h
    exact h


/-- The unit isomorphism for the explicit equivalence of the two concrete models. -/
private def unitIso :
    𝟭 (CategoricalPullback.DiagonalModel.direct G₁ G₂) ≅
      CategoricalPullback.DiagonalModel.comparison G₁ G₂ ⋙ inverse G₁ G₂ :=
  NatIso.ofComponents (unitApp G₁ G₂)
    (unitNaturality G₁ G₂)

/-- Compatibility for the inner-pullback component of the concrete model counit. -/
private theorem counitInnerCompatibility
    (X : CategoricalPullback.DiagonalModel.iterated G₁ G₂) :
    G₁.map ((CategoryTheory.Prod.fst C C).mapIso X.iso).inv ≫ X.fst.iso.hom =
      ((inverse G₁ G₂ ⋙ CategoricalPullback.DiagonalModel.comparison G₁ G₂).obj X).fst.iso.hom ≫
        G₂.map ((CategoryTheory.Prod.snd C C).mapIso X.iso).inv := by
  change G₁.map X.iso.inv.1 ≫ X.fst.iso.hom =
    ((CategoricalPullback.DiagonalModel.comparison G₁ G₂).obj
      (inverseObj G₁ G₂ X)).fst.iso.hom ≫ G₂.map X.iso.inv.2
  rw [CategoricalPullback.DiagonalModel.comparison.obj.fstIso]
  change G₁.map X.iso.inv.1 ≫ X.fst.iso.hom =
    (G₁.map X.iso.inv.1 ≫ (X.fst.iso.hom ≫ G₂.map X.iso.hom.2)) ≫
      G₂.map X.iso.inv.2
  have h : X.iso.hom.2 ≫ X.iso.inv.2 = 𝟙 X.fst.snd :=
    congrArg (fun g => g.2) X.iso.hom_inv_id
  rw [Category.assoc, Category.assoc, ← G₂.map_comp, h, G₂.map_id, Category.comp_id]

/-- The inner-pullback isomorphism in the counit. -/
private def counitInnerIso
    (X : CategoricalPullback.DiagonalModel.iterated G₁ G₂) :
    ((inverse G₁ G₂ ⋙ CategoricalPullback.DiagonalModel.comparison G₁ G₂).obj X).fst ≅ X.fst :=
  CategoricalPullback.mkIso ((CategoryTheory.Prod.fst C C).mapIso X.iso).symm
    ((CategoryTheory.Prod.snd C C).mapIso X.iso).symm (counitInnerCompatibility G₁ G₂ X)

/-- Compatibility needed to combine the inner counit isomorphism with the identity on `C₃`. -/
private theorem counitAppCompatibility
    (X : CategoricalPullback.DiagonalModel.iterated G₁ G₂) :
    (Functor.prod' (π₁ G₁ G₂) (π₂ G₁ G₂)).map
          (counitInnerIso G₁ G₂ X).hom ≫ X.iso.hom =
      ((inverse G₁ G₂ ⋙ CategoricalPullback.DiagonalModel.comparison G₁ G₂).obj X).iso.hom ≫
        (Functor.diag C).map (𝟙 X.snd) := by
  apply CategoryTheory.Prod.hom_ext
  · change X.iso.inv.1 ≫ X.iso.hom.1 = 𝟙 X.snd ≫ 𝟙 X.snd
    have h : X.iso.inv.1 ≫ X.iso.hom.1 = 𝟙 X.snd :=
      congrArg (fun g => g.1) X.iso.inv_hom_id
    simpa only [Category.id_comp] using h
  · change X.iso.inv.2 ≫ X.iso.hom.2 = 𝟙 X.snd ≫ 𝟙 X.snd
    have h : X.iso.inv.2 ≫ X.iso.hom.2 = 𝟙 X.snd :=
      congrArg (fun g => g.2) X.iso.inv_hom_id
    simpa only [Category.id_comp] using h

/-- The counit component for the concrete model equivalence. -/
private def counitApp
    (X : CategoricalPullback.DiagonalModel.iterated G₁ G₂) :
    (inverse G₁ G₂ ⋙ CategoricalPullback.DiagonalModel.comparison G₁ G₂).obj X ≅ X :=
  CategoricalPullback.mkIso (counitInnerIso G₁ G₂ X) (Iso.refl _)
    (counitAppCompatibility G₁ G₂ X)

/-- Naturality of the concrete model equivalence counit. -/
private theorem counitNaturality
    {X Y : CategoricalPullback.DiagonalModel.iterated G₁ G₂} (f : X ⟶ Y) :
    (inverse G₁ G₂ ⋙ CategoricalPullback.DiagonalModel.comparison G₁ G₂).map f ≫
        (counitApp G₁ G₂ Y).hom =
      (counitApp G₁ G₂ X).hom ≫
        (𝟭 (CategoricalPullback.DiagonalModel.iterated G₁ G₂)).map f := by
  apply CategoricalPullback.hom_ext
  · apply CategoricalPullback.hom_ext
    · change f.snd ≫ ((CategoryTheory.Prod.fst C C).mapIso Y.iso).symm.hom =
        ((CategoryTheory.Prod.fst C C).mapIso X.iso).symm.hom ≫ f.fst.fst
      have h := congrArg (fun k => (CategoryTheory.Prod.fst C C).map k) f.w'
      change f.snd ≫ Y.iso.inv.1 = X.iso.inv.1 ≫ f.fst.fst at h
      exact h
    · change f.snd ≫ ((CategoryTheory.Prod.snd C C).mapIso Y.iso).symm.hom =
        ((CategoryTheory.Prod.snd C C).mapIso X.iso).symm.hom ≫ f.fst.snd
      have h := congrArg (fun k => (CategoryTheory.Prod.snd C C).map k) f.w'
      change f.snd ≫ Y.iso.inv.2 = X.iso.inv.2 ≫ f.fst.snd at h
      exact h
  · change f.snd ≫ 𝟙 Y.snd = 𝟙 X.snd ≫ f.snd
    simp


/-- The counit isomorphism for the explicit equivalence of the two concrete models. -/
private def counitIso :
    inverse G₁ G₂ ⋙ CategoricalPullback.DiagonalModel.comparison G₁ G₂ ≅
      𝟭 (CategoricalPullback.DiagonalModel.iterated G₁ G₂) :=
  NatIso.ofComponents (counitApp G₁ G₂)
    (counitNaturality G₁ G₂)

/-- The triangle identity for the explicit concrete-model unit and counit. -/
private theorem triangle
    (X : CategoricalPullback.DiagonalModel.direct G₁ G₂) :
    (CategoricalPullback.DiagonalModel.comparison G₁ G₂).map ((unitIso G₁ G₂).hom.app X) ≫
        (counitIso G₁ G₂).hom.app
          ((CategoricalPullback.DiagonalModel.comparison G₁ G₂).obj X) =
      𝟙 ((CategoricalPullback.DiagonalModel.comparison G₁ G₂).obj X) := by
  apply CategoricalPullback.hom_ext
  · apply CategoricalPullback.hom_ext <;>
      change 𝟙 X.fst ≫ 𝟙 X.fst = 𝟙 X.fst <;> simp
  · change 𝟙 X.fst ≫ 𝟙 X.fst = 𝟙 X.fst
    simp

end CategoricalPullback.DiagonalModel.equivalence.Implementation

/-- The canonical equivalence between the diagonal and iterated concrete models. -/
def CategoricalPullback.DiagonalModel.equivalence :
    CategoricalPullback.DiagonalModel.direct G₁ G₂ ≌
      CategoricalPullback.DiagonalModel.iterated G₁ G₂ where
  functor := CategoricalPullback.DiagonalModel.comparison G₁ G₂
  inverse := CategoricalPullback.DiagonalModel.equivalence.Implementation.inverse G₁ G₂
  unitIso := CategoricalPullback.DiagonalModel.equivalence.Implementation.unitIso G₁ G₂
  counitIso := CategoricalPullback.DiagonalModel.equivalence.Implementation.counitIso G₁ G₂
  functor_unitIso_comp :=
    CategoricalPullback.DiagonalModel.equivalence.Implementation.triangle G₁ G₂

end

end CategoryTheory.Limits
