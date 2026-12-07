module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.Fiberwise
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.Basic
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor

import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiberwise properties of descent-data transport

This leaf upgrades identity-base transport of descent data with fullness, faithfulness, hom-set
equivalences, and equivalence-of-categories results inherited from the fiber functors.
-/

@[expose] public section

universe t uC vC uF vF uG vG

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF}}
variable {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vG, uG}}
variable (H : IndexedFunctor (𝟭 C) F G)
variable {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A fiberwise-fully-faithful indexed functor induces a full functor on every descent-data
category. -/
@[stacks 026F "fiberwise-full descent-data transport"]
instance mapDescentData.full [H.FiberwiseFullyFaithful] :
    (H.mapDescentData f).Full where
  map_surjective {D₁ D₂} ψ := by
    let φ : D₁ ⟶ D₂ :=
      { hom i := (H.app (X i)).preimage (ψ.hom i)
        comm := by
          intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
          apply (H.app Y).map_injective
          apply (cancel_epi ((H.naturality f₁).inv.app (D₁.obj i₁))).1
          apply (cancel_mono ((H.naturality f₂).hom.app (D₂.obj i₂))).1
          have h₁ := (H.naturality f₁).inv.naturality
            ((H.app (X i₁)).preimage (ψ.hom i₁))
          have h₂ := (H.naturality f₂).hom.naturality
            ((H.app (X i₂)).preimage (ψ.hom i₂))
          simp only [Functor.comp_map, Functor.map_preimage] at h₁ h₂
          simp only [Functor.map_comp, Category.assoc]
          rw [← reassoc_of% h₁, h₂]
          simpa only [mapDescentData.obj_obj, mapDescentData.obj_hom, mapHom,
            Functor.comp_obj, Functor.id_map, Category.assoc] using
            ψ.comm q f₁ f₂ hf₁ hf₂ }
    refine ⟨φ, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    exact (H.app (X i)).map_preimage (ψ.hom i)

/-- A fiberwise-fully-faithful indexed functor induces a faithful functor on every
descent-data category. -/
@[stacks 026F "fiberwise-faithful descent-data transport"]
instance mapDescentData.faithful [H.FiberwiseFullyFaithful] :
    (H.mapDescentData f).Faithful where
  map_injective {D₁ D₂} {φ ψ} h := by
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    apply (H.app (X i)).map_injective
    exact congrArg (fun φ ↦ φ.hom i) h

/-- For a fiberwise-fully-faithful indexed functor, componentwise transport is an equivalence
between morphisms of descent data. -/
@[stacks 026F "fiberwise-fully-faithful descent hom equivalence"]
noncomputable def mapDescentData.homEquiv [H.FiberwiseFullyFaithful]
    (D₁ D₂ : F.DescentData f) :
    (D₁ ⟶ D₂) ≃
      ((H.mapDescentData f).obj D₁ ⟶ (H.mapDescentData f).obj D₂) :=
  (Functor.FullyFaithful.ofFullyFaithful (H.mapDescentData f)).homEquiv

/-- The descent-data hom equivalence obtained from an explicit fiberwise-full-faithfulness
proof. This avoids requiring clients whose hypothesis is ordinary theorem data to install a
temporary `FiberwiseFullyFaithful` instance. -/
@[stacks 026F "explicit-proof fiberwise descent hom equivalence"]
noncomputable def mapDescentData.homEquivOf
    (hH : H.FiberwiseFullyFaithful)
    (D₁ D₂ : F.DescentData f) :
    (D₁ ⟶ D₂) ≃
      ((H.mapDescentData f).obj D₁ ⟶ (H.mapDescentData f).obj D₂) :=
  -- Local instance justification (proof-local temporary data): the underlying generic
  -- `mapDescentData.homEquiv` is deliberately typeclass-driven so that its full and faithful
  -- component instances are available internally; this explicit-proof bridge keeps that
  -- registration out of every downstream client.
  letI : H.FiberwiseFullyFaithful := hH
  mapDescentData.homEquiv H f D₁ D₂

/-- The explicit-proof descent-data hom equivalence maps a morphism by the ordinary
descent-data transport functor. -/
@[simp, stacks 026F "explicit-proof descent hom equivalence application"]
theorem mapDescentData.HomEquivOf.apply
    (hH : H.FiberwiseFullyFaithful)
    (D₁ D₂ : F.DescentData f) (φ : D₁ ⟶ D₂) :
    mapDescentData.homEquivOf H f hH D₁ D₂ φ =
      (H.mapDescentData f).map φ := rfl

/-- The forward descent-data hom equivalence is the morphism action of
`mapDescentData`. -/
@[simp, stacks 026F "descent hom equivalence application"]
theorem mapDescentData.HomEquiv.apply [H.FiberwiseFullyFaithful]
    (D₁ D₂ : F.DescentData f) (φ : D₁ ⟶ D₂) :
    mapDescentData.homEquiv H f D₁ D₂ φ =
      (H.mapDescentData f).map φ := rfl

/-- Components of inverse descent-data hom transport are inverse component hom transports. -/
@[simp, stacks 026F "descent hom equivalence inverse component"]
theorem mapDescentData.HomEquiv.symm_apply_hom
    [H.FiberwiseFullyFaithful]
    (D₁ D₂ : F.DescentData f)
    (ψ : (H.mapDescentData f).obj D₁ ⟶
      (H.mapDescentData f).obj D₂) (i : ι) :
    ((mapDescentData.homEquiv H f D₁ D₂).symm ψ).hom i =
      ((Functor.FullyFaithful.ofFullyFaithful
        (H.app (X i))).homEquiv).symm (ψ.hom i) := by
  apply (H.app (X i)).map_injective
  rw [Functor.FullyFaithful.homEquiv_symm_apply,
    Functor.FullyFaithful.map_preimage]
  exact congrArg (fun φ ↦ φ.hom i)
    ((mapDescentData.homEquiv H f D₁ D₂).apply_symm_apply ψ)

/-- Inverse descent-data hom transport preserves identity morphisms. -/
@[simp, stacks 026F "descent hom equivalence inverse identity"]
theorem mapDescentData.HomEquiv.symm_apply_id
    [H.FiberwiseFullyFaithful] (D : F.DescentData f) :
    (mapDescentData.homEquiv H f D D).symm
        (𝟙 ((H.mapDescentData f).obj D)) =
      𝟙 D := by
  apply (mapDescentData.homEquiv H f D D).injective
  simp only [Equiv.apply_symm_apply, mapDescentData.HomEquiv.apply, Functor.map_id]

/-- Inverse descent-data hom transport preserves composition. -/
@[stacks 026F "descent hom equivalence inverse composition"]
theorem mapDescentData.HomEquiv.symm_apply_comp
    [H.FiberwiseFullyFaithful]
    (D₁ D₂ D₃ : F.DescentData f)
    (φ : (H.mapDescentData f).obj D₁ ⟶
      (H.mapDescentData f).obj D₂)
    (ψ : (H.mapDescentData f).obj D₂ ⟶
      (H.mapDescentData f).obj D₃) :
    (mapDescentData.homEquiv H f D₁ D₃).symm (φ ≫ ψ) =
      (mapDescentData.homEquiv H f D₁ D₂).symm φ ≫
        (mapDescentData.homEquiv H f D₂ D₃).symm ψ := by
  apply (mapDescentData.homEquiv H f D₁ D₃).injective
  rw [Equiv.apply_symm_apply, mapDescentData.HomEquiv.apply, Functor.map_comp]
  change φ ≫ ψ =
    mapDescentData.homEquiv H f D₁ D₂ ((mapDescentData.homEquiv H f D₁ D₂).symm φ) ≫
      mapDescentData.homEquiv H f D₂ D₃ ((mapDescentData.homEquiv H f D₂ D₃).symm ψ)
  simp only [Equiv.apply_symm_apply]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A fiberwise equivalence induces an equivalence on every category of descent data over the
same base family. -/
@[stacks 026F "fiberwise-equivalence descent-data transport"]
instance mapDescentData.isEquivalence [H.FiberwiseEquivalence] :
    (H.mapDescentData f).IsEquivalence := by
  classical
  letI : H.FiberwiseFullyFaithful :=
    { full U := (inferInstance : (H.app U).IsEquivalence).full
      faithful U := (inferInstance : (H.app U).IsEquivalence).faithful }
  refine { essSurj := ⟨?_⟩ }
  intro D
  let b := fun i ↦ (H.app (X i)).objPreimage (D.obj i)
  let e := fun i ↦ (H.app (X i)).objObjPreimageIso (D.obj i)
  -- First conjugate the target datum onto the chosen images of the fiber objects.
  let E : G.DescentData f :=
    { obj i := (H.app (X i)).obj (b i)
      hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
        (G.map f₁.op.toLoc).toFunctor.map (e i₁).hom ≫
          D.hom q f₁ f₂ hf₁ hf₂ ≫
          (G.map f₂.op.toLoc).toFunctor.map (e i₂).inv
      pullHom_hom := by
        intro Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
        simp only [pullHom, Functor.map_comp, Category.assoc]
        erw [← Category.assoc
          ((G.mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc (by aesop)).hom.toNatTrans.app _)
          ((G.map g.op.toLoc).toFunctor.map
            ((G.map f₁.op.toLoc).toFunctor.map (e i₁).hom))]
        erw [← G.mapComp'_hom_naturality _ _ _ _ (e i₁).hom]
        simp only [Category.assoc]
        erw [G.mapComp'_inv_naturality _ _ _ _ (e i₂).inv]
        simpa only [pullHom, Category.assoc] using
          congrArg (fun z ↦
            (G.map gf₁.op.toLoc).toFunctor.map (e i₁).hom ≫ z ≫
              (G.map gf₂.op.toLoc).toFunctor.map (e i₂).inv)
            (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂)
      hom_self := by
        intro Y q i g hg
        rw [D.hom_self q g hg]
        simp only [Category.id_comp, Iso.map_hom_inv_id]
      hom_comp := by
        intro Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃
        simp only [Category.assoc, Iso.map_inv_hom_id_assoc,
          D.hom_comp_assoc q f₁ f₂ f₃ hf₁ hf₂ hf₃] }
  -- Full faithfulness uniquely lifts all overlap maps and their coherence laws.
  let L : F.DescentData f :=
    { obj := b
      hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
        (H.mapHomEquiv f₁ f₂).symm (E.hom q f₁ f₂ hf₁ hf₂)
      pullHom_hom := by
        intro Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
        apply (H.mapHomEquiv gf₁ gf₂).injective
        simp only [mapHomEquiv_apply, mapHom_pullHom,
          mapHom_mapHomEquiv_symm_apply]
        exact E.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
      hom_self := by
        intro Y q i g hg
        rw [E.hom_self q g hg]
        exact mapHomEquiv_symm_apply_id H g (b i)
      hom_comp := by
        intro Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃
        rw [← mapHomEquiv_symm_apply_comp, E.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃] }
  refine ⟨L, ⟨Pseudofunctor.DescentData.isoMk e ?_⟩⟩
  intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
  change (G.map f₁.op.toLoc).toFunctor.map (e i₁).hom ≫
      D.hom q f₁ f₂ hf₁ hf₂ =
    H.mapHom f₁ f₂ ((H.mapHomEquiv f₁ f₂).symm (E.hom q f₁ f₂ hf₁ hf₂)) ≫
      (G.map f₂.op.toLoc).toFunctor.map (e i₂).hom
  rw [mapHom_mapHomEquiv_symm_apply]
  dsimp [E]
  simp only [Category.assoc, Iso.map_inv_hom_id, Category.comp_id]

end Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor

end CategoryTheory
