module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Reindex
public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Construction

/-!
# Explicit-cleavage indexed fiber actions

This module gives the choice-free indexed-functor action of a cartesian based
functor on the pseudofunctors associated to specified source and target
cleavages.  The selected-cleavage and fibred-category specializations live in
separate modules.
-/

@[expose] public section

universe uC vC uS₁ vS₁ uS₂ vS₂ uS₃ vS₃

namespace CategoryTheory

open Functor Opposite
open scoped CategoryTheory.Bicategory

namespace CartesianBasedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {S₁ : Type uS₁} {S₂ : Type uS₂}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Naturality of the fiber action of a cartesian based functor, oriented from source
reindexing to target reindexing. -/
noncomputable def Indexed.explicit.naturalityIso
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) :
    (χ₁.toPseudofunctor.map f.op.toLoc).toFunctor ⋙
        F.fiberFunctor V ≅
      F.fiberFunctor U ⋙
        (χ₂.toPseudofunctor.map ((𝟭 C).map f).op.toLoc).toFunctor :=
  (Reindex.natIso F χ₁ χ₂ f).symm

private theorem Indexed.explicit.mapIdOp'_eq
    (χ : p₂.Cleavage) (U : C) :
    χ.toPseudofunctor.mapIdOp' ((𝟭 C).obj U) ((𝟭 C).map (𝟙 U))
        ((𝟭 C).map_id U) = χ.toPseudofunctor.mapIdOp U := by
  exact χ.toPseudofunctor.mapId'_eq_mapId (LocallyDiscrete.mk (op U))

private theorem Indexed.explicit.mapCompOp'_eq
    (χ : p₂.Cleavage) {U V W : C} (f : V ⟶ U) (g : W ⟶ V) :
    χ.toPseudofunctor.mapCompOp' ((𝟭 C).map f) ((𝟭 C).map g)
        ((𝟭 C).map (g ≫ f)) ((𝟭 C).map_comp g f).symm =
      χ.toPseudofunctor.mapCompOp f g := by
  exact χ.toPseudofunctor.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc

/-- Identity coherence for the indexed fiber action of a cartesian based functor. -/
theorem Indexed.explicit.naturalityIso.id.hom
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    (U : C) (x : p₁.Fiber U) :
    (F.fiberFunctor U).map
          ((χ₁.toPseudofunctor.mapIdOp U).inv.toNatTrans.app x) ≫
        (Indexed.explicit.naturalityIso F χ₁ χ₂ (𝟙 U)).hom.app x =
      (χ₂.toPseudofunctor.mapIdOp'
        ((𝟭 C).obj U) ((𝟭 C).map (𝟙 U))
        ((𝟭 C).map_id U)).inv.toNatTrans.app
          ((F.fiberFunctor U).obj x) := by
  rw [Indexed.explicit.mapIdOp'_eq]
  change (F.fiberFunctor U).map (Functor.Cleavage.Reindex.idIsoApp χ₁ U x).hom ≫
      (Reindex.mapIso F χ₁ χ₂ (𝟙 U) x).inv =
    (Functor.Cleavage.Reindex.idIsoApp χ₂ U ((F.fiberFunctor U).obj x)).hom
  apply (cancel_mono
    (Functor.Cleavage.Reindex.idIsoApp χ₂ U ((F.fiberFunctor U).obj x)).inv).1
  apply Functor.Fiber.hom_ext
  change (F.toFunctor.map (Functor.Cleavage.Reindex.idIsoApp χ₁ U x).hom.1 ≫
      (Reindex.mapIso F χ₁ χ₂ (𝟙 U) x).inv.1) ≫
        (Functor.Cleavage.Reindex.idIsoApp χ₂ U ((F.fiberFunctor U).obj x)).inv.1 = _
  rw [Functor.Cleavage.Reindex.idIsoApp.inv.eq_cartesianHom,
    Category.assoc, Reindex.mapIso.inv.fac, ← F.toFunctor.map_comp,
    Functor.Cleavage.Reindex.idIsoApp.hom.fac, F.toFunctor.map_id]
  exact (congrArg Subtype.val
    (Functor.Cleavage.Reindex.idIsoApp χ₂ U ((F.fiberFunctor U).obj x)).hom_inv_id).symm

/-- Inverse identity coherence for the indexed fiber action of a cartesian based functor. -/
theorem Indexed.explicit.naturalityIso.id.inv
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    (U : C) (x : p₁.Fiber U) :
    (Indexed.explicit.naturalityIso F χ₁ χ₂ (𝟙 U)).inv.app x ≫
        (F.fiberFunctor U).map
          ((χ₁.toPseudofunctor.mapIdOp U).hom.toNatTrans.app x) =
      (χ₂.toPseudofunctor.mapIdOp'
        ((𝟭 C).obj U) ((𝟭 C).map (𝟙 U))
        ((𝟭 C).map_id U)).hom.toNatTrans.app
          ((F.fiberFunctor U).obj x) := by
  rw [Indexed.explicit.mapIdOp'_eq]
  change (Reindex.mapIso F χ₁ χ₂ (𝟙 U) x).hom ≫
      (F.fiberFunctor U).map (Functor.Cleavage.Reindex.idIsoApp χ₁ U x).inv =
    (Functor.Cleavage.Reindex.idIsoApp χ₂ U ((F.fiberFunctor U).obj x)).inv
  apply Functor.Fiber.hom_ext
  change (Reindex.mapIso F χ₁ χ₂ (𝟙 U) x).hom.1 ≫
      F.toFunctor.map (Functor.Cleavage.Reindex.idIsoApp χ₁ U x).inv.1 =
    (Functor.Cleavage.Reindex.idIsoApp χ₂ U ((F.fiberFunctor U).obj x)).inv.1
  simpa only [Functor.Cleavage.Reindex.idIsoApp.inv.eq_cartesianHom] using
    Reindex.mapIso.hom.fac F χ₁ χ₂ (𝟙 U) x

private theorem Indexed.explicit.comp_hom_ext
    (χ : p₂.Cleavage) {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : p₂.Fiber U)
    {z : p₂.Fiber W} {φ ψ : z ⟶ (χ.reindex g).obj ((χ.reindex f).obj x)}
    (h : φ.1 ≫ χ.cartesianHom g ((χ.reindex f).obj x) ≫ χ.cartesianHom f x =
      ψ.1 ≫ χ.cartesianHom g ((χ.reindex f).obj x) ≫ χ.cartesianHom f x) : φ = ψ := by
  letI : p₂.IsStronglyCartesian f (χ.cartesianHom f x) :=
    (χ.reindexLift f x).isStronglyCartesian
  letI : p₂.IsStronglyCartesian g (χ.cartesianHom g ((χ.reindex f).obj x)) :=
    (χ.reindexLift g ((χ.reindex f).obj x)).isStronglyCartesian
  letI := φ.2
  letI := ψ.2
  apply Functor.Fiber.hom_ext
  exact Functor.IsCartesian.ext p₂ (g ≫ f)
    (χ.cartesianHom g ((χ.reindex f).obj x) ≫ χ.cartesianHom f x) φ.1 ψ.1 h

/-- Composition coherence for the indexed fiber action of a cartesian based functor. -/
theorem Indexed.explicit.naturalityIso.comp.hom
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : p₁.Fiber U) :
    (Indexed.explicit.naturalityIso F χ₁ χ₂ (g ≫ f)).hom.app x ≫
        (χ₂.toPseudofunctor.mapCompOp'
          ((𝟭 C).map f) ((𝟭 C).map g) ((𝟭 C).map (g ≫ f))
          ((𝟭 C).map_comp g f).symm).hom.toNatTrans.app
            ((F.fiberFunctor U).obj x) =
      (F.fiberFunctor W).map
          ((χ₁.toPseudofunctor.mapCompOp f g).hom.toNatTrans.app x) ≫
        (Indexed.explicit.naturalityIso F χ₁ χ₂ g).hom.app
          ((χ₁.toPseudofunctor.map f.op.toLoc).toFunctor.obj x) ≫
        (χ₂.toPseudofunctor.map ((𝟭 C).map g).op.toLoc).toFunctor.map
          ((Indexed.explicit.naturalityIso F χ₁ χ₂ f).hom.app x) := by
  rw [Indexed.explicit.mapCompOp'_eq]
  change (Reindex.mapIso F χ₁ χ₂ (g ≫ f) x).inv ≫
      (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x)).hom =
    (F.fiberFunctor W).map (Functor.Cleavage.Reindex.compIsoApp χ₁ f g x).hom ≫
      (Reindex.mapIso F χ₁ χ₂ g ((χ₁.reindex f).obj x)).inv ≫
      (χ₂.reindex g).map (Reindex.mapIso F χ₁ χ₂ f x).inv
  apply Indexed.explicit.comp_hom_ext χ₂ f g ((F.fiberFunctor U).obj x)
  change ((Reindex.mapIso F χ₁ χ₂ (g ≫ f) x).inv.1 ≫
      (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x)).hom.1) ≫
        χ₂.cartesianHom g ((χ₂.reindex f).obj ((F.fiberFunctor U).obj x)) ≫
        χ₂.cartesianHom f ((F.fiberFunctor U).obj x) =
    (F.toFunctor.map (Functor.Cleavage.Reindex.compIsoApp χ₁ f g x).hom.1 ≫
      (Reindex.mapIso F χ₁ χ₂ g ((χ₁.reindex f).obj x)).inv.1 ≫
      ((χ₂.reindex g).map (Reindex.mapIso F χ₁ χ₂ f x).inv).1) ≫
        χ₂.cartesianHom g ((χ₂.reindex f).obj ((F.fiberFunctor U).obj x)) ≫
        χ₂.cartesianHom f ((F.fiberFunctor U).obj x)
  simp only [Category.assoc]
  erw [Functor.Cleavage.Reindex.compIsoApp.hom.fac, Reindex.mapIso.inv.fac,
    Functor.Cleavage.reindex.map_fac_assoc, Reindex.mapIso.inv.fac]
  erw [← Category.assoc _ _ (F.toFunctor.map (χ₁.cartesianHom f x)),
    Reindex.mapIso.inv.fac, ← F.toFunctor.map_comp, ← F.toFunctor.map_comp,
    Functor.Cleavage.Reindex.compIsoApp.hom.fac]

/-- Inverse composition coherence for the indexed fiber action of a cartesian based functor. -/
theorem Indexed.explicit.naturalityIso.comp.inv
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : p₁.Fiber U) :
    (χ₂.toPseudofunctor.map ((𝟭 C).map g).op.toLoc).toFunctor.map
          ((Indexed.explicit.naturalityIso F χ₁ χ₂ f).inv.app x) ≫
        (Indexed.explicit.naturalityIso F χ₁ χ₂ g).inv.app
          ((χ₁.toPseudofunctor.map f.op.toLoc).toFunctor.obj x) ≫
        (F.fiberFunctor W).map
          ((χ₁.toPseudofunctor.mapCompOp f g).inv.toNatTrans.app x) =
      (χ₂.toPseudofunctor.mapCompOp'
          ((𝟭 C).map f) ((𝟭 C).map g) ((𝟭 C).map (g ≫ f))
          ((𝟭 C).map_comp g f).symm).inv.toNatTrans.app
            ((F.fiberFunctor U).obj x) ≫
        (Indexed.explicit.naturalityIso F χ₁ χ₂ (g ≫ f)).inv.app x := by
  rw [Indexed.explicit.mapCompOp'_eq]
  let a := Reindex.mapIso F χ₁ χ₂ (g ≫ f) x
  let b := Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x)
  let c := (F.fiberFunctor W).mapIso
    (Functor.Cleavage.Reindex.compIsoApp χ₁ f g x)
  let d := Reindex.mapIso F χ₁ χ₂ g ((χ₁.reindex f).obj x)
  let e := (χ₂.reindex g).mapIso (Reindex.mapIso F χ₁ χ₂ f x)
  have h : a.symm ≪≫ b = c ≪≫ d.symm ≪≫ e.symm := by
    apply Iso.ext
    have hc := Indexed.explicit.naturalityIso.comp.hom F χ₁ χ₂ f g x
    rw [Indexed.explicit.mapCompOp'_eq] at hc
    exact hc
  have hi := congrArg Iso.inv h
  change e.hom ≫ d.hom ≫ c.inv = b.inv ≫ a.hom
  simpa only [Iso.trans_inv, Iso.symm_inv, Category.assoc] using hi.symm

/-- The coherent indexed functor on fibers induced by a cartesian functor over a common base. -/
noncomputable def Indexed.explicit.functor
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage) :
    Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor (𝟭 C)
      χ₁.toPseudofunctor χ₂.toPseudofunctor where
  app U := F.fiberFunctor U
  naturality f := Indexed.explicit.naturalityIso F χ₁ χ₂ f
  naturality_id U x := Indexed.explicit.naturalityIso.id.hom F χ₁ χ₂ U x
  naturality_comp f g x := Indexed.explicit.naturalityIso.comp.hom F χ₁ χ₂ f g x

/-- Components of the indexed fiber action are the ordinary induced fiber functors. -/
@[simp]
theorem Indexed.explicit.functor.app
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage) (U : C) :
    (Indexed.explicit.functor F χ₁ χ₂).app U = F.fiberFunctor U := rfl

/-- Naturality of the indexed fiber action is the inverse-oriented cartesian reindexing
comparison. -/
@[simp]
theorem Indexed.explicit.functor.naturality
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) :
    (Indexed.explicit.functor F χ₁ χ₂).naturality f =
      (Reindex.natIso F χ₁ χ₂ f).symm := rfl

/-- Forward naturality components are inverse cartesian reindexing comparisons. -/
@[simp]
theorem Indexed.explicit.functor.naturality.hom.app
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    ((Indexed.explicit.functor F χ₁ χ₂).naturality f).hom.app x =
      (Reindex.mapIso F χ₁ χ₂ f x).inv := rfl

/-- Inverse naturality components are forward cartesian reindexing comparisons. -/
@[simp]
theorem Indexed.explicit.functor.naturality.inv.app
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    ((Indexed.explicit.functor F χ₁ χ₂).naturality f).inv.app x =
      (Reindex.mapIso F χ₁ χ₂ f x).hom := rfl

/-- Restricted-morphism transport through the indexed fiber action is the canonical
reindexing-conjugation formula. -/
@[simp]
theorem Indexed.explicit.functor.mapHom
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U₁ U₂ V : C} (f₁ : V ⟶ U₁) (f₂ : V ⟶ U₂)
    {x : p₁.Fiber U₁} {y : p₁.Fiber U₂}
    (φ :
      (χ₁.toPseudofunctor.map f₁.op.toLoc).toFunctor.obj x ⟶
        (χ₁.toPseudofunctor.map f₂.op.toLoc).toFunctor.obj y) :
    (Indexed.explicit.functor F χ₁ χ₂).mapHom f₁ f₂ φ =
      (Reindex.mapIso F χ₁ χ₂ f₁ x).hom ≫
        (F.fiberFunctor V).map φ ≫
        (Reindex.mapIso F χ₁ χ₂ f₂ y).inv := rfl

/-- Total-category readout of restricted-morphism transport through the explicit indexed fiber
action. -/
theorem Indexed.explicit.functor.mapHom.toTotal
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U₁ U₂ V : C} (f₁ : V ⟶ U₁) (f₂ : V ⟶ U₂)
    {x : p₁.Fiber U₁} {y : p₁.Fiber U₂}
    (φ :
      (χ₁.toPseudofunctor.map f₁.op.toLoc).toFunctor.obj x ⟶
        (χ₁.toPseudofunctor.map f₂.op.toLoc).toFunctor.obj y) :
    ((Indexed.explicit.functor F χ₁ χ₂).mapHom f₁ f₂ φ).1 =
      (Reindex.mapIso F χ₁ χ₂ f₁ x).hom.1 ≫
        ((F.fiberFunctor V).map φ).1 ≫
        (Reindex.mapIso F χ₁ χ₂ f₂ y).inv.1 := rfl

/-- The indexed fiber action of the identity cartesian based functor is the identity indexed
functor. -/
@[simp]
theorem Indexed.explicit.functor.id
    (χ : p₁.Cleavage) :
    Indexed.explicit.functor (CartesianBasedFunctor.id p₁) χ χ =
      Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.id
        χ.toPseudofunctor := by
  unfold Indexed.explicit.functor Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.id
  congr 1
  funext U V f
  apply Iso.ext
  apply NatTrans.ext
  funext x
  change (Reindex.mapIso (CartesianBasedFunctor.id p₁) χ χ f x).inv = 𝟙 _ ≫ 𝟙 _
  rw [Category.id_comp]
  apply Functor.Cleavage.cartesianHom.ext χ f
  change (Reindex.mapIso (CartesianBasedFunctor.id p₁) χ χ f x).inv.1 ≫
      χ.cartesianHom f x = 𝟙 _ ≫ χ.cartesianHom f x
  rw [Category.id_comp]
  exact Reindex.mapIso.inv.fac (CartesianBasedFunctor.id p₁) χ χ f x

/-- The indexed fiber action of a composite cartesian based functor is the composite of the
indexed fiber actions of its factors. -/
@[simp]
theorem Indexed.explicit.functor.comp
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    (F : CartesianBasedFunctor p₁ p₂)
    (G : CartesianBasedFunctor p₂ p₃)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage) (χ₃ : p₃.Cleavage) :
    Indexed.explicit.functor (F.comp G) χ₁ χ₃ =
      (Indexed.explicit.functor F χ₁ χ₂).comp
        (Indexed.explicit.functor G χ₂ χ₃) := by
  unfold Indexed.explicit.functor Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.comp
  congr 1
  funext U V f
  apply Iso.ext
  apply NatTrans.ext
  funext x
  change p₁.Fiber U at x
  change (Reindex.mapIso (F.comp G) χ₁ χ₃ f x).inv =
    𝟙 _ ≫ (G.fiberFunctor V).map (Reindex.mapIso F χ₁ χ₂ f x).inv ≫
      𝟙 _ ≫ (Reindex.mapIso G χ₂ χ₃ f ((F.fiberFunctor U).obj x)).inv ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  apply Functor.Cleavage.cartesianHom.ext χ₃ f
  change (Reindex.mapIso (F.comp G) χ₁ χ₃ f x).inv.1 ≫
      χ₃.cartesianHom f ((G.fiberFunctor U).obj ((F.fiberFunctor U).obj x)) =
    (G.toFunctor.map (Reindex.mapIso F χ₁ χ₂ f x).inv.1 ≫
      (Reindex.mapIso G χ₂ χ₃ f ((F.fiberFunctor U).obj x)).inv.1) ≫
      χ₃.cartesianHom f ((G.fiberFunctor U).obj ((F.fiberFunctor U).obj x))
  rw [Category.assoc, Reindex.mapIso.inv.fac, ← G.toFunctor.map_comp,
    Reindex.mapIso.inv.fac]
  exact Reindex.mapIso.inv.fac (F.comp G) χ₁ χ₃ f x

/-- Fiberwise fully faithful component functors make the indexed fiber action fiberwise fully
faithful. -/
theorem Indexed.explicit.functor.fiberwiseFullyFaithful
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    (h : ∀ U : C, Nonempty (F.fiberFunctor U).FullyFaithful) :
    (Indexed.explicit.functor F χ₁ χ₂).FiberwiseFullyFaithful := by
  constructor
  · intro U
    obtain ⟨hU⟩ := h U
    exact hU.full
  · intro U
    obtain ⟨hU⟩ := h U
    exact hU.faithful

/-- Equivalences on all fibers make the explicit-cleavage indexed fiber action a fiberwise
equivalence. -/
theorem Indexed.explicit.functor.fiberwiseEquivalence
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    (h : ∀ U : C, (F.fiberFunctor U).IsEquivalence) :
    (Indexed.explicit.functor F χ₁ χ₂).FiberwiseEquivalence := by
  exact ⟨h⟩

/-- A possibly universe-changing equivalence over the base induces a fiberwise-equivalence
indexed functor. -/
instance Indexed.explicit.functor.fiberwiseEquivalence.ofBasedEquivalence
    (F : CartesianBasedFunctor p₁ p₂)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    [F.toBasedFunctor.IsEquivalence] :
    (Indexed.explicit.functor F χ₁ χ₂).FiberwiseEquivalence := by
  obtain ⟨e⟩ := (inferInstance : F.toBasedFunctor.IsEquivalence).nonempty
  refine ⟨fun U ↦ ?_⟩
  exact Functor.IsEquivalence.mk' (e.inverse.fiberFunctor U)
    ((BasedCategory.fiberFunctor (BasedCategory.ofFunctor p₁)
      (BasedCategory.ofFunctor p₁) U).mapIso e.unitIso)
    ((BasedCategory.fiberFunctor (BasedCategory.ofFunctor p₂)
      (BasedCategory.ofFunctor p₂) U).mapIso e.counitIso)

end CartesianBasedFunctor

end CategoryTheory
