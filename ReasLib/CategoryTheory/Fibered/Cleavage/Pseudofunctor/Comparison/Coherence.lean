module

public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Comparison.Basic

/-!
# Coherence of change-of-cleavage pseudofunctor comparisons

The canonical comparisons between fiber pseudofunctors are compatible with identity,
composition, and reversal of cleavages. Direct component formulas keep downstream arguments
at the reindexing level.
-/

@[expose] public section

universe vC vS uC uS

namespace CategoryTheory

open Bicategory Functor Opposite
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace Functor.Cleavage

variable {p : S ⥤ C}

/-- Comparing a cleavage with itself gives the identity strong transformation. -/
@[simp]
theorem toPseudofunctor.uniqueStrongTrans.self
    (chi : p.Cleavage) :
    toPseudofunctor.uniqueStrongTrans chi chi =
      Pseudofunctor.StrongTrans.id chi.toPseudofunctor := by
  change (Indexed.comparison chi chi).toStrongTrans = _
  rw [Indexed.comparison.self]
  rfl

/-- Canonical change-of-cleavage strong transformations compose transitively. -/
@[simp]
theorem toPseudofunctor.uniqueStrongTrans.vcomp
    (chi₁ chi₂ chi₃ : p.Cleavage) :
    Pseudofunctor.StrongTrans.vcomp
        (toPseudofunctor.uniqueStrongTrans chi₁ chi₂)
        (toPseudofunctor.uniqueStrongTrans chi₂ chi₃) =
      toPseudofunctor.uniqueStrongTrans chi₁ chi₃ := by
  change Pseudofunctor.StrongTrans.vcomp
      (Indexed.comparison chi₁ chi₂).toStrongTrans
      (Indexed.comparison chi₂ chi₃).toStrongTrans =
    (Indexed.comparison chi₁ chi₃).toStrongTrans
  rw [← Indexed.comparison.trans chi₁ chi₂ chi₃]
  rfl

private theorem uniqueEquivalence_inverse_naturality
    (chi₁ chi₂ : p.Cleavage)
    {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) :
    (toPseudofunctor.uniqueEquivalence chi₁ chi₂).inv.naturality f =
      (toPseudofunctor.uniqueStrongTrans chi₂ chi₁).naturality f := by
  apply Iso.ext
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  change (𝟙 _ ≫
    (𝟙 _ ≫ (chi₂.reindex f.as.unop).map (𝟙 _ ≫ 𝟙 _) ≫
      𝟙 _ ≫ (Reindex.uniqueIsoApp chi₁ chi₂ f.as.unop x).inv) ≫
    𝟙 _) ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  rfl

/-- The inverse transformation in the canonical change-of-cleavage equivalence is the
canonical comparison in the reverse direction. -/
@[simp]
theorem toPseudofunctor.uniqueEquivalence.inv
    (chi₁ chi₂ : p.Cleavage) :
    (toPseudofunctor.uniqueEquivalence chi₁ chi₂).inv =
      toPseudofunctor.uniqueStrongTrans chi₂ chi₁ := by
  change Pseudofunctor.StrongTrans.mk _ _ _ _ _ =
    Pseudofunctor.StrongTrans.mk _ _ _ _ _
  congr 1
  funext a b f
  exact uniqueEquivalence_inverse_naturality chi₁ chi₂ f

/-- The indexed presentation of the inverse canonical pseudofunctor equivalence is the reverse
change-of-cleavage comparison. -/
@[simp]
theorem toPseudofunctor.uniqueEquivalence.inv.toIndexedFunctor
    (chi₁ chi₂ : p.Cleavage) :
    (toPseudofunctor.uniqueEquivalence chi₁ chi₂).inv.toIndexedFunctor =
      Indexed.comparison chi₂ chi₁ := by
  rw [toPseudofunctor.uniqueEquivalence.inv]
  rfl

/-- The forward component of the canonical change-of-cleavage equivalence is the identity
functor on the common fiber. -/
@[simp]
theorem toPseudofunctor.uniqueEquivalence.hom.app
    (chi₁ chi₂ : p.Cleavage) (a : LocallyDiscrete Cᵒᵖ) :
    (toPseudofunctor.uniqueEquivalence chi₁ chi₂).hom.app a =
      𝟙 (chi₁.toPseudofunctor.obj a) := by
  rw [toPseudofunctor.uniqueEquivalence.hom]
  rfl

/-- The inverse component of the canonical change-of-cleavage equivalence is the identity
functor on the common fiber. -/
@[simp]
theorem toPseudofunctor.uniqueEquivalence.inv.app
    (chi₁ chi₂ : p.Cleavage) (a : LocallyDiscrete Cᵒᵖ) :
    (toPseudofunctor.uniqueEquivalence chi₁ chi₂).inv.app a =
      𝟙 (chi₂.toPseudofunctor.obj a) := by
  rw [toPseudofunctor.uniqueEquivalence.inv]
  rfl

/-- Objectwise, forward naturality of the canonical pseudofunctor equivalence is the
canonical reindexing comparison. -/
@[simp]
theorem toPseudofunctor.uniqueEquivalence.forward.naturality.hom.app
    (chi₁ chi₂ : p.Cleavage)
    {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (x : Fiber p (unop a.as)) :
    ((toPseudofunctor.uniqueEquivalence chi₁ chi₂).hom.naturality f).hom.toNatTrans.app x =
      (Reindex.uniqueIsoApp chi₁ chi₂ f.as.unop x).hom := by
  rfl

/-- Objectwise, inverse naturality of the forward transformation is the inverse canonical
reindexing comparison. -/
@[simp]
theorem toPseudofunctor.uniqueEquivalence.forward.naturality.inv.app
    (chi₁ chi₂ : p.Cleavage)
    {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (x : Fiber p (unop a.as)) :
    ((toPseudofunctor.uniqueEquivalence chi₁ chi₂).hom.naturality f).inv.toNatTrans.app x =
      (Reindex.uniqueIsoApp chi₁ chi₂ f.as.unop x).inv := by
  rfl

/-- Objectwise, naturality of the inverse transformation is the canonical reindexing
comparison in the reverse direction. -/
@[simp]
theorem toPseudofunctor.uniqueEquivalence.inverse.naturality.hom.app
    (chi₁ chi₂ : p.Cleavage)
    {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (x : Fiber p (unop a.as)) :
    ((toPseudofunctor.uniqueEquivalence chi₁ chi₂).inv.naturality f).hom.toNatTrans.app x =
      (Reindex.uniqueIsoApp chi₂ chi₁ f.as.unop x).hom := by
  rw [uniqueEquivalence_inverse_naturality chi₁ chi₂ f]
  rfl

/-- Objectwise, inverse naturality of the inverse transformation is the inverse canonical
reindexing comparison in the reverse direction. -/
@[simp]
theorem toPseudofunctor.uniqueEquivalence.inverse.naturality.inv.app
    (chi₁ chi₂ : p.Cleavage)
    {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b)
    (x : Fiber p (unop a.as)) :
    ((toPseudofunctor.uniqueEquivalence chi₁ chi₂).inv.naturality f).inv.toNatTrans.app x =
      (Reindex.uniqueIsoApp chi₂ chi₁ f.as.unop x).inv := by
  rw [uniqueEquivalence_inverse_naturality chi₁ chi₂ f]
  rfl

/-- The canonical pseudofunctor equivalence from a cleavage to itself is the identity
equivalence. -/
@[simp]
theorem toPseudofunctor.uniqueEquivalence.self
    (chi : p.Cleavage) :
    toPseudofunctor.uniqueEquivalence chi chi =
      Bicategory.Equivalence.id chi.toPseudofunctor := by
  have hh : toPseudofunctor.uniqueStrongTrans chi chi =
      Pseudofunctor.StrongTrans.id chi.toPseudofunctor :=
    toPseudofunctor.uniqueStrongTrans.self chi
  have hi : (toPseudofunctor.uniqueEquivalence chi chi).inv =
      Pseudofunctor.StrongTrans.id chi.toPseudofunctor :=
    (toPseudofunctor.uniqueEquivalence.inv chi chi).trans hh
  have hIso {η θ η' θ' : chi.toPseudofunctor ⟶ chi.toPseudofunctor}
      (hη : η = η') (hθ : θ = θ') (e : η ≅ θ) (e' : η' ≅ θ')
      (h : HEq (fun a ↦ e.hom.as.app a) (fun a ↦ e'.hom.as.app a)) : HEq e e' := by
    cases hη
    cases hθ
    apply heq_of_eq
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro a
    exact congrFun (eq_of_heq h) a
  change Bicategory.Equivalence.mk _ _ _ _ _ =
    Bicategory.Equivalence.mk _ _ _ _ _
  congr 1
  · apply hIso rfl (congrArg₂ Pseudofunctor.StrongTrans.vcomp hh hi)
    apply heq_of_eq
    funext a
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _
  · apply hIso (congrArg₂ Pseudofunctor.StrongTrans.vcomp hi hh) rfl
    apply heq_of_eq
    funext a
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _
  · apply proof_irrel_heq

/-- Reversing the canonical pseudofunctor equivalence exchanges the two cleavages. -/
@[simp]
theorem toPseudofunctor.uniqueEquivalence.symm
    (chi₁ chi₂ : p.Cleavage) :
    (toPseudofunctor.uniqueEquivalence chi₁ chi₂).symm =
      toPseudofunctor.uniqueEquivalence chi₂ chi₁ := by
  have hh : (toPseudofunctor.uniqueEquivalence chi₁ chi₂).symm.hom =
      (toPseudofunctor.uniqueEquivalence chi₂ chi₁).hom := by
    change (toPseudofunctor.uniqueEquivalence chi₁ chi₂).inv = _
    rw [toPseudofunctor.uniqueEquivalence.inv,
      toPseudofunctor.uniqueEquivalence.hom]
  have hi : (toPseudofunctor.uniqueEquivalence chi₁ chi₂).symm.inv =
      (toPseudofunctor.uniqueEquivalence chi₂ chi₁).inv := by
    change (toPseudofunctor.uniqueEquivalence chi₁ chi₂).hom = _
    rw [toPseudofunctor.uniqueEquivalence.hom,
      toPseudofunctor.uniqueEquivalence.inv]
  have hIsoL {η θ η' θ' : chi₂.toPseudofunctor ⟶ chi₂.toPseudofunctor}
      (hη : η = η') (hθ : θ = θ') (e : η ≅ θ) (e' : η' ≅ θ')
      (h : HEq (fun a ↦ e.hom.as.app a) (fun a ↦ e'.hom.as.app a)) : HEq e e' := by
    cases hη
    cases hθ
    apply heq_of_eq
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro a
    exact congrFun (eq_of_heq h) a
  have hIsoR {η θ η' θ' : chi₁.toPseudofunctor ⟶ chi₁.toPseudofunctor}
      (hη : η = η') (hθ : θ = θ') (e : η ≅ θ) (e' : η' ≅ θ')
      (h : HEq (fun a ↦ e.hom.as.app a) (fun a ↦ e'.hom.as.app a)) : HEq e e' := by
    cases hη
    cases hθ
    apply heq_of_eq
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro a
    exact congrFun (eq_of_heq h) a
  change Bicategory.Equivalence.mk _ _ _ _ _ =
    Bicategory.Equivalence.mk _ _ _ _ _
  congr 1
  · refine hIsoL
      (η := 𝟙 chi₂.toPseudofunctor)
      (θ := (toPseudofunctor.uniqueEquivalence chi₁ chi₂).inv ≫
        (toPseudofunctor.uniqueEquivalence chi₁ chi₂).hom)
      (η' := 𝟙 chi₂.toPseudofunctor)
      (θ' := (toPseudofunctor.uniqueEquivalence chi₂ chi₁).hom ≫
        (toPseudofunctor.uniqueEquivalence chi₂ chi₁).inv)
      rfl (congrArg₂ Pseudofunctor.StrongTrans.vcomp hh hi)
      (e := (toPseudofunctor.uniqueEquivalence chi₁ chi₂).counit.symm)
      (e' := (toPseudofunctor.uniqueEquivalence chi₂ chi₁).unit) ?_
    apply heq_of_eq
    funext a
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    change (ρ_ (𝟙 (chi₂.toPseudofunctor.obj a))).inv.toNatTrans.app x ≫
      (𝟙 (chi₂.toPseudofunctor.obj a) ◁
        (𝟙 (𝟙 (chi₂.toPseudofunctor.obj a)))).toNatTrans.app x = _
    simp
    change 𝟙 x =
      ((toPseudofunctor.uniquePointwiseEquivalence chi₂ chi₁).unit a).hom.toNatTrans.app x
    simp [toPseudofunctor.uniquePointwiseEquivalence,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.unit,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.onHom,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.ofComponents,
      Bicategory.Equivalence.OnHom.changeHom,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.ofComponents.unit,
      Bicategory.Equivalence.OnHom.changeHom.unitIso,
      Iso.trans_hom, whiskerRightIso_hom,
      Bicategory.Equivalence.OnHom.ofEquivalence,
      Bicategory.Equivalence.id]
    change 𝟙 x = 𝟙 x ≫ 𝟙 x
    simp
  · refine hIsoR
      (η := (toPseudofunctor.uniqueEquivalence chi₁ chi₂).hom ≫
        (toPseudofunctor.uniqueEquivalence chi₁ chi₂).inv)
      (θ := 𝟙 chi₁.toPseudofunctor)
      (η' := (toPseudofunctor.uniqueEquivalence chi₂ chi₁).inv ≫
        (toPseudofunctor.uniqueEquivalence chi₂ chi₁).hom)
      (θ' := 𝟙 chi₁.toPseudofunctor)
      (congrArg₂ Pseudofunctor.StrongTrans.vcomp hi hh) rfl
      (e := (toPseudofunctor.uniqueEquivalence chi₁ chi₂).unit.symm)
      (e' := (toPseudofunctor.uniqueEquivalence chi₂ chi₁).counit) ?_
    apply heq_of_eq
    funext a
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    change (𝟙 (𝟙 (chi₁.toPseudofunctor.obj a)) ▷
        (𝟙 (chi₁.toPseudofunctor.obj a))).toNatTrans.app x ≫
      (ρ_ (𝟙 (chi₁.toPseudofunctor.obj a))).hom.toNatTrans.app x = _
    simp
    change 𝟙 x =
      ((toPseudofunctor.uniquePointwiseEquivalence chi₂ chi₁).counit a).hom.toNatTrans.app x
    simp [toPseudofunctor.uniquePointwiseEquivalence,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.counit,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.onHom,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.ofComponents,
      Bicategory.Equivalence.OnHom.changeHom,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.ofComponents.counit,
      Bicategory.Equivalence.OnHom.changeHom.counitIso,
      Iso.trans_hom, whiskerLeftIso_hom,
      Bicategory.Equivalence.OnHom.ofEquivalence,
      Bicategory.Equivalence.id]
    change 𝟙 x = 𝟙 x ≫ 𝟙 x
    simp
  · apply proof_irrel_heq

/-- Canonical change-of-cleavage pseudofunctor equivalences compose transitively. -/
@[simp]
theorem toPseudofunctor.uniqueEquivalence.trans
    (chi₁ chi₂ chi₃ : p.Cleavage) :
    (toPseudofunctor.uniqueEquivalence chi₁ chi₂).trans
        (toPseudofunctor.uniqueEquivalence chi₂ chi₃) =
      toPseudofunctor.uniqueEquivalence chi₁ chi₃ := by
  have hh : (toPseudofunctor.uniqueEquivalence chi₁ chi₂).hom ≫
      (toPseudofunctor.uniqueEquivalence chi₂ chi₃).hom =
      (toPseudofunctor.uniqueEquivalence chi₁ chi₃).hom := by
    simp only [toPseudofunctor.uniqueEquivalence.hom]
    exact toPseudofunctor.uniqueStrongTrans.vcomp chi₁ chi₂ chi₃
  have hi : (toPseudofunctor.uniqueEquivalence chi₂ chi₃).inv ≫
      (toPseudofunctor.uniqueEquivalence chi₁ chi₂).inv =
      (toPseudofunctor.uniqueEquivalence chi₁ chi₃).inv := by
    simp only [toPseudofunctor.uniqueEquivalence.inv]
    exact toPseudofunctor.uniqueStrongTrans.vcomp chi₃ chi₂ chi₁
  have hIsoL {η θ η' θ' : chi₁.toPseudofunctor ⟶ chi₁.toPseudofunctor}
      (hη : η = η') (hθ : θ = θ') (e : η ≅ θ) (e' : η' ≅ θ')
      (h : HEq (fun a ↦ e.hom.as.app a) (fun a ↦ e'.hom.as.app a)) : HEq e e' := by
    cases hη
    cases hθ
    apply heq_of_eq
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro a
    exact congrFun (eq_of_heq h) a
  have hIsoR {η θ η' θ' : chi₃.toPseudofunctor ⟶ chi₃.toPseudofunctor}
      (hη : η = η') (hθ : θ = θ') (e : η ≅ θ) (e' : η' ≅ θ')
      (h : HEq (fun a ↦ e.hom.as.app a) (fun a ↦ e'.hom.as.app a)) : HEq e e' := by
    cases hη
    cases hθ
    apply heq_of_eq
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro a
    exact congrFun (eq_of_heq h) a
  change Bicategory.Equivalence.mk _ _ _ _ _ =
    Bicategory.Equivalence.mk _ _ _ _ _
  congr 1
  · apply hIsoL rfl (congrArg₂ Pseudofunctor.StrongTrans.vcomp hh hi)
    apply heq_of_eq
    funext a
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    dsimp [Bicategory.Equivalence.trans.unitIso, bicategoricalIsoComp,
      BicategoricalCoherence.refl, BicategoricalCoherence.whiskerLeft,
      BicategoricalCoherence.whiskerRight, BicategoricalCoherence.tensorRight,
      BicategoricalCoherence.tensorRight', BicategoricalCoherence.left,
      BicategoricalCoherence.left', BicategoricalCoherence.right,
      BicategoricalCoherence.right', BicategoricalCoherence.assoc,
      BicategoricalCoherence.assoc',
      Pseudofunctor.StrongTrans.PointwiseEquivalence.inverse,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.invApp,
      toPseudofunctor.uniqueEquivalence, toPseudofunctor.uniquePointwiseEquivalence,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.toEquivalence,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.unitIso,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.unit,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.onHom,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.ofComponents,
      Bicategory.Equivalence.OnHom.changeHom,
      Bicategory.Equivalence.OnHom.changeHom.unitIso,
      Bicategory.Equivalence.OnHom.ofEquivalence, Bicategory.Equivalence.id]
    simp [Bicategory.Equivalence.OnHom.changeHom.unitIso,
      Bicategory.Equivalence.OnHom.changeHom.counitIso,
      Bicategory.Equivalence.OnHom.ofEquivalence,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.invApp,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.onHom,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.ofComponents,
      Bicategory.Equivalence.OnHom.changeHom,
      Cat.Hom.toNatTrans_id]
    change (𝟙 x ≫ 𝟙 x) ≫ 𝟙 x ≫ 𝟙 x ≫ (𝟙 x ≫ 𝟙 x) ≫ 𝟙 x ≫ 𝟙 x =
      𝟙 x ≫ 𝟙 x
    simp only [Category.id_comp]
  · apply hIsoR (congrArg₂ Pseudofunctor.StrongTrans.vcomp hi hh) rfl
    apply heq_of_eq
    funext a
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    dsimp [Bicategory.Equivalence.trans.counitIso, bicategoricalIsoComp,
      BicategoricalCoherence.refl, BicategoricalCoherence.whiskerLeft,
      BicategoricalCoherence.whiskerRight, BicategoricalCoherence.tensorRight,
      BicategoricalCoherence.tensorRight', BicategoricalCoherence.left,
      BicategoricalCoherence.left', BicategoricalCoherence.right,
      BicategoricalCoherence.right', BicategoricalCoherence.assoc,
      BicategoricalCoherence.assoc',
      Pseudofunctor.StrongTrans.PointwiseEquivalence.inverse,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.invApp,
      toPseudofunctor.uniqueEquivalence, toPseudofunctor.uniquePointwiseEquivalence,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.toEquivalence,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.counitIso,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.counit,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.onHom,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.ofComponents,
      Bicategory.Equivalence.OnHom.changeHom,
      Bicategory.Equivalence.OnHom.changeHom.counitIso,
      Bicategory.Equivalence.OnHom.ofEquivalence, Bicategory.Equivalence.id]
    simp [Bicategory.Equivalence.OnHom.changeHom.unitIso,
      Bicategory.Equivalence.OnHom.changeHom.counitIso,
      Bicategory.Equivalence.OnHom.ofEquivalence,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.invApp,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.onHom,
      Pseudofunctor.StrongTrans.PointwiseEquivalence.ofComponents,
      Bicategory.Equivalence.OnHom.changeHom,
      Cat.Hom.toNatTrans_id]
    change 𝟙 x ≫ 𝟙 x ≫ (𝟙 x ≫ 𝟙 x) ≫ 𝟙 x ≫ 𝟙 x ≫ 𝟙 x =
      𝟙 x ≫ 𝟙 x
    simp only [Category.id_comp]
  · apply proof_irrel_heq

end Functor.Cleavage

end CategoryTheory
