module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.DescentData.Explicit

/-!
# Selected-cleavage descent-data transport

This module specializes explicit-cleavage transport to the cleavages selected by
`Functor.Cleavage.ofIsFibered`, and provides the fixed-owner equivalence API.
-/

@[expose] public section

universe t uC vC uS₁ vS₁ uS₂ vS₂ uS₃ vS₃

namespace CategoryTheory

open Functor Opposite
open scoped CategoryTheory.Bicategory

namespace CartesianBasedFunctor.Descent.chosen

variable {C : Type uC} [Category.{vC} C]
variable {S₁ : Type uS₁} {S₂ : Type uS₂}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}
variable {ι : Type t} {S : C} {X : ι → C} (a : ∀ i, X i ⟶ S)

/-- The selected-cleavage descent-data functor induced by a cartesian functor between fibred
projections. -/
noncomputable def functor
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered] :
    (fiberPseudofunctor p₁).DescentData a ⥤
      (fiberPseudofunctor p₂).DescentData a :=
  (Indexed.chosen.functor F).mapDescentData a

/-- The selected-cleavage descent-data functor acts on objects componentwise through the fiber
functors. -/
@[simp]
theorem functor.obj
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (D : (fiberPseudofunctor p₁).DescentData a) (i : ι) :
    ((functor a F).obj D).obj i =
      (F.fiberFunctor (X i)).obj (D.obj i) := rfl

/-- The selected-cleavage descent-data functor transports overlap morphisms by the selected
reindexing conjugation. -/
@[simp]
theorem functor.obj.hom
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (D : (fiberPseudofunctor p₁).DescentData a)
    ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ a i₁ = q) (hf₂ : f₂ ≫ a i₂ = q) :
    ((functor a F).obj D).hom
        q f₁ f₂ hf₁ hf₂ =
      (Reindex.mapIso F
        (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂)
        f₁ (D.obj i₁)).hom ≫
        (F.fiberFunctor Y).map (D.hom q f₁ f₂ hf₁ hf₂) ≫
      (Reindex.mapIso F
        (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂)
        f₂ (D.obj i₂)).inv := rfl

/-- Total-category readout of the selected-cleavage overlap-morphism computation. -/
@[simp]
theorem functor.obj.hom.val
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (D : (fiberPseudofunctor p₁).DescentData a)
    ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ a i₁ = q) (hf₂ : f₂ ≫ a i₂ = q) :
    (((functor a F).obj D).hom
        q f₁ f₂ hf₁ hf₂).1 =
      (Reindex.mapIso F
        (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂)
        f₁ (D.obj i₁)).hom.1 ≫
        ((F.fiberFunctor Y).map (D.hom q f₁ f₂ hf₁ hf₂)).1 ≫
      (Reindex.mapIso F
        (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂)
        f₂ (D.obj i₂)).inv.1 := rfl

/-- The selected-cleavage descent-data functor acts on morphisms componentwise through the fiber
functors. -/
@[simp]
theorem functor.map.hom
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    {D₁ D₂ : (fiberPseudofunctor p₁).DescentData a}
    (φ : D₁ ⟶ D₂) (i : ι) :
    ((functor a F).map φ).hom i =
      (F.fiberFunctor (X i)).map (φ.hom i) := rfl

/-- Total-category readout of the selected-cleavage descent-morphism computation. -/
@[simp]
theorem functor.map.hom.val
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    {D₁ D₂ : (fiberPseudofunctor p₁).DescentData a}
    (φ : D₁ ⟶ D₂) (i : ι) :
    (((functor a F).map φ).hom i).1 =
      ((F.fiberFunctor (X i)).map (φ.hom i)).1 := rfl

private theorem descentData_ext
    {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vS₁, uS₁}} {D E : P.DescentData a}
    (hobj : D.obj = E.obj) (hhom : HEq D.hom E.hom) : D = E := by
  cases D
  cases E
  cases hobj
  cases hhom
  rfl

private theorem descentHom_hext
    {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vS₁, uS₁}}
    {D₁ D₂ E₁ E₂ : P.DescentData a}
    (h₁ : D₁ = E₁) (h₂ : D₂ = E₂) {φ : D₁ ⟶ D₂} {ψ : E₁ ⟶ E₂}
    (hhom : HEq φ.hom ψ.hom) : HEq φ ψ := by
  cases h₁
  cases h₂
  exact heq_of_eq (Pseudofunctor.DescentData.Hom.ext (eq_of_heq hhom))

set_option backward.isDefEq.respectTransparency false in
private theorem identity_reindex_mapIso
    (χ : p₁.Cleavage) {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    Reindex.mapIso (CartesianBasedFunctor.id p₁) χ χ f x =
      Iso.refl ((χ.reindex f).obj x) := by
  apply Iso.ext
  apply Functor.Fiber.hom_ext
  letI := Cleavage.cartesianHom.isStronglyCartesian χ f x
  letI := (Reindex.mapIso (CartesianBasedFunctor.id p₁) χ χ f x).hom.2
  letI : p₁.IsHomLift (𝟙 V) (𝟙 ((χ.reindex f).obj x).1) :=
    IsHomLift.id ((χ.reindex f).obj x).2
  apply Functor.IsStronglyCartesian.ext p₁ f (χ.cartesianHom f x) (𝟙 V)
  change (Reindex.mapIso (CartesianBasedFunctor.id p₁) χ χ f x).hom.1 ≫
      χ.cartesianHom f x = 𝟙 _ ≫ χ.cartesianHom f x
  exact (Reindex.mapIso.hom.fac (CartesianBasedFunctor.id p₁) χ χ f x).trans
    (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem composite_reindex_mapIso
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    (F : CartesianBasedFunctor p₁ p₂) (G : CartesianBasedFunctor p₂ p₃)
    (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage) (χ₃ : p₃.Cleavage)
    {U V : C} (f : V ⟶ U) (x : p₁.Fiber U) :
    Reindex.mapIso (F.comp G) χ₁ χ₃ f x =
      Reindex.mapIso G χ₂ χ₃ f ((F.fiberFunctor U).obj x) ≪≫
        (G.fiberFunctor V).mapIso (Reindex.mapIso F χ₁ χ₂ f x) := by
  apply Iso.ext
  apply Functor.Fiber.hom_ext
  letI : p₃.IsStronglyCartesian f ((F.comp G).toFunctor.map (χ₁.cartesianHom f x)) :=
    Map.stronglyCartesianOfLift (F.comp G) f (χ₁.cartesianHom f x)
      (Cleavage.cartesianHom.isStronglyCartesian χ₁ f x)
  letI := (Reindex.mapIso (F.comp G) χ₁ χ₃ f x).hom.2
  letI := ((Reindex.mapIso G χ₂ χ₃ f ((F.fiberFunctor U).obj x)).hom ≫
    (G.fiberFunctor V).map (Reindex.mapIso F χ₁ χ₂ f x).hom).2
  apply Functor.IsStronglyCartesian.ext p₃ f
    ((F.comp G).toFunctor.map (χ₁.cartesianHom f x)) (𝟙 V)
  change (Reindex.mapIso (F.comp G) χ₁ χ₃ f x).hom.1 ≫
      (F.comp G).toFunctor.map (χ₁.cartesianHom f x) =
    ((Reindex.mapIso G χ₂ χ₃ f ((F.fiberFunctor U).obj x)).hom.1 ≫
      G.toFunctor.map (Reindex.mapIso F χ₁ χ₂ f x).hom.1) ≫
        G.toFunctor.map (F.toFunctor.map (χ₁.cartesianHom f x))
  rw [Reindex.mapIso.hom.fac, Category.assoc, ← G.toFunctor.map_comp,
    Reindex.mapIso.hom.fac, Reindex.mapIso.hom.fac]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The selected-cleavage descent-data functor of the identity cartesian based functor is the
identity functor. -/
@[simp]
theorem functor.id [p₁.IsFibered] :
    functor a (CartesianBasedFunctor.id p₁) =
      𝟭 ((fiberPseudofunctor p₁).DescentData a) := by
  have hobj (D : (fiberPseudofunctor p₁).DescentData a) :
      (functor a (CartesianBasedFunctor.id p₁)).obj D = D := by
    refine descentData_ext a rfl ?_
    apply heq_of_eq
    funext Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    change (Reindex.mapIso (CartesianBasedFunctor.id p₁)
        (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₁) f₁ (D.obj i₁)).hom ≫
      D.hom q f₁ f₂ hf₁ hf₂ ≫
        (Reindex.mapIso (CartesianBasedFunctor.id p₁)
          (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₁) f₂ (D.obj i₂)).inv = _
    rw [identity_reindex_mapIso, identity_reindex_mapIso]
    erw [Category.id_comp, Category.comp_id]
  exact Functor.hext hobj (fun D₁ D₂ φ ↦
    descentHom_hext a (hobj D₁) (hobj D₂) (HEq.refl _))

set_option backward.isDefEq.respectTransparency false in
/-- The selected-cleavage descent-data functor of a composite cartesian based functor is
successive transport through its factors. -/
@[simp]
theorem functor.comp
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    (F : CartesianBasedFunctor p₁ p₂)
    (G : CartesianBasedFunctor p₂ p₃)
    [p₁.IsFibered] [p₂.IsFibered] [p₃.IsFibered] :
    functor a (F.comp G) =
      functor a F ⋙
        functor a G := by
  have hobj (D : (fiberPseudofunctor p₁).DescentData a) :
      (functor a (F.comp G)).obj D = (functor a F ⋙ functor a G).obj D := by
    refine descentData_ext a rfl ?_
    apply heq_of_eq
    funext Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    change (Reindex.mapIso (F.comp G)
        (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₃) f₁ (D.obj i₁)).hom ≫
        (G.fiberFunctor Y).map ((F.fiberFunctor Y).map (D.hom q f₁ f₂ hf₁ hf₂)) ≫
        (Reindex.mapIso (F.comp G)
          (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₃) f₂ (D.obj i₂)).inv =
      (Reindex.mapIso G (Cleavage.ofIsFibered p₂) (Cleavage.ofIsFibered p₃)
        f₁ ((F.fiberFunctor (X i₁)).obj (D.obj i₁))).hom ≫
        (G.fiberFunctor Y).map
          ((Reindex.mapIso F (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂)
              f₁ (D.obj i₁)).hom ≫
            (F.fiberFunctor Y).map (D.hom q f₁ f₂ hf₁ hf₂) ≫
              (Reindex.mapIso F (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂)
                f₂ (D.obj i₂)).inv) ≫
        (Reindex.mapIso G (Cleavage.ofIsFibered p₂) (Cleavage.ofIsFibered p₃)
          f₂ ((F.fiberFunctor (X i₂)).obj (D.obj i₂))).inv
    rw [composite_reindex_mapIso F G (Cleavage.ofIsFibered p₁)
      (Cleavage.ofIsFibered p₂) (Cleavage.ofIsFibered p₃) f₁ (D.obj i₁),
      composite_reindex_mapIso F G (Cleavage.ofIsFibered p₁)
        (Cleavage.ofIsFibered p₂) (Cleavage.ofIsFibered p₃) f₂ (D.obj i₂)]
    simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv]
    erw [(G.fiberFunctor Y).map_comp, (G.fiberFunctor Y).map_comp]
    simp only [Category.assoc]
  exact Functor.hext hobj (fun D₁ D₂ φ ↦
    descentHom_hext a (hobj D₁) (hobj D₂) (HEq.refl _))

/-- Canonical descent commutes with the selected-cleavage descent-data functor. -/
noncomputable def comparisonIso
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered] :
    (fiberPseudofunctor p₁).toDescentData a ⋙
        functor a F ≅
      F.fiberFunctor S ⋙
        (fiberPseudofunctor p₂).toDescentData a :=
  Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.Canonical.Comparison.iso
    (Indexed.chosen.functor F) a

/-- Components of the selected-cleavage canonical-descent comparison are inverse selected
reindexing comparisons. -/
@[simp]
theorem comparisonIso.hom.component
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (x : p₁.Fiber S) (i : ι) :
    ((comparisonIso a F).hom.app x).hom i =
      (Reindex.mapIso F
        (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂)
        (a i) x).inv := rfl

/-- Total-category readout of a forward selected-cleavage canonical-descent comparison
component. -/
@[simp]
theorem comparisonIso.hom.component.val
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (x : p₁.Fiber S) (i : ι) :
    (((comparisonIso a F).hom.app x).hom i).1 =
      (Reindex.mapIso F
        (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂)
        (a i) x).inv.1 := rfl

/-- Inverse components of the selected-cleavage canonical-descent comparison are forward
selected reindexing comparisons. -/
@[simp]
theorem comparisonIso.inv.component
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (x : p₁.Fiber S) (i : ι) :
    ((comparisonIso a F).inv.app x).hom i =
      (Reindex.mapIso F
        (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂)
        (a i) x).hom := rfl

/-- Total-category readout of an inverse selected-cleavage canonical-descent comparison
component. -/
@[simp]
theorem comparisonIso.inv.component.val
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (x : p₁.Fiber S) (i : ι) :
    (((comparisonIso a F).inv.app x).hom i).1 =
      (Reindex.mapIso F
        (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂)
        (a i) x).hom.1 := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Fiberwise full faithfulness makes the selected-cleavage descent-data functor fully
faithful. -/
theorem functor.fullyFaithful
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (h : ∀ U : C, Nonempty (F.fiberFunctor U).FullyFaithful) :
    Nonempty (functor a F).FullyFaithful := by
  classical
  let hF (U : C) := Classical.choice (h U)
  let preimage {D₁ D₂ : (fiberPseudofunctor p₁).DescentData a}
      (ψ : (functor a F).obj D₁ ⟶ (functor a F).obj D₂) : D₁ ⟶ D₂ :=
    { hom i := (hF (X i)).preimage (ψ.hom i)
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
        apply (hF Y).map_injective
        erw [Functor.map_comp, Functor.map_comp,
          Reindex.mapIso.conjugation.fiber F (Cleavage.ofIsFibered p₁)
            (Cleavage.ofIsFibered p₂) f₁,
          Reindex.mapIso.conjugation.fiber F (Cleavage.ofIsFibered p₁)
            (Cleavage.ofIsFibered p₂) f₂]
        simp only [Functor.FullyFaithful.map_preimage]
        apply (cancel_epi (Reindex.mapIso F
          (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂)
          f₁ (D₁.obj i₁)).hom).1
        apply (cancel_mono (Reindex.mapIso F
          (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂)
          f₂ (D₂.obj i₂)).inv).1
        have hcomm := ψ.comm q f₁ f₂ hf₁ hf₂
        simp only [functor.obj.hom, Category.assoc, Iso.hom_inv_id_assoc,
          Iso.hom_inv_id, Category.comp_id] at hcomm ⊢
        exact hcomm }
  refine ⟨{ preimage := preimage, map_preimage := ?_, preimage_map := ?_ }⟩
  · intro D₁ D₂ ψ
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    exact (hF (X i)).map_preimage (ψ.hom i)
  · intro D₁ D₂ φ
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    exact (hF (X i)).preimage_map (φ.hom i)

/-- The hom-set equivalence induced by fiberwise full faithfulness for the selected-cleavage
descent-data functor. -/
noncomputable def homEquiv
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (h : ∀ U : C, Nonempty (F.fiberFunctor U).FullyFaithful)
    (D₁ D₂ : (fiberPseudofunctor p₁).DescentData a) :
    (D₁ ⟶ D₂) ≃
      ((functor a F).obj D₁ ⟶
        (functor a F).obj D₂) :=
  Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.mapDescentData.homEquivOf
    (Indexed.chosen.functor F) a
    (Indexed.chosen.functor.fiberwiseFullyFaithful F h) D₁ D₂

/-- The forward selected-cleavage descent-data hom equivalence is the morphism action of the
descent-data functor. -/
@[simp]
theorem homEquiv.apply
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (h : ∀ U : C, Nonempty (F.fiberFunctor U).FullyFaithful)
    (D₁ D₂ : (fiberPseudofunctor p₁).DescentData a)
    (φ : D₁ ⟶ D₂) :
    homEquiv a F h D₁ D₂ φ =
      (functor a F).map φ := rfl

/-- Mapping a component of inverse selected-cleavage hom transport recovers the prescribed
target component. -/
@[simp]
theorem homEquiv.symm.apply.homMap
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (h : ∀ U : C, Nonempty (F.fiberFunctor U).FullyFaithful)
    (D₁ D₂ : (fiberPseudofunctor p₁).DescentData a)
    (ψ : (functor a F).obj D₁ ⟶
      (functor a F).obj D₂) (i : ι) :
    (F.fiberFunctor (X i)).map
        (((homEquiv a F h D₁ D₂).symm ψ).hom i) =
      ψ.hom i := by
  exact congrArg (fun φ ↦ φ.hom i)
    ((homEquiv a F h D₁ D₂).apply_symm_apply ψ)

/-- Inverse selected-cleavage descent-data hom transport preserves identity morphisms. -/
@[simp]
theorem homEquiv.symm.apply.id
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (h : ∀ U : C, Nonempty (F.fiberFunctor U).FullyFaithful)
    (D : (fiberPseudofunctor p₁).DescentData a) :
    (homEquiv a F h D D).symm
        (𝟙 ((functor a F).obj D)) =
      𝟙 D := by
  apply (homEquiv a F h D D).injective
  rw [Equiv.apply_symm_apply, homEquiv.apply, Functor.map_id]

/-- Inverse selected-cleavage descent-data hom transport preserves composition. -/
theorem homEquiv.symm.apply.comp
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (h : ∀ U : C, Nonempty (F.fiberFunctor U).FullyFaithful)
    (D₁ D₂ D₃ : (fiberPseudofunctor p₁).DescentData a)
    (φ : (functor a F).obj D₁ ⟶
      (functor a F).obj D₂)
    (ψ : (functor a F).obj D₂ ⟶
      (functor a F).obj D₃) :
    (homEquiv a F h D₁ D₃).symm (φ ≫ ψ) =
      (homEquiv a F h D₁ D₂).symm φ ≫
        (homEquiv a F h D₂ D₃).symm ψ := by
  apply (homEquiv a F h D₁ D₃).injective
  rw [Equiv.apply_symm_apply, homEquiv.apply, Functor.map_comp]
  rw [← homEquiv.apply a F h D₁ D₂, ← homEquiv.apply a F h D₂ D₃,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

section FiberwiseEssentialSurjectivity

open Pseudofunctor.LocallyDiscreteOpToCat

variable {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vS₁, uS₁}}
variable {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vS₂, uS₂}}

-- Prove restriction coherence directly from the indexed functor's composition constraint.
set_option backward.isDefEq.respectTransparency false in
private theorem indexed_mapHom_pullHom (H : IndexedFunctor (𝟭 C) P Q)
    {U₁ U₂ V W : C} (f₁ : V ⟶ U₁) (f₂ : V ⟶ U₂)
    (g : W ⟶ V) (gf₁ : W ⟶ U₁) (gf₂ : W ⟶ U₂)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂)
    {x : P.obj (.mk (op U₁))} {y : P.obj (.mk (op U₂))}
    (φ : (P.map f₁.op.toLoc).toFunctor.obj x ⟶
      (P.map f₂.op.toLoc).toFunctor.obj y) :
    H.mapHom gf₁ gf₂ (pullHom φ g gf₁ gf₂ h₁ h₂) =
      pullHom (H.mapHom f₁ f₂ φ) g gf₁ gf₂ h₁ h₂ := by
  subst gf₁ gf₂
  apply (cancel_epi ((H.naturality (g ≫ f₁)).hom.app x)).1
  apply (cancel_mono ((Q.mapCompOp' f₂ g (g ≫ f₂) rfl).hom.toNatTrans.app
    ((H.app U₂).obj y))).1
  simp only [IndexedFunctor.mapHom, pullHom, Functor.map_comp, Category.assoc]
  erw [reassoc_of% H.naturality_comp f₁ g x, H.naturality_comp f₂ g y]
  simp only [Pseudofunctor.mapCompOp, Pseudofunctor.mapCompOp']
  erw [P.mapComp'_eq_mapComp f₁.op.toLoc g.op.toLoc,
    P.mapComp'_eq_mapComp f₂.op.toLoc g.op.toLoc,
    Q.mapComp'_eq_mapComp f₂.op.toLoc g.op.toLoc]
  simp only [Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
    ← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app]
  simp only [Functor.map_comp, Category.assoc]
  erw [(H.app W).map_id, Category.id_comp, Category.comp_id]
  erw [reassoc_of% (H.naturality g).hom.naturality φ]
  simp only [Functor.id_map]

set_option backward.isDefEq.respectTransparency false in
private theorem indexed_mapHomEquiv_apply (H : IndexedFunctor (𝟭 C) P Q) [H.FiberwiseFullyFaithful]
    {U₁ U₂ V : C} (f₁ : V ⟶ U₁) (f₂ : V ⟶ U₂)
    {x : P.obj (.mk (op U₁))} {y : P.obj (.mk (op U₂))}
    (φ : (P.map f₁.op.toLoc).toFunctor.obj x ⟶
      (P.map f₂.op.toLoc).toFunctor.obj y) :
    H.mapHomEquiv f₁ f₂ φ = H.mapHom f₁ f₂ φ := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem indexed_descent_essSurj (H : IndexedFunctor (𝟭 C) P Q)
    {ι : Type t} {S : C} {X : ι → C} (a : ∀ i, X i ⟶ S)
    (h : ∀ U, (H.app U).IsEquivalence) :
    (H.mapDescentData a).EssSurj := by
  classical
  letI (U : C) : (H.app U).IsEquivalence := h U
  letI : H.FiberwiseFullyFaithful :=
    { full U := (h U).full, faithful U := (h U).faithful }
  refine ⟨fun D ↦ ?_⟩
  let M (i : ι) := (H.app (X i)).objPreimage (D.obj i)
  let e (i : ι) : (H.app (X i)).obj (M i) ≅ D.obj i :=
    (H.app (X i)).objObjPreimageIso (D.obj i)
  let D' : Q.DescentData a :=
    { obj i := (H.app (X i)).obj (M i)
      hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
        (Q.map f₁.op.toLoc).toFunctor.map (e i₁).hom ≫
          D.hom q f₁ f₂ hf₁ hf₂ ≫
          (Q.map f₂.op.toLoc).toFunctor.map (e i₂).inv
      pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
        dsimp [pullHom]
        simp only [Functor.map_comp, Category.assoc]
        erw [← reassoc_of% Q.mapCompOp'_hom_naturality f₁ g gf₁ hgf₁ (e i₁).hom,
          Q.mapCompOp'_inv_naturality f₂ g gf₂ hgf₂ (e i₂).inv]
        simpa only [pullHom, Pseudofunctor.mapCompOp', Category.assoc] using
          congrArg (fun k ↦ (Q.map gf₁.op.toLoc).toFunctor.map (e i₁).hom ≫
            k ≫ (Q.map gf₂.op.toLoc).toFunctor.map (e i₂).inv)
            (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂)
      hom_self Y q i f hf := by
        erw [D.hom_self q f hf, Category.id_comp, ← Functor.map_comp,
          Iso.hom_inv_id, Functor.map_id]
      hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
        simp only [Category.assoc]
        erw [← Functor.map_comp_assoc, Iso.inv_hom_id,
          Functor.map_id, Category.id_comp,
          D.hom_comp_assoc q f₁ f₂ f₃ hf₁ hf₂ hf₃] }
  let E : P.DescentData a :=
    { obj := M
      hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
        (H.mapHomEquiv f₁ f₂).symm (D'.hom q f₁ f₂ hf₁ hf₂)
      pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
        apply (H.mapHomEquiv gf₁ gf₂).injective
        change H.mapHom gf₁ gf₂ (pullHom _ g gf₁ gf₂ hgf₁ hgf₂) = _
        rw [indexed_mapHom_pullHom, ← indexed_mapHomEquiv_apply,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact D'.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
      hom_self Y q i f hf := by
        apply (H.mapHomEquiv f f).injective
        rw [Equiv.apply_symm_apply, D'.hom_self q f hf]
        change 𝟙 _ = H.mapHom f f (𝟙 _)
        dsimp only [IndexedFunctor.mapHom]
        erw [(H.app Y).map_id, Category.id_comp]
        exact ((H.naturality f).inv_hom_id_app (M i)).symm
      hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
        apply (H.mapHomEquiv f₁ f₃).injective
        change H.mapHom f₁ f₃ (_ ≫ _) = _
        have hcomp (φ : (P.map f₁.op.toLoc).toFunctor.obj (M i₁) ⟶
            (P.map f₂.op.toLoc).toFunctor.obj (M i₂))
            (ψ : (P.map f₂.op.toLoc).toFunctor.obj (M i₂) ⟶
            (P.map f₃.op.toLoc).toFunctor.obj (M i₃)) :
            H.mapHom f₁ f₃ (φ ≫ ψ) = H.mapHom f₁ f₂ φ ≫ H.mapHom f₂ f₃ ψ := by
          simp [IndexedFunctor.mapHom, Functor.map_comp]
        rw [hcomp, ← indexed_mapHomEquiv_apply,
          ← indexed_mapHomEquiv_apply, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact D'.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃ }
  refine ⟨E, ⟨Pseudofunctor.DescentData.isoMk (fun i ↦ e i) ?_⟩⟩
  intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
  change _ = H.mapHom f₁ f₂ ((H.mapHomEquiv f₁ f₂).symm _) ≫ _
  rw [← indexed_mapHomEquiv_apply, Equiv.apply_symm_apply]
  dsimp [D']
  simp [Category.assoc, ← Functor.map_comp]

end FiberwiseEssentialSurjectivity

set_option backward.isDefEq.respectTransparency false in
/-- Fiberwise equivalences make the selected-cleavage descent-data functor an equivalence,
without requiring a global quasi-inverse over the base. -/
theorem functor.isEquivalence
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    (h : ∀ U : C, (F.fiberFunctor U).IsEquivalence) :
    (functor a F).IsEquivalence := by
  classical
  have hFF (U : C) : Nonempty (F.fiberFunctor U).FullyFaithful := by
    letI := h U
    exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩
  rcases functor.fullyFaithful a F hFF with ⟨ff⟩
  exact
    { faithful := ff.faithful
      full := ff.full
      essSurj := indexed_descent_essSurj (Indexed.chosen.functor F) a h }

/-- A possibly universe-changing equivalence over the base induces an equivalence on every
selected-cleavage descent-data category. -/
instance functor.isEquivalence.ofBasedEquivalence
    (F : CartesianBasedFunctor p₁ p₂) [p₁.IsFibered] [p₂.IsFibered]
    [F.toBasedFunctor.IsEquivalence] :
    (functor a F).IsEquivalence := by
  rcases (inferInstance : F.toBasedFunctor.IsEquivalence).nonempty with ⟨e⟩
  apply functor.isEquivalence a F
  intro U
  exact Functor.IsEquivalence.mk' (e.inverse.fiberFunctor U)
    ((BasedCategory.fiberFunctor _ _ U).mapIso e.unitIso)
    ((BasedCategory.fiberFunctor _ _ U).mapIso e.counitIso)

section FixedOwnerEquivalence

universe uS vS

variable {S₁ S₂ : Type uS} [Category.{vS} S₁] [Category.{vS} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

/-- A bicategorical equivalence of fibred based categories induces an equivalence on
selected-cleavage descent-data categories. -/
instance functor.isEquivalence.ofEquivalence
    (e : BasedCategory.ofFunctor p₁ ≌ BasedCategory.ofFunctor p₂)
    [p₁.IsFibered] [p₂.IsFibered] :
    (functor a (ofEquivalence e)).IsEquivalence := by
  letI : (CartesianBasedFunctor.ofEquivalence e).toBasedFunctor.IsEquivalence :=
    BasedFunctor.hom.isEquivalence e
  exact functor.isEquivalence.ofBasedEquivalence a (CartesianBasedFunctor.ofEquivalence e)

end FixedOwnerEquivalence

end CartesianBasedFunctor.Descent.chosen

end CategoryTheory
