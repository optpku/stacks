module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.TwoFibreProduct.Map.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Action computations for two-fibre-product maps of fibred categories

This leaf records the object and `2`-morphism action of the application-facing
`FiberedCategoryOver.TwoFibreProduct` map construction, together with its identity and
composition computations.
-/

@[expose] public section

noncomputable section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
  CategoryTheory.Bicategory.CospanTransform

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.TwoFibreProduct

variable
  {X₁ Y₁ S₁ X₂ Y₂ S₂ :
    FiberedCategoryOver.{u, v, max w (max u (max v vB)), max v vB} C}
  {F₁ : X₁ ⟶ S₁} {G₁ : Y₁ ⟶ S₁}
  {F₂ : X₂ ⟶ S₂} {G₂ : Y₂ ⟶ S₂}

variable {ψ φ χ : CospanTransform F₁ G₁ F₂ G₂}

/-- The underlying based functor of the application-facing map is the explicit
pseudo-pullback map. -/
@[simp]
theorem map.obj (ψ : CospanTransform F₁ G₁ F₂ G₂) :
    (map ψ).obj =
      BasedCategory.PseudoPullback.map
        (LocallyInduced.TwoFibreProduct.CospanTransform.forget ψ) := by rfl

/-- The base component of an application-facing two-fibre-product `2`-morphism is the
identity. -/
@[simp]
theorem map₂.base
    (Γ : Pseudofunctor.StrongTrans.Hom ψ φ)
    (A : (BasedCategory.PseudoPullback F₁.obj G₁.obj).obj) :
    BasedCategory.PseudoPullback.baseMap ((map₂ Γ).hom.toNatTrans.app A) =
      𝟙 (BasedCategory.PseudoPullback.baseObj A) := by rfl

/-- The first component of an application-facing two-fibre-product `2`-morphism is the left
component of the cospan modification. -/
@[simp]
theorem map₂.fst
    (Γ : Pseudofunctor.StrongTrans.Hom ψ φ)
    (A : (BasedCategory.PseudoPullback F₁.obj G₁.obj).obj) :
    BasedCategory.PseudoPullback.fstMap ((map₂ Γ).hom.toNatTrans.app A) =
      (Bicategory.CospanTransform.Hom.left Γ).hom.toNatTrans.app
        (BasedCategory.PseudoPullback.fstObj A) := by rfl

/-- The second component of an application-facing two-fibre-product `2`-morphism is the right
component of the cospan modification. -/
@[simp]
theorem map₂.snd
    (Γ : Pseudofunctor.StrongTrans.Hom ψ φ)
    (A : (BasedCategory.PseudoPullback F₁.obj G₁.obj).obj) :
    BasedCategory.PseudoPullback.sndMap ((map₂ Γ).hom.toNatTrans.app A) =
      (Bicategory.CospanTransform.Hom.right Γ).hom.toNatTrans.app
        (BasedCategory.PseudoPullback.sndObj A) := by rfl

/-- The object action of the application-facing hom functor is `map`. -/
@[simp]
theorem mapFunctor.obj (ψ : CospanTransform F₁ G₁ F₂ G₂) :
    mapFunctor.obj ψ = map ψ := by rfl

/-- The morphism action of the application-facing hom functor is `map₂`. The heterogeneous
equality absorbs the dependent endpoint transport in the two hom categories. -/
theorem mapFunctor.map
    (Γ : Pseudofunctor.StrongTrans.Hom ψ φ) :
    mapFunctor.map Γ ≍ map₂ Γ := by rfl

/-- The forward morphism of an induced map isomorphism is the image of its forward cospan
modification, up to the dependent endpoint transport. -/
theorem map.iso.hom (e : ψ ≅ φ) :
    (map.iso e).hom ≍ map₂ e.hom := by rfl

/-- The inverse morphism of an induced map isomorphism is the image of its inverse cospan
modification, up to the dependent endpoint transport. -/
theorem map.iso.inv (e : ψ ≅ φ) :
    (map.iso e).inv ≍ map₂ e.inv := by rfl

private theorem basedFunctor_ext
    {X Y : BasedCategory C} {F G : BasedFunctor X Y}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F
  cases G
  cases h
  rfl

private theorem fstMap_eqToHom
    {X Y S : BasedCategory C} {F : BasedFunctor X S} {G : BasedFunctor Y S}
    {P Q : (BasedCategory.PseudoPullback F G).obj} (h : P = Q) :
    BasedCategory.PseudoPullback.fstMap (eqToHom h) =
      eqToHom (congrArg BasedCategory.PseudoPullback.fstObj h) := by
  cases h
  rfl

private theorem sndMap_eqToHom
    {X Y S : BasedCategory C} {F : BasedFunctor X S} {G : BasedFunctor Y S}
    {P Q : (BasedCategory.PseudoPullback F G).obj} (h : P = Q) :
    BasedCategory.PseudoPullback.sndMap (eqToHom h) =
      eqToHom (congrArg BasedCategory.PseudoPullback.sndObj h) := by
  cases h
  rfl

private theorem forget_left_hom (ψ : CospanTransform F₁ G₁ F₂ G₂)
    (x : X₁.1.obj) :
    (LocallyInduced.TwoFibreProduct.CospanTransform.forget ψ).leftIso.hom.toNatTrans.app x =
      ψ.leftIso.hom.hom.toNatTrans.app x := by
  change (𝟙 _ ≫ 𝟙 _) ≫
    (ψ.leftIso.hom.hom.toNatTrans.app x ≫ (𝟙 _ ≫ 𝟙 _)) = _
  simp only [Category.id_comp, Category.comp_id]

private theorem forget_right_inv (ψ : CospanTransform F₁ G₁ F₂ G₂)
    (y : Y₁.1.obj) :
    (LocallyInduced.TwoFibreProduct.CospanTransform.forget ψ).rightIso.inv.toNatTrans.app y =
      ψ.rightIso.inv.hom.toNatTrans.app y := by
  change ((𝟙 _ ≫ 𝟙 _) ≫ ψ.rightIso.inv.hom.toNatTrans.app y) ≫ (𝟙 _ ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

private theorem comp_five_assoc {D : Type*} [Category D]
    {a b c d e f : D} (i : a ⟶ b) (j : b ⟶ c) (k : c ⟶ d)
    (l : d ⟶ e) (m : e ⟶ f) :
    i ≫ j ≫ k ≫ l ≫ m = i ≫ (j ≫ k ≫ l) ≫ m := by
  simp only [Category.assoc]

/-- The map induced by the identity cospan transformation is the identity. -/
@[simp]
theorem map.id (F : X₁ ⟶ S₁) (G : Y₁ ⟶ S₁) :
    map (Bicategory.CospanTransform.id F G) = 𝟙 (apex F G) := by
  apply ObjectProperty.FullSubcategory.ext
  apply basedFunctor_ext
  have hobj : ∀ A : (BasedCategory.PseudoPullback F.obj G.obj).obj,
      (map (CospanTransform.id F G)).obj.obj A = A := by
    intro A
    rcases A with ⟨U, x, y, e⟩
    change BasedCategory.PseudoPullback.mk F.obj G.obj U _ =
      BasedCategory.PseudoPullback.mk F.obj G.obj U _
    congr 1
    congr 1
    apply Iso.ext
    apply Subtype.ext
    change
      (LocallyInduced.TwoFibreProduct.CospanTransform.forget
        (CospanTransform.id F G)).leftIso.hom.toNatTrans.app x.1 ≫
        (e.hom.1 ≫ (LocallyInduced.TwoFibreProduct.CospanTransform.forget
          (CospanTransform.id F G)).rightIso.inv.toNatTrans.app y.1) = e.hom.1
    rw [forget_left_hom, forget_right_inv]
    change (𝟙 _ ≫ 𝟙 _) ≫ (e.hom.1 ≫ (𝟙 _ ≫ 𝟙 _)) = e.hom.1
    simp only [Category.id_comp, Category.comp_id]
  refine Functor.ext hobj ?_
  intro A B f
  apply BasedCategory.PseudoPullback.hom_ext
  · change BasedCategory.PseudoPullback.fstMap f =
      BasedCategory.PseudoPullback.fstMap (eqToHom (hobj A)) ≫
        BasedCategory.PseudoPullback.fstMap f ≫
          BasedCategory.PseudoPullback.fstMap (eqToHom (hobj B).symm)
    simp only [fstMap_eqToHom]
    change BasedCategory.PseudoPullback.fstMap f =
      𝟙 _ ≫ BasedCategory.PseudoPullback.fstMap f ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  · change BasedCategory.PseudoPullback.sndMap f =
      BasedCategory.PseudoPullback.sndMap (eqToHom (hobj A)) ≫
        BasedCategory.PseudoPullback.sndMap f ≫
          BasedCategory.PseudoPullback.sndMap (eqToHom (hobj B).symm)
    simp only [sndMap_eqToHom]
    change BasedCategory.PseudoPullback.sndMap f =
      𝟙 _ ≫ BasedCategory.PseudoPullback.sndMap f ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]

-- The dependent object comparison used about 272k heartbeats in the measured probe.
set_option maxHeartbeats 500000 in
/-- Maps of application-facing two-fibre products preserve composition of cospan
transformations. -/
@[simp]
theorem map.comp
    {X₃ Y₃ S₃ :
      FiberedCategoryOver.{u, v, max w (max u (max v vB)), max v vB} C}
    {F₃ : X₃ ⟶ S₃} {G₃ : Y₃ ⟶ S₃}
    (ψ : CospanTransform F₁ G₁ F₂ G₂)
    (φ : CospanTransform F₂ G₂ F₃ G₃) :
    map (ψ.comp φ) = map ψ ≫ map φ := by
  apply ObjectProperty.FullSubcategory.ext
  apply basedFunctor_ext
  have hobj : ∀ A : (BasedCategory.PseudoPullback F₁.obj G₁.obj).obj,
      (map (ψ.comp φ)).obj.obj A = (map ψ ≫ map φ).obj.obj A := by
    intro A
    rcases A with ⟨U, x, y, e⟩
    change BasedCategory.PseudoPullback.mk F₃.obj G₃.obj U _ =
      BasedCategory.PseudoPullback.mk F₃.obj G₃.obj U _
    congr 1
    congr 1
    apply Iso.ext
    apply Subtype.ext
    change
      (LocallyInduced.TwoFibreProduct.CospanTransform.forget
        (ψ.comp φ)).leftIso.hom.toNatTrans.app x.1 ≫
        (φ.base.obj.map (ψ.base.obj.map e.hom.1) ≫
          (LocallyInduced.TwoFibreProduct.CospanTransform.forget
            (ψ.comp φ)).rightIso.inv.toNatTrans.app y.1) =
      (LocallyInduced.TwoFibreProduct.CospanTransform.forget φ).leftIso.hom.toNatTrans.app
        (ψ.left.obj.obj x.1) ≫
        (φ.base.obj.map
          ((LocallyInduced.TwoFibreProduct.CospanTransform.forget ψ).leftIso.hom.toNatTrans.app x.1 ≫
            (ψ.base.obj.map e.hom.1 ≫
              (LocallyInduced.TwoFibreProduct.CospanTransform.forget ψ).rightIso.inv.toNatTrans.app y.1)) ≫
          (LocallyInduced.TwoFibreProduct.CospanTransform.forget φ).rightIso.inv.toNatTrans.app
            (ψ.right.obj.obj y.1))
    rw [forget_left_hom, forget_right_inv, forget_left_hom, forget_right_inv,
      forget_left_hom, forget_right_inv]
    change
      (((((𝟙 _ ≫ φ.leftIso.hom.hom.toNatTrans.app (ψ.left.obj.obj x.1)) ≫ 𝟙 _) ≫
          φ.base.obj.map (ψ.leftIso.hom.hom.toNatTrans.app x.1)) ≫ 𝟙 _)) ≫
        (φ.base.obj.map (ψ.base.obj.map e.hom.1) ≫
          (𝟙 _ ≫ (φ.base.obj.map (ψ.rightIso.inv.hom.toNatTrans.app y.1) ≫
            (𝟙 _ ≫ (φ.rightIso.inv.hom.toNatTrans.app (ψ.right.obj.obj y.1) ≫ 𝟙 _))))) =
      φ.leftIso.hom.hom.toNatTrans.app (ψ.left.obj.obj x.1) ≫
        (φ.base.obj.map (ψ.leftIso.hom.hom.toNatTrans.app x.1 ≫
          (ψ.base.obj.map e.hom.1 ≫ ψ.rightIso.inv.hom.toNatTrans.app y.1)) ≫
          φ.rightIso.inv.hom.toNatTrans.app (ψ.right.obj.obj y.1))
    simp only [Category.id_comp, Category.comp_id, Category.assoc, Functor.map_comp]
    exact comp_five_assoc _ _ _ _ _
  refine Functor.ext hobj ?_
  intro A B f
  apply BasedCategory.PseudoPullback.hom_ext
  · change φ.left.obj.map (ψ.left.obj.map (BasedCategory.PseudoPullback.fstMap f)) =
      BasedCategory.PseudoPullback.fstMap (eqToHom (hobj A)) ≫
        φ.left.obj.map (ψ.left.obj.map (BasedCategory.PseudoPullback.fstMap f)) ≫
          BasedCategory.PseudoPullback.fstMap (eqToHom (hobj B).symm)
    simp only [fstMap_eqToHom]
    change φ.left.obj.map (ψ.left.obj.map (BasedCategory.PseudoPullback.fstMap f)) =
      𝟙 _ ≫ φ.left.obj.map (ψ.left.obj.map (BasedCategory.PseudoPullback.fstMap f)) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  · change φ.right.obj.map (ψ.right.obj.map (BasedCategory.PseudoPullback.sndMap f)) =
      BasedCategory.PseudoPullback.sndMap (eqToHom (hobj A)) ≫
        φ.right.obj.map (ψ.right.obj.map (BasedCategory.PseudoPullback.sndMap f)) ≫
          BasedCategory.PseudoPullback.sndMap (eqToHom (hobj B).symm)
    simp only [sndMap_eqToHom]
    change φ.right.obj.map (ψ.right.obj.map (BasedCategory.PseudoPullback.sndMap f)) =
      𝟙 _ ≫ φ.right.obj.map (ψ.right.obj.map (BasedCategory.PseudoPullback.sndMap f)) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]

/-- Two-fibre-product mapping preserves identity modifications, up to the dependent endpoint
transport of the application-facing facade. -/
theorem map₂.id (ψ : CospanTransform F₁ G₁ F₂ G₂) :
    map₂ (CospanTransform.Hom.id ψ) ≍ 𝟙 (map ψ) := by
  apply heq_of_eq
  apply ObjectProperty.hom_ext
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext A
  apply BasedCategory.PseudoPullback.hom_ext
  · rfl
  · rfl

/-- Two-fibre-product mapping preserves vertical composition of modifications, up to the
dependent endpoint transport of the application-facing facade. -/
theorem map₂.comp
    (Γ : Pseudofunctor.StrongTrans.Hom ψ φ)
    (Δ : Pseudofunctor.StrongTrans.Hom φ χ) :
    map₂ (CospanTransform.Hom.comp Γ Δ) ≍ map₂ Γ ≫ map₂ Δ := by
  apply heq_of_eq
  apply ObjectProperty.hom_ext
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext A
  apply BasedCategory.PseudoPullback.hom_ext
  · rfl
  · rfl

end FiberedCategoryOver.TwoFibreProduct

end CategoryTheory
