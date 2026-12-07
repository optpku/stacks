module

public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic

@[expose] public section

/-!
# Additive Hom Transport Along Isomorphisms

This module packages the ordinary `Iso.homCongr` equivalence as an additive equivalence in a
preadditive category. It is deliberately independent of derived categories and cochain
complexes, so it can be used whenever a calculation transports Hom groups across isomorphisms.
-/

namespace CategoryTheory

namespace Iso

universe v u

/-- Transporting morphisms along isomorphisms on source and target preserves addition. -/
theorem homCongr_add
    {C : Type u} [Category.{v} C] [Preadditive C] {X Y X₁ Y₁ : C}
    (eX : X ≅ X₁) (eY : Y ≅ Y₁) (f g : X ⟶ Y) :
    eX.homCongr eY (f + g) = eX.homCongr eY f + eX.homCongr eY g := by
  simpa [Linear.homCongr, Iso.homCongr, LinearMap.coe_comp, Function.comp_def,
    Category.assoc] using (Linear.homCongr ℤ eX eY).map_add f g

/-- Isomorphisms on source and target induce an additive equivalence on the corresponding Hom
groups. -/
noncomputable abbrev homCongrAddEquiv
    {C : Type u} [Category.{v} C] [Preadditive C] {X Y X₁ Y₁ : C}
    (eX : X ≅ X₁) (eY : Y ≅ Y₁) :
    (X ⟶ Y) ≃+ (X₁ ⟶ Y₁) :=
  (Linear.homCongr ℤ eX eY).toAddEquiv

@[simp]
theorem homCongrAddEquiv_apply
    {C : Type u} [Category.{v} C] [Preadditive C] {X Y X₁ Y₁ : C}
    (eX : X ≅ X₁) (eY : Y ≅ Y₁) (f : X ⟶ Y) :
    homCongrAddEquiv eX eY f = eX.homCongr eY f := by
  simp [homCongrAddEquiv, Linear.homCongr, Iso.homCongr,
    LinearMap.coe_comp, Function.comp_def, Category.assoc]

@[simp]
theorem linear_homCongr_int_apply
    {C : Type u} [Category.{v} C] [Preadditive C] {X Y X₁ Y₁ : C}
    (eX : X ≅ X₁) (eY : Y ≅ Y₁) (f : X ⟶ Y) :
    (Linear.homCongr ℤ eX eY) f = eX.homCongr eY f := by
  simp [Linear.homCongr, Iso.homCongr, LinearMap.coe_comp,
    Function.comp_def, Category.assoc]

@[simp]
theorem linear_homCongr_int_symm_apply
    {C : Type u} [Category.{v} C] [Preadditive C] {X Y X₁ Y₁ : C}
    (eX : X ≅ X₁) (eY : Y ≅ Y₁) (f : X₁ ⟶ Y₁) :
    (Linear.homCongr ℤ eX eY).symm f = (eX.homCongr eY).symm f := by
  simp [Linear.homCongr, Iso.homCongr, LinearMap.coe_comp,
    Function.comp_def, Category.assoc]

@[simp]
theorem linear_homCongr_int_toAddEquiv_apply
    {C : Type u} [Category.{v} C] [Preadditive C] {X Y X₁ Y₁ : C}
    (eX : X ≅ X₁) (eY : Y ≅ Y₁) (f : X ⟶ Y) :
    (Linear.homCongr ℤ eX eY).toAddEquiv f = eX.homCongr eY f := by
  exact homCongrAddEquiv_apply eX eY f

@[simp]
theorem linear_homCongr_int_toAddEquiv_symm_apply
    {C : Type u} [Category.{v} C] [Preadditive C] {X Y X₁ Y₁ : C}
    (eX : X ≅ X₁) (eY : Y ≅ Y₁) (f : X₁ ⟶ Y₁) :
    ((Linear.homCongr ℤ eX eY).toAddEquiv).symm f =
      (eX.homCongr eY).symm f := by
  simp [Linear.homCongr, Iso.homCongr, LinearMap.coe_comp,
    Function.comp_def, Category.assoc]

theorem homCongrAddEquiv_eq_old
    {C : Type u} [Category.{v} C] [Preadditive C] {X Y X₁ Y₁ : C}
    (eX : X ≅ X₁) (eY : Y ≅ Y₁) :
    homCongrAddEquiv eX eY =
      { toEquiv := eX.homCongr eY
        map_add' := homCongr_add eX eY } := by
  ext f
  exact homCongrAddEquiv_apply eX eY f


end Iso

end CategoryTheory
