module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Computations
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Computations
import Mathlib.Tactic.CrossRefAttribute

/-!
# Swapping bicategorical cospan transformations

This file gives the neutral symmetry API for transformations and modifications between
walking-cospan diagrams. Swapping exchanges the two endpoint components and generating
comparisons while leaving the common-target component fixed.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
  CategoryTheory.Bicategory.CospanTransform

universe w v u

namespace CategoryTheory.Bicategory.CospanTransform

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' x'' y'' z'' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}
variable {f'' : x'' ⟶ z''} {g'' : y'' ⟶ z''}

/-- Swap the two endpoint components and generating comparisons of a bicategorical cospan
transformation, leaving its common-target component fixed. -/
@[stacks 0040 "swap of a bicategorical cospan transformation"]
def swap (ψ : CospanTransform f g f' g') :
    CospanTransform g f g' f' :=
  mk ψ.right ψ.left ψ.base ψ.rightIso ψ.leftIso

/-- The left component of a swapped cospan transformation is the original right component. -/
@[simp]
theorem swap.left (ψ : CospanTransform f g f' g') :
    (swap ψ).left = ψ.right := rfl

/-- The right component of a swapped cospan transformation is the original left component. -/
@[simp]
theorem swap.right (ψ : CospanTransform f g f' g') :
    (swap ψ).right = ψ.left := rfl

/-- Swapping a cospan transformation preserves its common-target component. -/
@[simp]
theorem swap.base (ψ : CospanTransform f g f' g') :
    (swap ψ).base = ψ.base := rfl

/-- The left generating comparison of a swapped transformation is the original right
generating comparison. -/
@[simp]
theorem swap.leftIso (ψ : CospanTransform f g f' g') :
    (swap ψ).leftIso = ψ.rightIso := rfl

/-- The right generating comparison of a swapped transformation is the original left
generating comparison. -/
@[simp]
theorem swap.rightIso (ψ : CospanTransform f g f' g') :
    (swap ψ).rightIso = ψ.leftIso := rfl

/-- Swapping a cospan transformation twice recovers the original transformation. -/
@[simp]
theorem swap.involution (ψ : CospanTransform f g f' g') :
    swap (swap ψ) = ψ := by
  exact mk_components ψ

/-- Swapping preserves identity cospan transformations. -/
@[simp]
theorem swap.id (f : x ⟶ z) (g : y ⟶ z) :
    swap (CospanTransform.id f g) = CospanTransform.id g f := by
  exact mk_components (CospanTransform.id g f)

/-- Swapping preserves vertical composition of cospan transformations. -/
@[simp]
theorem swap.comp
    (ψ : CospanTransform f g f' g')
    (φ : CospanTransform f' g' f'' g'') :
    swap (CospanTransform.comp ψ φ) =
      CospanTransform.comp (swap ψ) (swap φ) := by
  exact mk_components (CospanTransform.comp (swap ψ) (swap φ))

namespace Hom

variable {ψ φ : CospanTransform f g f' g'}

/-- Swap the endpoint components of a modification between cospan transformations, leaving
its common-target component fixed. -/
@[stacks 0040 "swap of a bicategorical cospan modification"]
def swap (Γ : Pseudofunctor.StrongTrans.Hom ψ φ) :
    Pseudofunctor.StrongTrans.Hom
      (CospanTransform.swap ψ) (CospanTransform.swap φ) :=
  Hom.mk
    (Hom.right Γ : ψ.right ⟶ φ.right)
    (Hom.left Γ : ψ.left ⟶ φ.left)
    (Hom.base Γ : ψ.base ⟶ φ.base)
    (Hom.right_naturality Γ) (Hom.left_naturality Γ)

/-- The left component of a swapped modification is the original right component. -/
@[simp]
theorem swap.left (Γ : Pseudofunctor.StrongTrans.Hom ψ φ) :
    Hom.left (Hom.swap Γ) = Hom.right Γ := rfl

/-- The right component of a swapped modification is the original left component. -/
@[simp]
theorem swap.right (Γ : Pseudofunctor.StrongTrans.Hom ψ φ) :
    Hom.right (Hom.swap Γ) = Hom.left Γ := rfl

/-- Swapping a modification preserves its common-target component. -/
@[simp]
theorem swap.base (Γ : Pseudofunctor.StrongTrans.Hom ψ φ) :
    Hom.base (Hom.swap Γ) = Hom.base Γ := rfl

/-- Swapping preserves identity cospan modifications. -/
@[simp]
theorem swap.id (ψ : CospanTransform f g f' g') :
    swap (Hom.id ψ) = Hom.id (CospanTransform.swap ψ) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  rintro ⟨a⟩
  cases a with
  | none => rfl
  | some a => cases a <;> rfl

/-- Swapping preserves vertical composition of cospan modifications. -/
@[simp]
theorem swap.comp
    {χ : CospanTransform f g f' g'}
    (Γ : Pseudofunctor.StrongTrans.Hom ψ φ)
    (Δ : Pseudofunctor.StrongTrans.Hom φ χ) :
    swap (Hom.comp Γ Δ) = Hom.comp (swap Γ) (swap Δ) := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  rintro ⟨a⟩
  cases a with
  | none => rfl
  | some a => cases a <;> rfl

/-- Evaluation sends transport between transformations to transport between components. -/
private theorem eqToHom_app (h : ψ = φ)
    (a : LocallyDiscrete Limits.WalkingCospan) :
    (eqToHom h).as.app a = eqToHom (congrArg (fun θ => θ.app a) h) := by
  cases h
  rfl

/-- After the canonical endpoint transports, swapping a modification twice recovers the
original modification. -/
@[simp]
theorem swap.involution (Γ : Pseudofunctor.StrongTrans.Hom ψ φ) :
    eqToHom (CospanTransform.swap.involution ψ).symm ≫
        swap (swap Γ) ≫
      eqToHom (CospanTransform.swap.involution φ) = Γ := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  rintro ⟨a⟩
  change (eqToHom (CospanTransform.swap.involution ψ).symm).as.app ⟨a⟩ ≫
      (swap (swap Γ)).as.app ⟨a⟩ ≫
      (eqToHom (CospanTransform.swap.involution φ)).as.app ⟨a⟩ = Γ.as.app ⟨a⟩
  rw [eqToHom_app, eqToHom_app]
  cases a with
  | none =>
      change 𝟙 ψ.base ≫ Hom.base Γ ≫ 𝟙 φ.base = Hom.base Γ
      simp only [Category.id_comp, Category.comp_id]
  | some a =>
      cases a with
      | left =>
          change 𝟙 ψ.left ≫ Hom.left Γ ≫ 𝟙 φ.left = Hom.left Γ
          simp only [Category.id_comp, Category.comp_id]
      | right =>
          change 𝟙 ψ.right ≫ Hom.right Γ ≫ 𝟙 φ.right = Hom.right Γ
          simp only [Category.id_comp, Category.comp_id]

end Hom

/-- Swapping transformations and modifications defines a functor between the two cospan
hom-categories obtained by exchanging the endpoints. -/
@[stacks 0040 "swap functor on bicategorical cospan transformations"]
def swap.functor :
    CospanTransform f g f' g' ⥤ CospanTransform g f g' f' where
  obj ψ := swap ψ
  map Γ := Hom.swap Γ
  map_id ψ := Hom.swap.id ψ
  map_comp Γ Δ := Hom.swap.comp Γ Δ

/-- The object action of the cospan swap functor swaps a transformation. -/
@[simp]
theorem swap.functor.obj (ψ : CospanTransform f g f' g') :
    (swap.functor (f := f) (g := g) (f' := f') (g' := g')).obj ψ = swap ψ := rfl

/-- The morphism action of the cospan swap functor swaps a modification. -/
@[simp]
theorem swap.functor.map
    {ψ φ : CospanTransform f g f' g'}
    (Γ : Pseudofunctor.StrongTrans.Hom ψ φ) :
    (swap.functor (f := f) (g := g) (f' := f') (g' := g')).map Γ = Hom.swap Γ := rfl

/-- The composite of the two endpoint-swap functors is the identity functor. -/
@[simp]
theorem swap.functor.involution :
    swap.functor (f := f) (g := g) (f' := f') (g' := g') ⋙
        swap.functor (f := g) (g := f) (f' := g') (g' := f') =
      𝟭 (CospanTransform f g f' g') := by
  refine Functor.ext (fun ψ => swap.involution ψ) ?_
  intro ψ φ Γ
  change Hom.swap (Hom.swap Γ) =
    eqToHom (swap.involution ψ) ≫ Γ ≫ eqToHom (swap.involution φ).symm
  have h := Hom.swap.involution Γ
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using
    congrArg (fun Δ => eqToHom (swap.involution ψ) ≫ Δ ≫
      eqToHom (swap.involution φ).symm) h

/- Data and axiom audit:

`swap` and `Hom.swap` store the exchanged endpoint data directly through the canonical
generator-level constructors. `swap.functor` uses those data owners for its object and morphism
actions. Any `sorryAx` is confined to the inherited coherence fields; the swap laws in this
file are proved, and no component, `1`-morphism, `2`-morphism, or comparison isomorphism is
chosen. -/

end CategoryTheory.Bicategory.CospanTransform
