module

public import Mathlib.CategoryTheory.GuitartExact.KanExtension
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Squares of slice-site pullback functors

A commutative square in a category induces a square of slice reindexing functors and hence a
square of continuous pullback functors on sheaves.  Cartesian squares are Guitart exact.  These
owners are independent of any direct-image or Beck--Chevalley construction.
-/

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory

namespace Over

variable {C : Type u} [Category.{v} C]
variable {U' U V' V : C}

/-- A commutative square induces a `2`-commutative square of slice reindexing functors. -/
@[stacks 0EYV "slice reindexing square", implicit_reducible]
noncomputable def mapCommSq
    (i : U' ⟶ U) (p : U' ⟶ V') (f : U ⟶ V) (g : V' ⟶ V)
    (hcomm : i ≫ f = p ≫ g) :
    CatCommSq (Over.map i) (Over.map p) (Over.map f) (Over.map g) where
  iso := (Over.mapComp i f).symm ≪≫
    Over.mapCongr (i ≫ f) (p ≫ g) hcomm ≪≫
      Over.mapComp p g

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A cartesian square induces a Guitart-exact square of slice reindexing functors. -/
@[stacks 0EYV "Guitart exactness of a cartesian slice square"]
theorem mapCommSq_guitartExact_of_isPullback
    (i : U' ⟶ U) (p : U' ⟶ V') (f : U ⟶ V) (g : V' ⟶ V)
    (hcart : IsPullback i p f g) :
    TwoSquare.GuitartExact (Over.mapCommSq i p f g hcart.w).iso.hom := by
  rw [TwoSquare.guitartExact_iff_isConnected_rightwards]
  intro X₂ X₃ γ
  have hsq (Z : Over U') :
      ((Over.mapCommSq i p f g hcart.w).iso.hom.app Z).left = 𝟙 Z.left := by
    simp [CatCommSq.iso, Over.mapComp, Over.mapCongr]
  obtain ⟨l, hl_i, hl_p⟩ := hcart.exists_lift X₂.hom (γ.left ≫ X₃.hom)
    (by simpa only [Over.map_obj_hom, Category.assoc] using γ.w.symm)
  -- The pullback lift gives a common source for all factorizations of γ.
  let P : TwoSquare.StructuredArrowRightwards
      (Over.mapCommSq i p f g hcart.w).iso.hom γ :=
    TwoSquare.StructuredArrowRightwards.mk _ _ (Over.mk l)
      (Over.homMk (𝟙 _) (by simpa using hl_i)) (Over.homMk γ.left hl_p.symm)
      (by ext; simp [hsq])
  have : Nonempty (TwoSquare.StructuredArrowRightwards
      (Over.mapCommSq i p f g hcart.w).iso.hom γ) := ⟨P⟩
  have hP (Q : TwoSquare.StructuredArrowRightwards
      (Over.mapCommSq i p f g hcart.w).iso.hom γ) : Nonempty (P ⟶ Q) := by
    obtain ⟨Y, a, b, hab, rfl⟩ := TwoSquare.StructuredArrowRightwards.mk_surjective Q
    have hab_left : a.left ≫ b.left = γ.left := by
      simpa [hsq] using congrArg Over.Hom.left hab
    let φ : Over.mk l ⟶ Y := Over.homMk a.left (by
      apply hcart.hom_ext
      · simpa [Category.assoc, hl_i] using a.w
      · change (a.left ≫ Y.hom) ≫ p = l ≫ p
        simpa only [Over.map_obj_hom, ← Category.assoc, hab_left, hl_p] using
          (congrArg (fun k => a.left ≫ k) b.w).symm)
    refine ⟨StructuredArrow.homMk (CostructuredArrow.homMk φ ?_) ?_⟩
    · ext
      exact hab_left
    · ext
      simp [P, φ]
  apply zigzag_isConnected
  intro Q Q'
  obtain ⟨m⟩ := hP Q
  obtain ⟨m'⟩ := hP Q'
  exact Zigzag.of_inv_hom m m'

end Over

namespace GrothendieckTopology

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable {U' U V' V : C}

/-- Pullback functors on `A`-valued sheaves over slices form the square induced by a commutative
square in the base category. -/
@[stacks 0EYV "pullback square on slice sheaves"]
noncomputable def overMapPullbackSquare
    (A : Type w) [Category A]
    (i : U' ⟶ U) (p : U' ⟶ V') (f : U ⟶ V) (g : V' ⟶ V)
    (hcomm : i ≫ f = p ≫ g) :
    J.overMapPullback A f ⋙ J.overMapPullback A i ≅
      J.overMapPullback A g ⋙ J.overMapPullback A p :=
  J.overMapPullbackComp A i f ≪≫
    J.overMapPullbackCongr A hcomm ≪≫
      (J.overMapPullbackComp A p g).symm

end GrothendieckTopology

end CategoryTheory

end
