module

public import ReasLib.CategoryTheory.Monoidal.Closed.Duality
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.BraidedClosed
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.Dualizable

/-!
# Dualizable objects in braided closed monoidal categories

@stack 08DQ
@stack 0FPC

This leaf combines explicit exact pairings with the canonical closed-monoidal dual.  It owns
the functorial tensor/internal-Hom isomorphism, invertibility of the canonical tensor and
bidual comparisons, and the induced equivalence on morphisms from the tensor unit.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [BraidedCategory C] [MonoidalClosed C]

namespace ExactPairing

/-- A chosen right dual represents the canonical internal Hom out of the paired object. -/
@[stacks 08DQ "tensor-dual/internal-Hom natural isomorphism"]
def tensorIsoIhom {X Y : C} (p : ExactPairing X Y) :
    tensorRight Y ≅ ihom X :=
  p.rightInternalHomIso (RightInternalHom.ofBraidedClosed (C := C))

end ExactPairing

namespace MonoidalClosed.Dual

/-- In a braided closed monoidal category, an object is right-dualizable exactly when its
canonical tensor-to-endomorphism comparison is an isomorphism. -/
@[stacks 0FPC "closed-dual criterion", stacks 0FPD "closed-dual criterion"]
theorem isRightDualizable_iff (X : C) :
    IsRightDualizable X ↔ IsIso (tensorIhomUnitToEnd X) := sorry

/-- Tensoring with the canonical closed-monoidal dual represents the internal Hom out of a
dualizable object. -/
@[stacks 08DQ "canonical tensor-dual/internal-Hom natural isomorphism"]
def tensorIsoIhom (X : C) [IsIso (tensorIhomUnitToEnd X)] :
    tensorRight (dual X) ≅ ihom X :=
  (exactPairing X).tensorIsoIhom

/-- The forward component of `tensorIsoIhom` is the canonical tensor/internal-Hom comparison. -/
@[simp]
theorem tensorIsoIhom_hom_app
    (X M : C) [IsIso (tensorIhomUnitToEnd X)] :
    (tensorIsoIhom X).hom.app M = tensorComparison X M := sorry

/-- For a dualizable object, every component of the canonical tensor/internal-Hom comparison
is an isomorphism. -/
@[stacks 08DQ "canonical tensor-dual/internal-Hom comparison", instance]
theorem isIso_tensorComparison
    (X M : C) [IsIso (tensorIhomUnitToEnd X)] :
    IsIso (tensorComparison X M) := sorry

/-- The canonical isomorphism from a dualizable object to its closed-monoidal bidual. -/
@[stacks 08DQ "canonical bidual isomorphism"]
def bidualIso
    (X : C) [IsIso (tensorIhomUnitToEnd X)] :
    X ≅ dual (dual X) :=
  leftDualIso (exactPairing X)

/-- The forward map of `bidualIso` is the canonical bidual comparison. -/
@[simp]
theorem bidualIso_hom
    (X : C) [IsIso (tensorIhomUnitToEnd X)] :
    (bidualIso X).hom = bidualComparison X := sorry

/-- The canonical bidual comparison of a dualizable object is an isomorphism. -/
@[stacks 08DQ "canonical bidual comparison", instance]
theorem isIso_bidualComparison
    (X : C) [IsIso (tensorIhomUnitToEnd X)] :
    IsIso (bidualComparison X) := sorry

/-- Morphisms from the tensor unit into `M ⊗ dual X` are canonically equivalent to
morphisms from `X` into `M`. -/
@[stacks 08DQ "Hom equivalence"]
def homEquiv (X M : C) [IsIso (tensorIhomUnitToEnd X)] :
    (𝟙_ C ⟶ M ⊗ dual X) ≃ (X ⟶ M) :=
  ((Iso.refl (𝟙_ C)).homCongr ((tensorIsoIhom X).app M)).trans
    MonoidalClosed.curryHomEquiv'.symm

/-- The canonical duality Hom-equivalence is the map obtained from
`tensorComparison` by closed-monoidal uncurrying. -/
@[simp]
theorem homEquiv_apply
    (X M : C) [IsIso (tensorIhomUnitToEnd X)]
    (s : 𝟙_ C ⟶ M ⊗ dual X) :
    homEquiv X M s = homComparison X M s := sorry

/-- The inverse canonical duality Hom-equivalence is coevaluation followed by tensoring the
given morphism with the identity of the dual. -/
@[simp]
theorem homEquiv_symm_apply
    (X M : C) [IsIso (tensorIhomUnitToEnd X)] (f : X ⟶ M) :
    (homEquiv X M).symm f = coevaluation X ≫ f ▷ dual X := sorry

/-- The function underlying the canonical Hom comparison is bijective for a dualizable object. -/
theorem homComparison_bijective
    (X M : C) [IsIso (tensorIhomUnitToEnd X)] :
    Function.Bijective (homComparison X M) := sorry

end MonoidalClosed.Dual

namespace IsRightDualizable

open MonoidalClosed in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Right dualizability makes the canonical tensor-to-endomorphism comparison invertible. -/
theorem isIso_tensorIhomUnitToEnd
    {X : C} (hX : IsRightDualizable X) :
    IsIso (MonoidalClosed.tensorIhomUnitToEnd X) := by
  obtain ⟨p⟩ := hX
  let Y := p.rightDual
  -- The left-tensor adjunction matches the braiding in the specified comparison.
  let q : ExactPairing Y X := p.exact.braidedSwap
  let e := q.curryEvaluationIso
  let r := q.tensorLeftAdjunction.rightAdjointUniq (ihom.adjunction X)
  have hr : uncurry (r.hom.app X) =
      (α_ X Y X).inv ≫ q.evaluation' ▷ X ≫ (λ_ X).hom := by
    have h := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
      q.tensorLeftAdjunction (ihom.adjunction X) X
    change uncurry (r.hom.app X) = q.tensorLeftAdjunction.counit.app X at h
    rw [h]
    change X ◁ (𝟙 (Y ⊗ X)) ≫ (α_ X Y X).inv ≫
      q.evaluation' ▷ X ≫ (λ_ X).hom = _
    simp
  have hu : 𝟙_ C ◁ (unitIsoSelf X).inv ≫ (ihom.ev (𝟙_ C)).app X =
      (λ_ X).hom := by
    have h := conjugateEquiv_counit (Adjunction.id (C := C))
      (ihom.adjunction (𝟙_ C)) (leftUnitorNatIso C).hom X
    change 𝟙_ C ◁ (unitIsoSelf X).inv ≫ (ihom.ev (𝟙_ C)).app X =
      (λ_ X).hom ≫ 𝟙 X at h
    simpa only [Category.comp_id] using h
  have hc : (X ◁ e.hom) ≫ tensorIhomUnitToEnd X =
      (β_ X Y).hom ≫ r.hom.app X := by
    simp only [tensorIhomUnitToEnd, BraidedCategory.braiding_naturality_right_assoc]
    apply uncurry_injective
    simp only [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [hu, hr]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
    rw [← uncurry_eq e.hom, ExactPairing.uncurry_curryEvaluationIso_hom]
  haveI : IsIso ((X ◁ e.hom) ≫ tensorIhomUnitToEnd X) := by
    rw [hc]
    infer_instance
  exact IsIso.of_isIso_comp_left (X ◁ e.hom) (tensorIhomUnitToEnd X)

/-- The closed-monoidal dual of a right-dualizable object is right-dualizable. -/
@[stacks 08DQ "dual perfectness, categorical form"]
theorem dual
    {X : C} (hX : IsRightDualizable X) :
    IsRightDualizable (MonoidalClosed.dual X) := sorry

/-- Tensoring with the closed-monoidal dual of a right-dualizable object represents its
internal Hom. -/
@[stacks 08DQ "tensor/internal-Hom comparison"]
theorem isIso_tensorComparison
    {X : C} (hX : IsRightDualizable X) (M : C) :
    IsIso (MonoidalClosed.Dual.tensorComparison X M) := sorry

/-- The canonical bidual comparison of a right-dualizable object is an isomorphism. -/
@[stacks 08DQ "bidual comparison"]
theorem isIso_bidualComparison
    {X : C} (hX : IsRightDualizable X) :
    IsIso (MonoidalClosed.Dual.bidualComparison X) := sorry

/-- The canonical comparison on morphisms from the tensor unit is bijective for a
right-dualizable object. -/
@[stacks 08DQ "Hom comparison"]
theorem homComparison_bijective
    {X : C} (hX : IsRightDualizable X) (M : C) :
    Function.Bijective (MonoidalClosed.Dual.homComparison X M) := sorry

end IsRightDualizable

end CategoryTheory

namespace CategoryTheory.RightInternalHom

open CategoryTheory.MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 3000 in
/-- For the internal dual, the triangle on the original object implies the triangle on
its dual. Uncurrying detects equality, and the two final evaluations commute by tensor
interchange. No invertibility of a tensor/internal-Hom comparison is needed. -/
theorem coevaluation_evaluation_of_evaluation_coevaluation
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (H : RightInternalHom C) (X : C)
    (η : 𝟙_ C ⟶ X ⊗ (H.hom.obj (Opposite.op X)).obj (𝟙_ C))
    (h : η ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ H.ev X (𝟙_ C) =
      (λ_ X).hom ≫ (ρ_ X).inv) :
    (H.hom.obj (Opposite.op X)).obj (𝟙_ C) ◁ η ≫ (α_ _ _ _).inv ≫
      H.ev X (𝟙_ C) ▷ (H.hom.obj (Opposite.op X)).obj (𝟙_ C) =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  let Y := (H.hom.obj (Opposite.op X)).obj (𝟙_ C)
  let ε : Y ⊗ X ⟶ 𝟙_ C := H.ev X (𝟙_ C)
  have hex : ε ▷ (Y ⊗ X) ≫ (λ_ (Y ⊗ X)).hom ≫ ε =
      (Y ⊗ X) ◁ ε ≫ (ρ_ (Y ⊗ X)).hom ≫ ε := by
    rw [← leftUnitor_naturality, ← Category.assoc, ← whisker_exchange,
      Category.assoc, unitors_equal, rightUnitor_naturality]
  apply (cancel_epi (ρ_ Y).inv).1
  apply (cancel_mono (λ_ Y).hom).1
  simp only [Category.assoc]
  apply H.uncurry_injective
  rw [H.uncurry_eq, H.uncurry_eq]
  change ((ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y ≫ (λ_ Y).hom) ▷ X ≫ ε =
    ((ρ_ Y).inv ≫ (ρ_ Y).hom ≫ (λ_ Y).inv ≫ (λ_ Y).hom) ▷ X ≫ ε
  calc
    ((ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y ≫ (λ_ Y).hom) ▷ X ≫ ε =
        𝟙 (Y ⊗ X) ⊗≫ (Y ◁ η) ▷ X ⊗≫
        (ε ▷ (Y ⊗ X) ≫ (λ_ (Y ⊗ X)).hom ≫ ε) := by monoidal
    _ = 𝟙 (Y ⊗ X) ⊗≫ (Y ◁ η) ▷ X ⊗≫
        ((Y ⊗ X) ◁ ε ≫ (ρ_ (Y ⊗ X)).hom ≫ ε) := by rw [hex]
    _ = 𝟙 (Y ⊗ X) ⊗≫
        Y ◁ (η ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε) ⊗≫ ε := by monoidal
    _ = ((ρ_ Y).inv ≫ (ρ_ Y).hom ≫ (λ_ Y).inv ≫ (λ_ Y).hom) ▷ X ≫ ε := by
      rw [h]
      monoidal

end CategoryTheory.RightInternalHom
