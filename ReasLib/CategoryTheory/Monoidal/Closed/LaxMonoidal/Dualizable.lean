module

public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.Monoidal.Duality.Functor
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.Tactic.CrossRefAttribute

/-!
# Internal Hom comparisons on dualizable objects

The internal-Hom comparison of a strong monoidal functor is invertible when its contravariant
argument is right-dualizable.  This is the generic mechanism behind pullback/internal-Hom
comparison theorems for perfect complexes.
-/

@[expose] public section

open CategoryTheory.MonoidalClosed
open CategoryTheory.MonoidalCategory

noncomputable section

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.Functor.LaxMonoidal.InternalHom

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

set_option backward.isDefEq.respectTransparency false in
/-- For the left-tensor closed convention, an explicit left dual makes the existing
internal-Hom comparison invertible. No braiding, or compatibility with a braiding, is needed. -/
theorem isIso_of_exactPairingLeft {X X' : C} [Closed X] [Closed (F.obj X)]
    (p : ExactPairing X' X) (Y : C) :
    IsIso (comparison F X Y) := by
  let e := p.tensorLeftAdjunction.rightAdjointUniq (ihom.adjunction X)
  let d := (p.map F).tensorLeftAdjunction.rightAdjointUniq (ihom.adjunction (F.obj X))
  have he : X ◁ e.hom.app Y ≫ (ihom.ev X).app Y =
      (α_ X X' Y).inv ≫ p.evaluation' ▷ Y ≫ (λ_ Y).hom := by
    have h := Adjunction.rightAdjointUniq_hom_app_counit
      p.tensorLeftAdjunction (ihom.adjunction X) Y
    change X ◁ e.hom.app Y ≫ (ihom.ev X).app Y = _ at h
    rw [h]
    change X ◁ 𝟙 (X' ⊗ Y) ≫ (α_ X X' Y).inv ≫
      p.evaluation' ▷ Y ≫ (λ_ Y).hom = _
    simp
  have hd : F.obj X ◁ d.hom.app (F.obj Y) ≫
      (ihom.ev (F.obj X)).app (F.obj Y) =
      (α_ (F.obj X) (F.obj X') (F.obj Y)).inv ≫
        p.mapEvaluation F ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom := by
    have h := Adjunction.rightAdjointUniq_hom_app_counit
      (p.map F).tensorLeftAdjunction (ihom.adjunction (F.obj X)) (F.obj Y)
    change F.obj X ◁ d.hom.app (F.obj Y) ≫
      (ihom.ev (F.obj X)).app (F.obj Y) = _ at h
    rw [h]
    change F.obj X ◁ 𝟙 (F.obj X' ⊗ F.obj Y) ≫
      (α_ (F.obj X) (F.obj X') (F.obj Y)).inv ≫
      p.mapEvaluation F ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom = _
    simp
  have hc : F.map (e.hom.app Y) ≫ comparison F X Y =
      (Functor.Monoidal.μIso F X' Y).inv ≫ d.hom.app (F.obj Y) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_comparison, uncurry_natural_left]
    rw [uncurry_eq, hd]
    dsimp only [evaluation]
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp, he]
    rw [F.map_comp, F.map_comp, Functor.Monoidal.map_associator_inv,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor]
    dsimp only [tensorLeft, curriedTensor]
    dsimp only [ExactPairing.mapEvaluation]
    simp only [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
      Functor.Monoidal.εIso_inv, MonoidalCategory.comp_whiskerRight,
      Category.assoc, Functor.Monoidal.μ_δ_assoc]
  haveI : IsIso (F.map (e.hom.app Y) ≫ comparison F X Y) := by
    rw [hc]
    infer_instance
  exact IsIso.of_isIso_comp_left (F.map (e.hom.app Y)) (comparison F X Y)

/-- A strong monoidal functor preserves the left-tensor internal Hom out of a
left-dualizable object. -/
theorem isIso_of_isLeftDualizable {X : C} [Closed X] [Closed (F.obj X)]
    (hX : IsLeftDualizable X) (Y : C) :
    IsIso (comparison F X Y) := by
  obtain ⟨p⟩ := hX
  exact isIso_of_exactPairingLeft F p.exact Y

/-- In a braided source, right dualizability suffices for the existing comparison.
The strong monoidal functor need not preserve the braiding. -/
theorem isIso_of_isRightDualizable_of_braided [BraidedCategory C]
    {X : C} [Closed X] [Closed (F.obj X)]
    (hX : IsRightDualizable X) (Y : C) :
    IsIso (comparison F X Y) :=
  isIso_of_isLeftDualizable F hX.isLeftDualizable Y

/-- A strong monoidal functor preserves the internal Hom out of a right-dualizable object. -/
@[stacks 0GM7 "generic dualizable criterion"]
theorem isIso_of_isRightDualizable {X : C} [Closed X] [Closed (F.obj X)]
    (hX : IsRightDualizable X) (Y : C) :
    IsIso (comparison F X Y) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- A strong monoidal functor preserves the internal Hom out of a tensor-invertible object.
This criterion uses the closed adjunctions and reflects invertibility after tensoring. -/
theorem isIso_of_isInvertible {X : C} [Closed X] [Closed (F.obj X)]
    (hX : MonoidalCategory.isInvertibleObject X) (Y : C) :
    IsIso (comparison F X Y) := by
  letI := hX
  letI : MonoidalCategory.isInvertibleObject (F.obj X) :=
    MonoidalCategory.isInvertibleObject.map F X
  letI hEv : IsIso ((ihom.ev X).app Y) :=
    inferInstanceAs (IsIso ((ihom.adjunction X).counit.app Y))
  letI hEvF : IsIso ((ihom.ev (F.obj X)).app (F.obj Y)) :=
    inferInstanceAs (IsIso ((ihom.adjunction (F.obj X)).counit.app (F.obj Y)))
  haveI hComp : IsIso (MonoidalCategory.whiskerLeft (F.obj X) (comparison F X Y) ≫
      (ihom.ev (F.obj X)).app (F.obj Y)) := by
    rw [comparison_ev]
    dsimp only [evaluation]
    infer_instance
  haveI hWhisker : IsIso (MonoidalCategory.whiskerLeft (F.obj X) (comparison F X Y)) :=
    IsIso.of_isIso_comp_right _ ((ihom.ev (F.obj X)).app (F.obj Y))
  apply (isIso_iff_of_reflects_iso (comparison F X Y)
    (MonoidalCategory.tensorLeft (F.obj X))).mp
  exact hWhisker

end CategoryTheory.Functor.LaxMonoidal.InternalHom
