module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import ReasLib.CategoryTheory.InverseSystem.Positive.Limits
public import ReasLib.CategoryTheory.InverseSystem.Positive.ModuleCat
public import ReasLib.CategoryTheory.InverseSystem.OrderDual.ModuleCat.Limits

/-!
# Limits of Positive Module Inverse Systems

This leaf specializes the generic order-dual linear limit compatibility to the positive-natural
successor map.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.PNatInverseSystem

variable {R : Type u} [Ring R]

/-- The linear map underlying the canonical projection from the limit of a positive inverse system
to its stage `n`. -/
abbrev limitProjectionLinearMap (F : PNatInverseSystem (ModuleCat.{v} R)) [HasLimit F]
    (n : ℕ+) :
    (limit F : ModuleCat.{v} R) →ₗ[R] F.stage n :=
  OrderDualInverseSystem.limitProjectionLinearMap F n

/-- Canonical linear limit projections commute with every transition. -/
theorem limitProjectionLinearMap_comp_transition
    (F : PNatInverseSystem (ModuleCat.{v} R)) [HasLimit F]
    {i j : ℕ+} (hij : i ≤ j) :
    (F.transitionLinearMap hij).comp (F.limitProjectionLinearMap j) =
      F.limitProjectionLinearMap i := by
  exact congrArg ModuleCat.Hom.hom (limit.w F
    (homOfLE (show OrderDual.toDual j ≤ OrderDual.toDual i from hij)))

/-- The linear limit projection to the successor stage followed by the successor transition is
the current-stage linear limit projection. -/
theorem limitProjectionLinearMap_comp_stepLinearMap
    (F : PNatInverseSystem (ModuleCat.{v} R)) [HasLimit F] (n : ℕ+) :
    (F.stepLinearMap n).comp (F.limitProjectionLinearMap (n + 1)) =
      F.limitProjectionLinearMap n := by
  exact congrArg ModuleCat.Hom.hom (limit.w F
    (homOfLE (show OrderDual.toDual (n + 1) ≤ OrderDual.toDual n from
      (PNat.lt_succ_self n).le)))

/-- The coordinate at `m` of the compatible lift of an element at stage `n`:
project down when `m ≤ n`, and recursively lift through successor maps otherwise. -/
def limitProjectionSectionStage
    (F : PNatInverseSystem (ModuleCat.{v} R))
    (h_step : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (n : ℕ+) (x : F.stage n) (m : ℕ+) : F.stage m :=
  PNat.recOn m
    (F.transitionLinearMap (one_le : (1 : ℕ+) ≤ n) x)
    (fun k y ↦ if h : k + 1 ≤ n then F.transitionLinearMap h x
      else Function.surjInv (h_step k) y)

private theorem limitProjectionSectionStage_of_le
    (F : PNatInverseSystem (ModuleCat.{v} R))
    (h_step : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (n : ℕ+) (x : F.stage n) (m : ℕ+) (hm : m ≤ n) :
    limitProjectionSectionStage F h_step n x m = F.transitionLinearMap hm x := by
  cases m using PNat.recOn with
  | one => rfl
  | succ m => simp only [limitProjectionSectionStage, PNat.recOn_succ, dif_pos hm]

/-- Consecutive coordinates of the recursive lift are compatible. -/
theorem limitProjectionSectionStage_step
    (F : PNatInverseSystem (ModuleCat.{v} R))
    (h_step : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (n : ℕ+) (x : F.stage n) (k : ℕ+) :
    F.stepLinearMap k (limitProjectionSectionStage F h_step n x (k + 1)) =
      limitProjectionSectionStage F h_step n x k := by
  by_cases h : k + 1 ≤ n
  · rw [limitProjectionSectionStage_of_le F h_step n x (k + 1) h,
      limitProjectionSectionStage_of_le F h_step n x k
        ((PNat.lt_succ_self k).le.trans h)]
    change ((F.map _).hom.comp (F.map _).hom) x = (F.map _).hom x
    change (F.map _ ≫ F.map _).hom x = (F.map _).hom x
    rw [← F.map_comp]
    rfl
  · simp only [limitProjectionSectionStage, PNat.recOn_succ, dif_neg h]
    exact Function.surjInv_eq (h_step k) _

/-- The recursively chosen coordinates form a compatible family. -/
theorem limitProjectionSectionStage_naturality
    (F : PNatInverseSystem (ModuleCat.{v} R))
    (h_step : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (n : ℕ+) (x : F.stage n) {i j : OrderDual ℕ+} (f : i ⟶ j) :
    (F.map f).hom (limitProjectionSectionStage F h_step n x (OrderDual.ofDual i)) =
      limitProjectionSectionStage F h_step n x (OrderDual.ofDual j) := by
  suffices h : ∀ (a b : ℕ+) (hab : b ≤ a),
      F.transitionLinearMap hab (limitProjectionSectionStage F h_step n x a) =
        limitProjectionSectionStage F h_step n x b from
    h (OrderDual.ofDual i) (OrderDual.ofDual j) (leOfHom f)
  intro a
  induction a using PNat.recOn with
  | one =>
      intro b hb
      have hb' : b = 1 := le_antisymm hb (one_le : (1 : ℕ+) ≤ b)
      subst b
      change (F.map (𝟙 _)).hom _ = _
      simp only [F.map_id, ModuleCat.hom_id, LinearMap.id_apply]
  | succ a ih =>
      intro b hb
      by_cases he : b = a + 1
      · subst b
        change (F.map (𝟙 _)).hom _ = _
        simp only [F.map_id, ModuleCat.hom_id, LinearMap.id_apply]
      · have hba : b ≤ a := PNat.lt_add_one_iff.mp (lt_of_le_of_ne hb he)
        calc
          _ = F.transitionLinearMap hba
              (F.stepLinearMap a (limitProjectionSectionStage F h_step n x (a + 1))) := by
            change (F.map _).hom _ = (F.map _ ≫ F.map _).hom _
            rw [← F.map_comp]
            rfl
          _ = _ := by rw [limitProjectionSectionStage_step]; exact ih b hba

/-- A section of the projection to stage `n`, obtained by projecting below `n`
and recursively choosing preimages under the surjective successor maps above `n`.
The section need not be linear. -/
def limitProjectionSection
    (F : PNatInverseSystem (ModuleCat.{v} R)) [HasLimit F]
    (h_step : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (n : ℕ+) (x : F.stage n) : (limit F : ModuleCat.{v} R) :=
  (Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat.{v} R)) (limit.isLimit F))).symm
      ⟨fun i ↦ limitProjectionSectionStage F h_step n x (OrderDual.ofDual i),
        fun f ↦ limitProjectionSectionStage_naturality F h_step n x f⟩

/-- The recursively lifted compatible family projects to the prescribed element. -/
theorem limitProjectionLinearMap_section
    (F : PNatInverseSystem (ModuleCat.{v} R)) [HasLimit F]
    (h_step : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (n : ℕ+) (x : F.stage n) :
    F.limitProjectionLinearMap n (F.limitProjectionSection h_step n x) = x := by
  change ((forget (ModuleCat.{v} R)).mapCone (limit.cone F)).π.app _ _ = x
  rw [limitProjectionSection, Types.isLimitEquivSections_symm_apply]
  change limitProjectionSectionStage F h_step n x n = x
  rw [limitProjectionSectionStage_of_le F h_step n x n le_rfl]
  change (F.map (𝟙 _)).hom x = x
  simp only [F.map_id, ModuleCat.hom_id, LinearMap.id_apply]

/-- Surjectivity of all successor linear maps makes every canonical limit projection surjective. -/
theorem limitProjectionLinearMap_surjective_of_stepLinearMap_surjective
    (F : PNatInverseSystem (ModuleCat.{v} R)) [HasLimit F]
    (h_step : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (n : ℕ+) :
    Function.Surjective (F.limitProjectionLinearMap n) :=
  fun x ↦ ⟨F.limitProjectionSection h_step n x, F.limitProjectionLinearMap_section h_step n x⟩

end CategoryTheory.PNatInverseSystem
