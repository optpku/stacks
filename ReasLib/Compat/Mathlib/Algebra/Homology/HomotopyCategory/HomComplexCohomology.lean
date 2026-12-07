/-
Copyright (c) 2025 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# Compatibility: scalar action on Hom-complex cohomology classes

Vendored from `Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology`
at mathlib commit `e75a902d370b7bc0953464cb6894422ab4b4da86` (read-only snapshot).
The declarations, binders, and bodies below agree with upstream.
At the next mathlib bump, replace this compatibility module by the upstream import.
-/

@[expose] public section

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace CochainComplex

variable (R : Type*) [Ring R] (K L : CochainComplex C ℤ) (n : ℤ)

namespace HomComplex.CohomologyClass

variable {K L n}

@[elab_as_elim, cases_eliminator, induction_eliminator]
lemma rec {motive : CohomologyClass K L n → Prop}
    (mk : ∀ (x : Cocycle K L n), motive (mk x))
    (x : CohomologyClass K L n) :
    motive x := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  exact mk x

section

variable [Linear R C]

instance : SMul R (CohomologyClass K L n) where
  smul r :=
    CohomologyClass.descAddMonoidHom
      ((CohomologyClass.mkAddMonoidHom K L n).comp (AddMonoidHom.smul r)) (fun z hz' ↦ by
        simp only [AddMonoidHom.coe_smul', AddMonoidHom.mem_ker, AddMonoidHom.coe_comp,
          Function.comp_apply, DistribSMul.toAddMonoidHom_apply,
          CohomologyClass.mkAddMonoidHom_apply, CohomologyClass.mk_eq_zero_iff]
        rw [mem_coboundaries_iff _ (n - 1) (by simp)] at hz' ⊢
        obtain ⟨α, hα⟩ := hz'
        exact ⟨r • α, by simp [hα]⟩)

variable {R} in
lemma mk_smul (r : R) (x : Cocycle K L n) : mk (r • x) = r • mk x := rfl

instance : Module R (CohomologyClass K L n) where
  mul_smul r s x := by induction x; simp [← mk_smul, smul_smul]
  one_smul x := by induction x; simp [← mk_smul]
  smul_add r x y := by induction x; induction y; simp [← mk_smul, ← mk_add]
  zero_smul x := by induction x; simp [← mk_smul]
  smul_zero r := by
    nth_rw 1 [← mk_zero]
    rw [← mk_smul, smul_zero, mk_zero]
  add_smul r s x := by induction x; simp [← mk_smul, add_smul]

end

end HomComplex.CohomologyClass

end CochainComplex
