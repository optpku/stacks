module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Multiplicity
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Tactic.Linarith

/-!
# Short Exact Sequences of Two-Periodic Complexes

This file records finite-length and multiplicity consequences of a short exact sequence of
two-periodic cochain complexes of modules.
-/

@[expose] public section

universe u v

open CategoryTheory

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [Ring R]
variable {S : ShortComplex (CochainComplex (ModuleCat.{v} R) (ZMod 2))}

/-- The middle length of an exact complex is the sum of the two image lengths. -/
private theorem length_eq_range_add_range (T : ShortComplex (ModuleCat.{v} R))
    (hT : T.Exact) :
    Module.length R T.X₂ = Module.length R T.f.hom.range +
      Module.length R T.g.hom.range := by
  exact Module.length_eq_add_of_exact T.f.hom.range.subtype T.g.hom.rangeRestrict
    (Submodule.subtype_injective _) (LinearMap.surjective_rangeRestrict _)
    (by rw [LinearMap.exact_iff, Submodule.range_subtype,
      LinearMap.ker_rangeRestrict, hT.moduleCat_range_eq_ker])

/-- Finite length passes to the middle of an exact complex. -/
private theorem finiteLength_middle (T : ShortComplex (ModuleCat.{v} R))
    (hT : T.Exact) (h₁ : IsFiniteLength R T.X₁) (h₃ : IsFiniteLength R T.X₃) :
    IsFiniteLength R T.X₂ := by
  have hf := h₁.of_surjective (LinearMap.surjective_rangeRestrict T.f.hom)
  have hg := h₃.of_injective (Submodule.subtype_injective T.g.hom.range)
  rw [← Module.length_ne_top_iff, length_eq_range_add_range T hT]
  exact ne_of_lt (ENat.add_lt_top.mpr
    ⟨(Module.length_ne_top_iff.mpr hf).lt_top,
      (Module.length_ne_top_iff.mpr hg).lt_top⟩)

/-- Additivity for image lengths, with values in the integers. -/
private theorem intLength_eq_range_add_range (T : ShortComplex (ModuleCat.{v} R))
    (hT : T.Exact) (h₂ : IsFiniteLength R T.X₂) :
    ((Module.length R T.X₂).toNat : ℤ) =
      ((Module.length R T.f.hom.range).toNat : ℤ) +
        ((Module.length R T.g.hom.range).toNat : ℤ) := by
  have hf := h₂.of_injective (Submodule.subtype_injective T.f.hom.range)
  have hg := h₂.of_surjective (LinearMap.surjective_rangeRestrict T.g.hom)
  rw [length_eq_range_add_range T hT,
    ENat.toNat_add (Module.length_ne_top_iff.mpr hf) (Module.length_ne_top_iff.mpr hg),
    Nat.cast_add]

/-- If the middle and right complexes in a short exact sequence of two-periodic complexes
have finite-length homology in both degrees, then so does the left complex. -/
theorem finiteHomology_X₁ (hS : S.ShortExact)
    (h₂₀ : IsFiniteLength R (S.X₂.homology 0))
    (h₂₁ : IsFiniteLength R (S.X₂.homology 1))
    (h₃₀ : IsFiniteLength R (S.X₃.homology 0))
    (h₃₁ : IsFiniteLength R (S.X₃.homology 1)) :
    IsFiniteLength R (S.X₁.homology 0) ∧ IsFiniteLength R (S.X₁.homology 1) := by
  constructor
  · exact finiteLength_middle _ (hS.homology_exact₁ 1 0 (by decide)) h₃₁ h₂₀
  · exact finiteLength_middle _ (hS.homology_exact₁ 0 1 (by decide)) h₃₀ h₂₁

/-- If the left and right complexes in a short exact sequence of two-periodic complexes
have finite-length homology in both degrees, then so does the middle complex. -/
theorem finiteHomology_X₂ (hS : S.ShortExact)
    (h₁₀ : IsFiniteLength R (S.X₁.homology 0))
    (h₁₁ : IsFiniteLength R (S.X₁.homology 1))
    (h₃₀ : IsFiniteLength R (S.X₃.homology 0))
    (h₃₁ : IsFiniteLength R (S.X₃.homology 1)) :
    IsFiniteLength R (S.X₂.homology 0) ∧ IsFiniteLength R (S.X₂.homology 1) := by
  exact ⟨finiteLength_middle _ (hS.homology_exact₂ 0) h₁₀ h₃₀,
    finiteLength_middle _ (hS.homology_exact₂ 1) h₁₁ h₃₁⟩

/-- If the left and middle complexes in a short exact sequence of two-periodic complexes
have finite-length homology in both degrees, then so does the right complex. -/
theorem finiteHomology_X₃ (hS : S.ShortExact)
    (h₁₀ : IsFiniteLength R (S.X₁.homology 0))
    (h₁₁ : IsFiniteLength R (S.X₁.homology 1))
    (h₂₀ : IsFiniteLength R (S.X₂.homology 0))
    (h₂₁ : IsFiniteLength R (S.X₂.homology 1)) :
    IsFiniteLength R (S.X₃.homology 0) ∧ IsFiniteLength R (S.X₃.homology 1) := by
  constructor
  · exact finiteLength_middle _ (hS.homology_exact₃ 0 1 (by decide)) h₂₀ h₁₁
  · exact finiteLength_middle _ (hS.homology_exact₃ 1 0 (by decide)) h₂₁ h₁₀

/-- The degree-zero-minus-degree-one homology multiplicity is additive in a short exact
sequence of two-periodic complexes whose homology modules have finite length. -/
theorem multiplicity_eq_add (hS : S.ShortExact)
    (h₁₀ : IsFiniteLength R (S.X₁.homology 0))
    (h₁₁ : IsFiniteLength R (S.X₁.homology 1))
    (h₂₀ : IsFiniteLength R (S.X₂.homology 0))
    (h₂₁ : IsFiniteLength R (S.X₂.homology 1))
    (h₃₀ : IsFiniteLength R (S.X₃.homology 0))
    (h₃₁ : IsFiniteLength R (S.X₃.homology 1)) :
    CochainComplex.multiplicity S.X₂ h₂₀ h₂₁ =
      CochainComplex.multiplicity S.X₁ h₁₀ h₁₁ +
        CochainComplex.multiplicity S.X₃ h₃₀ h₃₁ := by
  have h₀ := intLength_eq_range_add_range _ (hS.homology_exact₁ 1 0 (by decide)) h₁₀
  have h₁ := intLength_eq_range_add_range _ (hS.homology_exact₂ 0) h₂₀
  have h₂ := intLength_eq_range_add_range _ (hS.homology_exact₃ 0 1 (by decide)) h₃₀
  have h₃ := intLength_eq_range_add_range _ (hS.homology_exact₁ 0 1 (by decide)) h₁₁
  have h₄ := intLength_eq_range_add_range _ (hS.homology_exact₂ 1) h₂₁
  have h₅ := intLength_eq_range_add_range _ (hS.homology_exact₃ 1 0 (by decide)) h₃₁
  dsimp only at h₀ h₁ h₂ h₃ h₄ h₅
  unfold CochainComplex.multiplicity
  linarith

end CategoryTheory.ShortComplex.ShortExact
