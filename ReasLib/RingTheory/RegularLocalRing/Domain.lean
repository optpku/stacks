module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Presentation

/-!
# Regular Local Rings Are Domains

Regular local rings are integral domains.
-/

@[expose] public section

universe u

namespace Ideal.AssociatedGraded

/-- In a separated adic filtration, each nonzero element has a finite order.
The intersection hypothesis is explicit so this fact also applies beyond
Noetherian local rings. -/
theorem exists_adic_order {R : Type u} [CommRing R] (I : Ideal R)
    (hseparated : (⨅ n : ℕ, I ^ n) = ⊥) {a : R} (ha : a ≠ 0) :
    ∃ n : ℕ, a ∈ I ^ n ∧ a ∉ I ^ (n + 1) := by
  classical
  have hex : ∃ n : ℕ, a ∉ I ^ n := by
    by_contra! h
    apply ha
    have hmem : a ∈ ⨅ n : ℕ, I ^ n := Ideal.mem_iInf.mpr h
    simpa [hseparated] using hmem
  have hpos : Nat.find hex ≠ 0 := by
    intro hzero
    have hn := Nat.find_spec hex
    simpa [hzero] using hn
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨n, ?_, ?_⟩
  · exact Classical.not_not.mp (Nat.find_min hex (by omega))
  · simpa [hn] using Nat.find_spec hex

/-- If the adic filtration is separated and its associated graded ring has
no zero divisors, then the original ring is a domain. The initial classes
are the actual monomials in the canonical quotient-Rees presentation. -/
theorem isDomain_of_separated {R : Type u} [CommRing R] [Nontrivial R]
    (I : Ideal R) (hseparated : (⨅ n : ℕ, I ^ n) = ⊥)
    [NoZeroDivisors (ring I)] : IsDomain R := by
  have hmul : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0 := by
    intro a b hab
    by_contra! hne
    obtain ⟨m, ham, ham'⟩ := exists_adic_order I hseparated hne.1
    obtain ⟨n, hbn, hbn'⟩ := exists_adic_order I hseparated hne.2
    let p : reesAlgebra I :=
      ⟨Polynomial.monomial m a, reesAlgebra.monomial_mem.mpr ham⟩
    let q : reesAlgebra I :=
      ⟨Polynomial.monomial n b, reesAlgebra.monomial_mem.mpr hbn⟩
    have hpq : p * q = 0 := by
      apply Subtype.ext
      change Polynomial.monomial m a * Polynomial.monomial n b = 0
      simp [Polynomial.monomial_mul_monomial, hab]
    have hclasses :
        Ideal.Quotient.mk (definingIdeal I) p *
          Ideal.Quotient.mk (definingIdeal I) q = 0 := by
      rw [← map_mul, hpq, map_zero]
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hclasses with hp | hq
    · have hcoeff := Presentation.coeff_mem_pow_succ I
        (Ideal.Quotient.eq_zero_iff_mem.mp hp) m
      exact ham' (by simpa [p] using hcoeff)
    · have hcoeff := Presentation.coeff_mem_pow_succ I
        (Ideal.Quotient.eq_zero_iff_mem.mp hq) n
      exact hbn' (by simpa [q] using hcoeff)
  letI : NoZeroDivisors R := ⟨fun {a b} ↦ hmul a b⟩
  exact NoZeroDivisors.to_isDomain (α := R)

end Ideal.AssociatedGraded

namespace IsRegularLocalRing

/-- The dimension-zero case uses only the defining generator count: the
maximal ideal is zero, so the local ring is a field. -/
theorem isField_of_ringKrullDim_eq_zero {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (hdim : ringKrullDim R = 0) : IsField R := by
  apply IsLocalRing.isField_iff_maximalIdeal_eq.mpr
  apply (Submodule.spanFinrank_eq_zero_iff_eq_bot
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R))).mp
  have h := spanFinrank_maximalIdeal (R := R)
  rw [hdim] at h
  exact_mod_cast h

/-- The dimension-zero domain assertion is independent of the positive-dimensional
associated-graded argument. -/
theorem isDomain_of_ringKrullDim_eq_zero {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (hdim : ringKrullDim R = 0) : IsDomain R := by
  letI := (isField_of_ringKrullDim_eq_zero hdim).toField
  infer_instance

/-- A regular local ring is an integral domain. -/
@[stacks 00NP "regular local rings are domains"]
instance isDomain {R : Type u} [CommRing R] [IsRegularLocalRing R] :
    IsDomain R := sorry

end IsRegularLocalRing
