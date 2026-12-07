module

public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Endomorphisms detected on a submodule quotient

@stack 0H7M

This leaf records the two elementary endomorphism criteria used by quotient-gluing arguments.  The
submodule is arbitrary; ideal multiples and other concrete presentations belong to their own
specialized leaves.
-/

@[expose] public section

universe u v

namespace LinearMap

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- An endomorphism that is the identity on a submodule and on the corresponding quotient is
bijective. -/
@[stacks 0H7M "endomorphism identity on a submodule and quotient"]
theorem bijective_of_id_on_submodule_quotient
    (a : M →ₗ[R] M) (N : Submodule R M)
    (hN : ∀ x ∈ N, a x = x)
    (hQ : ∀ x : M, (Submodule.mkQ N) (a x) = (Submodule.mkQ N) x) :
    Function.Bijective a := sorry

/-- If two submodules meet trivially, an endomorphism preserving the first one and acting as the
identity modulo the second one fixes the first one pointwise. For the ideal-multiple argument in
Stacks 0H7M, see the separate criteria in `QuotientByIdeal.Endomorphism`. -/
@[stacks 0H7M "endomorphism fixed points from a quotient identity"]
theorem eq_on_of_id_on_quotient
    (N K : Submodule R M) (hNK : N ⊓ K = ⊥) (a : M →ₗ[R] M)
    (hQ : ∀ x : M, (Submodule.mkQ K) (a x) = (Submodule.mkQ K) x)
    (hN : ∀ x ∈ N, a x ∈ N) :
    ∀ x ∈ N, a x = x := by
  intro x hx
  have hd : a x - x ∈ N ⊓ K :=
    ⟨N.sub_mem (hN x hx) hx, (Submodule.Quotient.eq K).mp (hQ x)⟩
  have hz : a x - x = 0 := by
    simpa [hNK] using hd
  exact sub_eq_zero.mp hz

end LinearMap
