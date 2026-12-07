module

public import Mathlib.RingTheory.NoetherNormalization

@[expose] public section

universe u v

namespace Algebra

/-- Compatibility alias for `exists_finite_inj_algHom_of_fg`.
Use the mathlib theorem for Noether normalization. -/
@[deprecated (since := "2026-11-19")]
alias exists_injective_finite_mvPolynomial := exists_finite_inj_algHom_of_fg

end Algebra
