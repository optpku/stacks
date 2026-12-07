module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization

universe u

@[expose] public section

namespace Projectivization

/-- Compatibility abbreviation for `Projectivization.logHeight` on rational projective space. -/
noncomputable abbrev rationalLogHeight (n : ℕ)
    (p : Projectivization ℚ (Fin (n + 1) → ℚ)) : ℝ := logHeight p

end Projectivization
