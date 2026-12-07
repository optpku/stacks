module

public import Mathlib.RingTheory.PowerSeries.Basic
public import ReasLib.RingTheory.Flatness.MittagLeffler.Pi

@[expose] public section

/-!
# Formal Power Series as Flat Mittag-Leffler Modules

Multivariate formal power series are products of copies of the coefficient ring. They are flat
over a coherent coefficient ring and Mittag-Leffler over a Noetherian coefficient ring.
-/

universe u v

namespace Module.Flat

variable {R : Type u} [CommRing R]
variable {σ : Type v}

/-- Multivariate formal power series over a coherent ring are flat over the coefficient ring. -/
@[stacks 059T "flatness of multivariate formal power series"]
instance mvPowerSeries [IsCoherentRing R] : Module.Flat R (MvPowerSeries σ R) :=
  inferInstanceAs (Module.Flat R ((σ →₀ ℕ) → R))

end Module.Flat

namespace Module.MittagLeffler

variable {R : Type u} [CommRing R]
variable {σ : Type v}

/-- Multivariate formal power series over a Noetherian ring are Mittag-Leffler over the
coefficient ring. -/
@[stacks 059T "Mittag-Leffler multivariate formal power series"]
instance mvPowerSeries [IsNoetherianRing R] : MittagLeffler R (MvPowerSeries σ R) :=
  inferInstanceAs (MittagLeffler R ((σ →₀ ℕ) → R))

end Module.MittagLeffler

namespace PowerSeries

/-- The coefficient of multiplication by an integer constant is the corresponding integer
multiple of the coefficient.

Vendored verbatim from `Mathlib/RingTheory/PowerSeries/Basic.lean`, commit `d0207795ac79`.
On the next mathlib bump, remove this declaration in favor of the upstream declaration;
any compatibility alias must point to that upstream owner. -/
@[simp] lemma coeff_intCast_mul {R : Type*} [Ring R] {φ : R⟦X⟧} {a : ℤ} {n : ℕ} :
    coeff n ((a : R⟦X⟧) * φ) = a * coeff n φ := by
  simpa using coeff_C_mul n φ a

/-- Coefficients commute with the canonical integer scalar action on integer power series. -/
theorem coeff_int_smul (n : ℤ) (f : ℤ⟦X⟧) (i : ℕ) :
    coeff i (n • f) = n * coeff i f := by
  rw [zsmul_eq_mul, coeff_intCast_mul, Int.cast_id]

/-- The canonical integer-module structure on `ℤ⟦X⟧` is flat. -/
@[stacks 059Y "flatness of integer power series"]
instance intFlat : Module.Flat ℤ ℤ⟦X⟧ := by
  have h := Module.Flat.mvPowerSeries (R := ℤ) (σ := Unit)
  convert h using 1 <;> rfl

/-- The canonical integer-module structure on `ℤ⟦X⟧` is Mittag-Leffler. -/
@[stacks 059Y "Mittag-Leffler integer power series"]
instance intMittagLeffler : Module.MittagLeffler ℤ ℤ⟦X⟧ := by
  have h := Module.MittagLeffler.mvPowerSeries (R := ℤ) (σ := Unit)
  convert h using 1 <;> rfl

end PowerSeries

namespace MvPowerSeries

variable {R : Type u} [CommRing R]

/-- Arbitrary-variable multivariate formal power series over a Noetherian ring are flat and
Mittag-Leffler over the coefficient ring. -/
theorem flat_mittagLeffler [IsNoetherianRing R] (σ : Type v) :
    Module.Flat R (MvPowerSeries σ R) ∧
      Module.MittagLeffler R (MvPowerSeries σ R) :=
  ⟨inferInstance, inferInstance⟩

/-- Finite-variable formal power series over a Noetherian ring are flat
and Mittag-Leffler over the coefficient ring. -/
@[stacks 059T]
theorem fin_flat_mittagLeffler [IsNoetherianRing R] (n : ℕ) :
    Module.Flat R (MvPowerSeries (Fin n) R) ∧
      Module.MittagLeffler R (MvPowerSeries (Fin n) R) :=
  flat_mittagLeffler (Fin n)

end MvPowerSeries
