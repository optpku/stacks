# Proof debt: strong transcendence

The coefficient criterion and its two directional readouts are statement-stage
bridges over Mathlib's `IsStronglyTranscendental`.  No new data or local
instances are needed.

## API design rationale

The canonical owner remains `IsStronglyTranscendental`; the coefficientwise
criterion is exposed as an iff because polynomial extensionality makes the two
forms interchangeable.  The forward readout and reverse constructor are kept
as named companions so callers can consume one direction without repeatedly
unfolding the predicate.  The relation is written with `aeval` and
`algebraMap`, matching Mathlib's polynomial model instead of introducing a
source-specific coefficient package.

| Proof unit | Required mathematical content |
|---|---|
| `IsStronglyTranscendental.iff_mul_coeff_eq_zero` | Unfold the canonical predicate and compare polynomial coefficients using `Polynomial.ext`, `coeff_mul_C`, and `coeff_map`. |
| `IsStronglyTranscendental.mul_coeff_eq_zero` | Specialize the forward direction of the coefficient criterion to the supplied polynomial relation and coefficient index. |
| `IsStronglyTranscendental.of_mul_coeff_eq_zero` | Apply the reverse direction of the coefficient criterion to the supplied coefficientwise hypothesis. |
