# Galois integral-closure proof debt

This leaf owns the profinite Galois action on an integral closure for Stacks tag `0BRK`; its
prime-orbit theorem also owns the maximal-ideal specialization used by tag `09EA`.

## API design

The action is Mathlib's canonical `Gal(L/K)` action restricted to `integralClosure A L`; no
second `MulSemiringAction` is installed. `IsGaloisGroup` and `ContinuousSMul` are canonical class
facts for that action. The final theorem exposes prime-orbit transitivity without packaging a
chosen group element as data.

## Proof unit manifest

| Declaration | Proof body | Status |
| --- | --- | --- |
| `integralClosure.isFractionRing_of_isGalois` | `:= sorry` | pending |
| `integralClosure.isGaloisGroup` | `:= sorry` | pending |
| `integralClosure.continuousSMul` | `:= sorry` | pending |
| `integralClosure.exists_smul_eq_of_under_eq` | `:= sorry` | pending |

The intended route is Mathlib's algebraic integral-closure fraction-field theorem, followed by
`IsGaloisGroup.of_isFractionRing`. Continuity is checked through open stabilizers, and prime
transitivity is then exactly the profinite invariant theorem.
