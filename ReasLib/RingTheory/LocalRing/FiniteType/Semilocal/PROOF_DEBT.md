# Proof Debt: Semilocal Finite-Type Algebras

This leaf records the closed-point finiteness conclusion needed from the
one-dimensional finite-type situation. It deliberately returns an instance
proposition about `MaximalSpectrum S` rather than packaging a new semilocal
ring structure.

## API design

| Declaration | Role and design reason | Assumption boundary |
| --- | --- | --- |
| `MaximalSpectrum.finite_of_finiteType_fractionRing` | Places the result in `MaximalSpectrum`, the object whose finiteness is proved, and exposes `Finite (MaximalSpectrum S)` directly to typeclass search. This is more reusable than a source-specific enumeration of maximal ideals. | The base is a Noetherian local domain of Krull dimension at most one; the target is a finite-type domain; the explicit fraction-field algebra tower and finite-dimensionality express the generic finiteness input without choosing bases. |

`R` is explicit because it determines the fraction-field extension, while
`S` is inferred from the target spectrum and tower. No `Fintype` or chosen
enumeration is exposed: `Finite` is the invariant mathematical conclusion.

## Proof-unit manifest

The theorem body below is statement-stage proof debt and is exactly `:= sorry`
in `ReasLib/RingTheory/LocalRing/FiniteType/Semilocal.lean`.

1. `MaximalSpectrum.finite_of_finiteType_fractionRing`
