# Projective-flatness proof debt

This leaf provides an explicit-hypothesis companion to Mathlib's canonical
projective-is-flat instance.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `Module.Projective.flat` | 5/5 | Some map-level APIs accept a projectivity proof as an ordinary hypothesis rather than through typeclass search.  This theorem exposes the canonical consequence without introducing a second flatness instance or a local `letI`. |

The `CommSemiring` and additive-monoid boundary matches the canonical
projective/flat definitions; no ring, finite, or Noetherian assumptions are
added.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/Flat/Projective.lean` | `Module.Projective.flat` | `:= sorry` | pending |
