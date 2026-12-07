# Localized length proof debt

This leaf owns the monotonicity comparison for module length under
localization.  It deliberately depends on the canonical `LocalizedModule`
construction instead of exposing the Galois-insertion proof machinery.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `length_localizedModule_le` | 5/5 | A localization cannot increase module length, and the explicit `S : Submonoid R` form works for both away localizations and arbitrary multiplicative systems.  The module and ring remain implicit/canonical while the chosen localization is a visible mathematical input. |

No finite-length, Noetherian, or local-ring hypothesis is added: the extended
length inequality is the generic statement and consumers can specialize it to
finite modules when needed.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/Length/Localization.lean` | `length_localizedModule_le` | `:= sorry` | pending |
