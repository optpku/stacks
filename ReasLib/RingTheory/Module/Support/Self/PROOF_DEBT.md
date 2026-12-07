# Regular-module support proof debt

This leaf owns the ring-level specialization of module support to the regular
module.  It is intentionally a single theorem rather than a duplicate support
definition.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `Module.support_self_eq_univ` | 5/5 | The regular module is the canonical test object for support.  Naming the equality lets ring-level arguments specialize generic support theorems without unfolding annihilators or prime membership. |

Only `[CommRing R]` is needed; no nontriviality, Noetherianity, or finite
generation is smuggled into this specialization.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/Module/Support/Self.lean` | `Module.support_self_eq_univ` | `:= sorry` | pending |
