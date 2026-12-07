# Proof debt: detecting non-pth-powers by derivations

## API design

| Declaration | API reason |
|---|---|
| `Derivation.exists_apply_ne_zero_of_not_exists_pthRoot` | States the source's observable conclusion directly: some absolute derivation detects `f`.  The complete-local base is existential because the source assumes that `B` is finite type over some such ring; selecting one as persistent data would be artificial. |

Primality of `p` and `CharP B p` are canonical typeclass facts.  The non-root condition is written
in `FractionRing B`, avoiding a chosen fraction-field model, while the derivation remains an
existential witness inside a proposition.  No Cohen presentation, polynomial factorization, or
power-series model is exposed.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `Derivation.exists_apply_ne_zero_of_not_exists_pthRoot` | `ReasLib/RingTheory/Derivation/NonPthPower.lean` | Replace the base by a regular complete local source, use finite type factorization and the p-basis/Kahler criterion to produce a detecting derivation, then extend it across the away localization. |

