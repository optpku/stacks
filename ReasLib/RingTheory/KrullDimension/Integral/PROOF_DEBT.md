# Integral-extension Krull-dimension API proof debt

`Integral.lean` owns the map-level and algebra-level dimension statements
used by Lemmas 10.112.3 and 10.112.4 (Stacks `00OJ`/`00OK`). Every theorem is proposition-valued and remains
`:= sorry` at the statement stage; no dimension witness or ring map data is
constructed by a placeholder.

## API rationale

| Declaration | Reuse | Reuse reason |
| --- | --- | --- |
| `RingHom.IsIntegral.ringKrullDim_le` | 5/5 | The canonical root takes an explicit integral `RingHom`, so it applies beyond an ambient `Algebra` instance and uses only the two commutative-ring structures. |
| `RingHom.IsIntegral.ringKrullDim_eq_of_injective` | 5/5 | The equality is factored from the inequality plus injectivity at the map layer; callers with a non-algebraic ring hom do not need to manufacture an `Algebra`. |
| `ringKrullDim_le_of_isIntegral` | 5/5 | Ergonomic typeclass-driven companion matching the common `Algebra.IsIntegral` setup used by Chap15. It is a thin view, not a second owner. |
| `ringKrullDim_eq_of_injective_algebraMap_of_isIntegral` | 4/5 | Algebra-facing equality companion keeps the injectivity side condition explicit and avoids forcing every downstream proof through the map-level namespace. |

The source recall `Lemma_10.112.3` imports this leaf directly. The Chap15
consumer also imports the leaf directly, so the shared layer has no reverse
dependency on Chapter 10.

## Proof-unit manifest

| File | Declaration | Body | Status |
| --- | --- | --- | --- |
| `ReasLib/RingTheory/KrullDimension/Integral.lean` | `RingHom.IsIntegral.ringKrullDim_le` | `:= sorry` | pending |
| `ReasLib/RingTheory/KrullDimension/Integral.lean` | `RingHom.IsIntegral.ringKrullDim_eq_of_injective` | `:= sorry` | pending |
| `ReasLib/RingTheory/KrullDimension/Integral.lean` | `ringKrullDim_le_of_isIntegral` | `:= sorry` | pending |
| `ReasLib/RingTheory/KrullDimension/Integral.lean` | `ringKrullDim_eq_of_injective_algebraMap_of_isIntegral` | `:= sorry` | pending |
