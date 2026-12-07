# Lemma 15.11.8 API rationale

This file is a tagged recall of `ReasLib/RingTheory/Henselian/IntegralPair.lean` and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `ideal_map_henselianRing_of_isIntegral` | Packages the canonical transported ideal as `Ideal.map` and keeps integrality in the theorem assumptions, giving instance search a unique target pair without selecting extra algebra data. |

The integral-transfer theorem remains separate from the more general zero-locus transport API:
the former is the ergonomic construction used after an integral extension, while the latter is
an equivalence between ideals in one ring.
