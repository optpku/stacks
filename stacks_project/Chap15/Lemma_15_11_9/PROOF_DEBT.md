# Lemma 15.11.9 API rationale

This chapter file recalls the quotient decomposition theorem from
`ReasLib/RingTheory/Henselian/PairQuotient.lean` and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `henselianRing_iff_henselianRing_and_quotient_henselianRing` | Records the exact two-stage criterion for `I <= J`: Henselianity along `J` is decomposed into the lower pair and the induced quotient pair, with the mapped ideal shown explicitly. |

The inclusion proof stays an explicit proposition because it determines the quotient ideal but is
not canonical typeclass data. The biconditional supports both descent and assembly arguments.
