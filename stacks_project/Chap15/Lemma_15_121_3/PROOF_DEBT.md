# API Rationale: Lemma 15.121.3

| Recalled API | Design reason |
|---|---|
| `Module.End.finiteLengthDeterminant_baseChange_pow_closedFiberLength` | Flat local base change raises the determinant by the closed-fiber length, packaging scalar transport and the length formula in one reusable statement. |
| `IsLocalRing.isFiniteLength_baseChange_iff` | The iff gives the exact finiteness criterion across flat local base change and avoids one-directional duplicated instances. |
| `Module.End.finiteLengthDeterminant` | Both sides use the same intrinsic finite-length determinant, with base change reflected only in scalars and exponent. |

The finite-length equivalence is structural infrastructure; the determinant power formula is its
endomorphism consequence.  The closed fiber is canonical and no residue-field basis or length
decomposition is chosen.
