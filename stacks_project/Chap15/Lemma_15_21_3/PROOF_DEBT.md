# Lemma 15.21.3 API rationale

This file is a tagged recall of the finite-free splitting-extension owner and has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Algebra.exists_finiteFree_baseChange_surjective_splitPolynomialQuotient` | Returns the finite-free base ring, split relation family, and surjective quotient map existentially, preserving all compatibility equations without selecting presentation data. |

Only finiteness of the input algebra is canonical instance data. The extension and polynomial
presentation are genuinely nonunique and therefore stay under `Exists`.
