# Lemma 15.11.11 API rationale

This file is a tagged recall of `ReasLib/RingTheory/Henselian/Product.lean` and has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `henselianRing_pi_iff` | Gives the symmetric product criterion as a rewrite theorem, allowing arbitrary component families without committing callers to instance search. |
| `HenselianRing.of_pi` | Extracts one component from a Henselian product pair; the method form keeps the known product proof as the principal input. |
| `pi_henselianRing` | Constructs the canonical product instance from component instances, so routine downstream products elaborate without a local adapter. |

The theorem, elimination method, and construction instance are separate because they serve
rewriting, descent, and typeclass synthesis respectively. No finite-index assumption is added.
