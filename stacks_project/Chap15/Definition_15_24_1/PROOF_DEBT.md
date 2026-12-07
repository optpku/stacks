# Definition 15.24.1 API rationale

This file is a tagged recall of the canonical content-ideal predicate and its elimination API; it
has no independent proof units.

## API design reasons

| Checked interface | Reason for exposing it |
| --- | --- |
| `IsContentIdeal x I` | Keeps the source's flat-module context visible as a typed specialization while reusing the generic least-ideal predicate. |
| `IsContentIdeal` | Records the weaker owner boundary for arbitrary modules over a commutative semiring; flatness is not part of the definition. |
| `IsContentIdeal.iff` | Expands the predicate into membership and leastness for direct construction and rewriting. |
| `IsContentIdeal.mem` | Provides the common containment projection `x in I * M` without unpacking the conjunction manually. |
| `IsContentIdeal.le` | Provides the leastness projection against an arbitrary competing ideal. |
| `IsContentIdeal.unique` | Shows two supplied content ideals agree, preserving canonicity without globally selecting one. |

The typed check and generic owner are distinct design layers. The API exposes only leastness facts,
not a chosen content ideal for every element.
