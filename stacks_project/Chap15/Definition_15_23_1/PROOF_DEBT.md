# Definition 15.23.1 API rationale

This chapter file is a tagged recall of the canonical double-dual reflexivity interface and has no
independent proof units.

## API design reasons

| Checked interface | Reason for exposing it |
| --- | --- |
| `Module.IsReflexive R M` | Preserves the source's domain-specialized statement while using the standard class asserting bijectivity of double-dual evaluation. |
| `Module.Dual.eval` | Recalls the canonical map `M -> Dual R (Dual R M)`, so the displayed source formula needs no separately bundled linear map. |
| `Module.IsReflexive` | Records the weaker general owner boundary over commutative semirings and additive commutative monoids, without unnecessary domain or finiteness assumptions. |

The two predicate checks distinguish source context from owner generality. A chapter alias would
split instance search and is therefore not introduced.
