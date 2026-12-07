# Lemma 15.17.1 API rationale

This chapter file is a tagged recall of `ReasLib/RingTheory/Ideal/FlatQuotient.lean` and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Ideal.exists_isLeastFlatQuotient` | Returns the least flat-quotient ideal existentially: leastness is canonical, but no global witness must be selected for every Artinian ring and module. |
| `Ideal.top_isFlatQuotient` | Supplies the lattice top base case under generic module assumptions, independent of the Artinian descending-chain argument. |
| `Ideal.IsFlatQuotient.inf` | Exposes binary-intersection closure as the reusable lattice step from which finite intersections and leastness arguments are built. |
| `Ideal.quotientSmulTopModule` | Owns the canonical quotient-ring action used in the predicate, preventing each theorem from rebuilding scalar compatibility on `M / I * top`. |

`IsArtinianRing` appears only on the existence theorem. The action and closure infrastructure stay
at their weaker natural assumptions and introduce no quotient representatives.
