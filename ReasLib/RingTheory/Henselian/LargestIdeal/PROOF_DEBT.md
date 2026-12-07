# Proof debt: the largest henselian ideal

`largestHenselianIdeal` is the sole concrete data owner.  The maximality
claims are separate propositions so consumers can use the exact order fact
they need without unpacking an existential choice.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `largestHenselianIdeal` | Deterministic supremum of all henselian ideals.  Keeping the `sSup` definition explicit avoids hiding the ideal behind `Classical.choose`. | data, `#print axioms` has no `sorryAx` |
| `largestHenselianIdeal_henselianRing` | Canonical membership proof for the supremum; an instance lets ordinary henselian-pair APIs use the owner directly. | `:= sorry` Prop instance |
| `le_largestHenselianIdeal` | Fine-grained order projection for a named henselian ideal, useful in monotonicity arguments. | `:= sorry` |
| `isGreatest_largestHenselianIdeal` | Bundled greatest-element view, preserving the complete order statement for lattice consumers. | `:= sorry` |
| `exists_largest_henselianIdeal` | Source-facing existential corollary (`Lemma 15.11.15`, tag `0G1S`); it is genuine existence, not a data replacement. | `:= sorry` |

The global ring assumptions are exactly those needed for the henselian-pair
predicate; no local or noetherian hypothesis is added.

## Proof-unit manifest

1. `largestHenselianIdeal_henselianRing` --
   `ReasLib/RingTheory/Henselian/LargestIdeal.lean`.
2. `le_largestHenselianIdeal` -- same file.
3. `isGreatest_largestHenselianIdeal` -- same file.
4. `exists_largest_henselianIdeal` -- same file.
