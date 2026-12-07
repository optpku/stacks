# Mapping-cone coordinate API and proof debt

## API design

| Declaration | Role | Design reason |
| --- | --- | --- |
| `chainMapConeTextbookXIso` | explicit coordinate data | Mathlib's `homotopyCofiber` orders the degreewise biproduct as `A[n-1] ⊞ B[n]`; the text uses `B[n] ⊞ A[n-1]`. Composing `XIsoBiprod` with the canonical biproduct braiding records exactly that view without defining a second cone. |
| `chainMap_cone_d_eq_ofComponents` | source-facing matrix formula | The theorem exposes the four differential blocks in the textbook order and keeps all sign and reindexing bookkeeping out of downstream arguments. The cone and its differential remain owned by `HomologicalComplex.homotopyCofiber`. |

`chainMap_cone_d_eq_ofComponents_owner` is a private implementation helper that states the
block matrix in Mathlib's biproduct order. The concrete iso is sampled with `#print axioms`; it
does not depend on `sorryAx`.

## Exact proof-unit manifest

- `chainMap_cone_d_eq_ofComponents_owner`
  - file: `stacks_project/Chap15/15_28_6_1.lean`
  - status: `:= sorry`
  - route: use the owner formulas for the two homotopy-cofiber inclusions/projections.
- `chainMap_cone_d_eq_ofComponents`
  - file: `stacks_project/Chap15/15_28_6_1.lean`
  - status: `:= sorry`
  - route: conjugate the owner block matrix by the biproduct braidings and compare four
    components.
