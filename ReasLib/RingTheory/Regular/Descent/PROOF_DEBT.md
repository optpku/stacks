# Faithfully flat descent of regular maps: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.Regular.fiberBaseChange` | Names the iterated fiber carrier without introducing a second wrapper type. |
| `RingHom.Regular.fiber_baseChange_faithfullyFlat` | Records faithful flatness after residue-field base change at the module level, avoiding an additional public algebra-map presentation. |
| `RingHom.Regular.fiber_baseChange_algEquiv` | Gives the canonical equivalence between the iterated base-changed fiber and the composite fiber. |
| `RingHom.Regular.of_comp_of_faithfullyFlat` | Owns descent from a regular composite along an explicitly faithfully flat second map. |

`fiberBaseChange` is an abbreviation over a canonical tensor product.
`fiber_baseChange_algEquiv` is explicit noncomputable data built from the
canonical pushout-cancellation equivalence; it must not select inverse data from
a deferred bijectivity proof. The faithful-flat hypotheses remain explicit
because they are local proof inputs, while the scalar tower used by the data
equivalence is canonical structural information.

## Exact proof-unit manifest

The following two declarations in `ReasLib/RingTheory/Regular/Descent.lean` have
bodies exactly `:= sorry`:

1. `RingHom.Regular.fiber_baseChange_faithfullyFlat`
2. `RingHom.Regular.of_comp_of_faithfullyFlat`

The carrier abbreviation and fiber equivalence have explicit bodies. Their
`#print axioms` checks audit the concrete-data boundary independently of the two
Prop-valued proof units.
