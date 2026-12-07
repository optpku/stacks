# Proof Debt: Principal QuotSMulTop Length

The declarations in `FiniteLength.lean` introduce no new computational data,
notation, or instances.  Their proof obligations are the reusable mathematical
interfaces that should replace the coordinate and localization details in the
chapter files.

| Owner | Required mathematical content |
| --- | --- |
| `QuotSMulTop.isFiniteLength_of_nonzero` | Localize at maximal ideals, use the finite-dimensional fraction-field model locally, and descend finite generation and finite length across the Artinian principal quotient. |
| `QuotSMulTop.length_le_finrank_mul_length_quotient_span_singleton` | Establish the local one-dimensional principal-quotient bound for an arbitrary finite-dimensional fraction-field space, with coordinate/lattice choices confined to the proof. |

The source-facing Chap10 declarations may specialize these owners to
`Fin r → K`; the shared layer must not import chapter files.
