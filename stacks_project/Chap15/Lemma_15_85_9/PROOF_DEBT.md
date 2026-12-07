# API Rationale: Lemma 15.85.9

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.twoTermExtOneAnnihilatedByIdeal_of_h0_iso_of_hneg1_epi` | Transfers the annihilation predicate under the same two-term homology comparison used by scalar cancellation. |
| `CategoryTheory.twoTermExtOneAnnihilatedByIdeal` | Shared canonical predicate from the Ext-annihilation owner. |

The transfer theorem consumes an explicit morphism and homology facts; it does not install
isomorphism or epimorphism evidence as local instances in the chapter facade.
