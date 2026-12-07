# API Rationale: Lemma 15.89.9

| Recalled API | Design reason |
|---|---|
| `tensorBaseChange_bijective_of_isIdealPowerTorsion_of_quotientMapBijective` | Generic tensor-unit bijectivity theorem from compatible positive-power quotient comparisons. |
| `adicCompletion_quotientMap_bijective` | Completion-specific quotient comparison supplying the generic theorem's hypothesis. |
| `tensorAdicCompletion_bijective_of_isIdealPowerTorsion` | Ergonomic adic-completion specialization for ideal-power torsion modules. |

The generic theorem uses the library's canonical tensor-unit orientation; tensor symmetry accounts
for the source orientation.  Completion facts remain a specialization rather than assumptions of
the root API.
