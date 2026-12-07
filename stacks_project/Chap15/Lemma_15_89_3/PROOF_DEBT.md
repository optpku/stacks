# API Rationale: Lemma 15.89.3

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.Cech.powerTorsion_eq_bot_tfae` | Packages vanishing of torsion stages and injectivity of the finite localization-family map in one equivalence list. |
| `LocalizedModule.Away.Cech.powerTorsion_eq_bot_of_familyMap_injective` | Fine-grained implication used when only localization injectivity is available. |

The TFAE retains the finite generating family explicitly; the implication avoids forcing callers to
unpack the whole list for the common forward direction.
