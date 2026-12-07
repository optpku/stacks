# API Rationale: Lemma 15.91.15

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.Tor.isZero_one_extension_cokernel_toLocalizationAway_of_glueingPair` | The cokernel of the canonical localization map is the stable model of `M_f / M`; expressing first-Tor vanishing as `IsZero` avoids dependence on a chosen quotient presentation. |

The owner theorem is generic in the module and the glueing pair. The facade therefore adds no
torsion-free, finite, or Noetherian assumptions and introduces no local categorical instances.
