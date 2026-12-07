# Lemma 15.66.6 integration

This facade owns no declaration; it recalls the `0G8Y` embedding owner. The shared
`DerivedCategory.homologyToSingle` map supplies the stable target for the following checks.

| Recalled API | Design reason |
|---|---|
| `IsPseudoCoherent.exists_finitelyPresented_single_mono` | The source conclusion keeps the finitely presented module and map existential inside `Prop`, so statement-stage proof debt selects no non-Prop model data. |
| `CategoryTheory.to_single_of_differential_cokernel` | The explicit complex-level morphism is independently reusable by later projective and Tor-amplitude constructions. |
| `CategoryTheory.homologyMap_to_single_of_differential_cokernel_mono` | The model-level monomorphism theorem isolates the differential-cokernel calculation before localization to the derived category. |
| `CategoryTheory.homologyToSingle_Q_map_to_single_of_differential_cokernel_mono` | This bridge transports the model map through `Q` and exposes exactly the derived homology monomorphism used by the owner theorem. |
| `CategoryTheory.mono_homologyToSingle_precompose_iso` | Isomorphism-precomposition stability is separate because changing a representative should not require repeating categorical cancellation arguments. |

The Embedding leaf owns all proof debt.
