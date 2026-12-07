# Lemma 15.59.14 integration

The source specializes the generic derived-tensor braiding to module categories through canonical
instances; it does not define a module-specific symmetry.

## API design reasons

| Recalled API | Design reason |
|---|---|
| `DerivedTensor.Bifunctor.comm` | Objectwise component of the single generic braiding data owner. |
| `comm_hom_naturality` | Gives simultaneous functoriality in both variables, avoiding chapter-local rewrite lemmas. |
| `braiding_hom_counit` | Records the essential Koszul-sign compatibility through the derived counit. |

The source has no proof units. Explicit map construction and proposition-valued coherence debt are
documented in the braiding owner's leaf debt file.
