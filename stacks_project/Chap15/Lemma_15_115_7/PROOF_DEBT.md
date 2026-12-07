# API Rationale: Lemma 15.115.7

| Recalled API | Design reason |
|---|---|
| `DVR.UniformizerRoot.HasUnramifiedCover` | The repeated existence of an unramified uniformizer-root cover is named as a predicate, keeping the TFAE statement compact and reusable. |
| `DVR.UniformizerRoot.isTamelyRamified_tfae_uniformizerRootCover` | A TFAE packages all directions between tameness and the family of root-cover criteria without privileging one presentation. |

The cover condition remains proposition-valued and does not choose a global cover.  The TFAE form
supports consumers that naturally start from any of the equivalent formulations.
