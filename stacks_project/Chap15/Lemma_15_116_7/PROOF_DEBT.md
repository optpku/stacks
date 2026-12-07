# API Rationale: Lemma 15.116.7

| Recalled API | Design reason |
|---|---|
| `DVR.Field.exists_totallyRamified_with_uniformizer` | The theorem produces a totally ramified extension with a prescribed uniformizer relation, leaving the noncanonical extension existential. |
| `DVR.UniformizerCongruence` | Uniformizer congruence is bundled as witness data because its element, exponent, and congruence law must remain coherent. |
| `DVR.UniformizerCongruence.spec` | The specification theorem exposes the defining equation without requiring consumers to inspect structure fields. |
| `DVR.UniformizerCongruence.nonempty_iff` | The nonemptiness criterion separates existence of congruence data from any particular chosen witness. |

The owner provides an explicit witness type plus proposition-level existence and specification
theorems.  This makes the construction usable while avoiding a globally preferred uniformizer or
extension.
