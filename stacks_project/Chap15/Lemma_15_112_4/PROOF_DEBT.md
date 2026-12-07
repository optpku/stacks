# API Rationale: Lemma 15.112.4

| Recalled API | Design reason |
|---|---|
| `ramificationIndex_eq_pow_of_isPurelyInseparable` | Pure inseparability forces the ramification index to a power of the residue characteristic. |
| `exists_uniformizer_generator` | A maximal ideal has an existential uniformizer generator, avoiding a canonical choice. |
| `associated_of_eq` | Equality implies associatedness as the first generic transport bridge. |
| `associated_map` | Associated elements remain associated under ring homomorphisms. |
| `associated_pow` | Associatedness is stable under equal powers. |
| `associated_uniformizer_pow_of_nonzero` | Nonzero elements in a DVR are associated to a unique power of a uniformizer. |
| `uniformizer_power_associated_injective` | Associated powers of a uniformizer have equal exponents, providing numeric uniqueness. |
| `uniformizer_image_associated_uniformizer_pow_ramificationIndex` | The image of a source uniformizer is associated to the target uniformizer raised to the ramification index. |

The main theorem is numeric and choice-independent.  Uniformizers occur only as existential or explicit
proof parameters; the associatedness lemmas isolate every transport step rather than exporting a
chosen uniformizer instance.
