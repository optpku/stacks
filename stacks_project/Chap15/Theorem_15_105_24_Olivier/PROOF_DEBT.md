# API Rationale: Theorem 15.105.24

| Recalled API | Design reason |
|---|---|
| `Algebra.WeaklyEtale.isEpi_of_isLocalHom_of_strictHenselianLocalRing` | The epimorphism step is exposed independently because it is the categorical core of Olivier's theorem. |
| `Algebra.WeaklyEtale.algebraMap_bijective_of_isLocalHom_of_strictHenselianLocalRing` | The final theorem combines epimorphy, locality, and strict henselianity into bijectivity of the canonical algebra map. |

The map is canonical data supplied by the algebra structure; theorems only add properties.  Keeping
the epimorphism criterion atomic supports downstream descent arguments that do not require full
bijectivity.
