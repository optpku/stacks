# API Rationale: Remark 15.72.2

| Recalled API | Design reason |
|---|---|
| `InternalHom.moduleComplexNatIso` | Strong natural-isomorphism owner identifying ambient and enriched Hom bifunctors. |
| `InternalHom.moduleCat` | Canonical closed structure instance for module cochain complexes. |
| `CochainComplex.Koszul.symmetricCategory` | Canonical Koszul symmetry; no chapter-local braiding is introduced. |
| `CochainComplex.HomComplex.Cocycle.equivHom` | Degree-zero cocycles are identified with cochain maps by the canonical enriched-Hom API. |
| `CochainComplex.HomComplex.bifunctor` | Explicit two-variable enriched Hom-complex functor underlying the natural isomorphism. |

The remark records how already canonical structures fit together and therefore defines no new
instance, map, or theorem.
