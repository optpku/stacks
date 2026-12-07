# API Rationale: Lemma 15.127.4

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.isInvertibleObject_iff_localizationAway_iso_shift` | Derived invertibility is characterized locally by being a shift of the localized unit, stated via existence of isomorphisms rather than selected local trivializations. |
| `DerivedCategory.IsPerfect.of_isInvertibleObject` | Every tensor-invertible derived object is perfect, connecting the monoidal property to the finiteness API. |
| `DerivedCategory.Invertible.existsShiftedCohomologyDecomposition` | An invertible object admits a decomposition of its cohomology into shifted rank-one pieces, with the decomposition kept existential. |
| `DerivedCategory.Invertible.homologyFiniteProjective` | Each homology module is finite projective, an atomic consequence usable without the full decomposition. |
| `DerivedCategory.Invertible.existsRingProductDecomposition` | The base ring admits the finite product decomposition on which the invertible object has locally constant shift. |

The local criterion uses actual away localizations but chooses no cover-wide trivialization.
Perfectness and homology projectivity are canonical properties; shifted and ring-product
decompositions remain existential because component order and shifts are not globally canonical.
