# Abstract projective amplitude

This owner defines projective amplitude before specializing to module categories.  The split
between `ObjectProperty` definitions, object-level abbreviations, and bridge theorems is
intentional: lattice and isomorphism-closure APIs consume the property, while textbook statements
usually consume the object-level proposition.

## API design

| API | Reuse | Design reason |
| --- | --- | --- |
| `projectiveAmplitudeIn` | 5/5 | Uses an `ObjectProperty` so fixed amplitude participates in the generic property lattice and closure framework.  The witness remains an ordinary complex, an isomorphism, two support proofs, and termwise projectivity. |
| `HasProjectiveAmplitudeIn` | 5/5 | Provides the object-level spelling expected in theorem hypotheses without introducing a second definition. |
| `finiteProjectiveDimension` | 5/5 | Defines the property as the supremum over all integer intervals, making monotonicity and property-level reasoning canonical. |
| `HasFiniteProjectiveDimension` | 5/5 | Gives the object-level view of the preceding property for source-facing statements. |
| `hasProjectiveAmplitudeIn_iff_exists_representative` | 5/5 | Keeps the raw representative formula available to consumers that must inspect terms or support bounds. |
| `hasProjectiveAmplitudeIn_iff_exists_bundled` | 5/5 | Moves routine support and projectivity instance reconstruction into `CochainComplex.ProjectiveIn`. |
| `HasProjectiveAmplitudeIn.mono` | 5/5 | Enlarging an interval is a ubiquitous structural operation and should not require reopening the existential representative. |
| `HasProjectiveAmplitudeIn.ofIso` | 5/5 | Makes the derived invariant explicitly independent of the chosen derived object representative. |
| `HasProjectiveAmplitudeIn.isGE` | 5/5 | Exposes the lower t-structure consequence directly from the amplitude witness. |
| `HasProjectiveAmplitudeIn.isLE` | 5/5 | Exposes the upper t-structure consequence directly from the amplitude witness. |
| `projectiveAmplitudeIn_isClosedUnderIsomorphisms` | 4/5 | Registers the fixed-interval property with generic object-property transport. |
| `hasFiniteProjectiveDimension_iff` | 5/5 | Converts the lattice definition back to the textbook existential interval statement. |
| `HasProjectiveAmplitudeIn.hasFiniteProjectiveDimension` | 5/5 | Forgets a chosen interval without forcing callers to construct a supremum-membership proof. |
| `HasFiniteProjectiveDimension.ofIso` | 5/5 | Supplies object-level isomorphism transport for the unbounded interval existential. |
| `finiteProjectiveDimension_isClosedUnderIsomorphisms` | 4/5 | Registers finite projective dimension with generic property transport. |

Bounds and projectivity witnesses stay explicit propositions.  They are not typeclass inputs to
the abstract predicate because a derived object may admit many noncanonical representatives.

## Proof-unit manifest

The two `ObjectProperty` definitions and their object-level abbreviations are explicit data and
have no local `sorry` body.  The following statement-stage proof units are all `Prop`-valued:

- `CategoryTheory.DerivedCategory.hasProjectiveAmplitudeIn_iff_exists_representative`
- `CategoryTheory.DerivedCategory.hasProjectiveAmplitudeIn_iff_exists_bundled`
- `CategoryTheory.DerivedCategory.HasProjectiveAmplitudeIn.mono`
- `CategoryTheory.DerivedCategory.HasProjectiveAmplitudeIn.ofIso`
- `CategoryTheory.DerivedCategory.HasProjectiveAmplitudeIn.isGE`
- `CategoryTheory.DerivedCategory.HasProjectiveAmplitudeIn.isLE`
- `CategoryTheory.DerivedCategory.projectiveAmplitudeIn_isClosedUnderIsomorphisms`
- `CategoryTheory.DerivedCategory.hasFiniteProjectiveDimension_iff`
- `CategoryTheory.DerivedCategory.HasProjectiveAmplitudeIn.hasFiniteProjectiveDimension`
- `CategoryTheory.DerivedCategory.HasFiniteProjectiveDimension.ofIso`
- `CategoryTheory.DerivedCategory.finiteProjectiveDimension_isClosedUnderIsomorphisms`

The `IsClosedUnderIsomorphisms` instances contain only proposition-valued law fields; their
current `sorryAx` does not select a carrier, functor, representative, or isomorphism.
