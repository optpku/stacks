# Proof debt and API rationale: completed projective sections

The map-level section is kept separate from
`AdicCompletion.mapShortComplex_shortExact_of_flat`: a caller with a
surjective linear map should not have to manufacture a short-complex carrier,
and the returned section is concrete map data rather than an opaque witness
package.  The source's explicit `P`, `M`, `I`, flatness, surjectivity, and
projective quotient assumptions are unchanged.

| Declaration | Reuse | Design reason |
| --- | ---: | --- |
| `AdicCompletion.map_has_section_of_flat_of_projective_quotient` | 5/5 | This is the projective-descent primitive used by finite flat module arguments; its target is the completed linear map and its section equation, so it composes directly with `Module.Projective.of_split`. |

The proposition-valued existence proof is the only deferred part.  The intended
proof packages `g` as a short exact sequence, applies the flat-cokernel
completion criterion, and uses projectivity of the reduction to split the
completed surjection.  No carrier or map is selected by `sorry`.

## Proof-unit manifest

| Proof unit | File | Status |
| --- | --- | --- |
| `AdicCompletion.map_has_section_of_flat_of_projective_quotient` | `ReasLib/RingTheory/AdicCompletion/Exactness/ShortComplex/Projective.lean` | `:= sorry` (Prop debt) |
