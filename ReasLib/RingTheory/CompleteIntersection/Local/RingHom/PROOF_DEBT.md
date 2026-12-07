# Local complete-intersection ring maps: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.Generators` | Adapts `Algebra.Generators` to a ring-hom-first API while using exactly the canonical algebra structure induced by the map. |
| `RingHom.Generators.ker` | Gives the presentation kernel without asking downstream code to unfold the map-to-algebra adapter. |
| `RingHom.Generators.IsKoszulRegular` | Names the presentation-level property once, keeping the intrinsic map predicate independent of a particular polynomial index type. |
| `RingHom.IsLocalCompleteIntersection` | Uses a Prop-valued existential class because local complete intersection is existence of one finite Koszul-regular presentation, not canonical presentation data. |
| `RingHom.IsLocalCompleteIntersection.iff_exists_koszulRegularPresentation` | Exposes the class field as an iff for rewriting and source-facing statements. |
| `RingHom.IsLocalCompleteIntersection.exists_presentation` | Provides a short eliminator when a proof genuinely needs a finite presentation witness. |
| `RingHom.IsLocalCompleteIntersection.of_presentation` | Provides the converse constructor without forcing users to invoke the generated class constructor. |
| `RingHom.IsLocalCompleteIntersection.comp` | Owns closure under composition at the ring-hom level. |
| `RingHom.IsLocalCompleteIntersection.comp_ringEquiv` | Separates target-equivalence transport for direct use in normalized presentations. |
| `RingHom.IsLocalCompleteIntersection.ringEquiv_comp` | Separates source-equivalence transport, which has a different composition orientation. |
| `RingHom.IsLocalCompleteIntersection.respectsIso` | Bundles both equivalence directions into the standard `RingHom.RespectsIso` property interface. |
| `RingHom.IsLocalCompleteIntersection.isStableUnderBaseChange` | Exposes base-change stability as the standard reusable morphism-property law. |
| `RingHom.IsLocalCompleteIntersection.baseChange` | Gives the concrete tensor-product specialization with independent universes, avoiding repeated property-bundle plumbing in consumers. |
| `RingHom.IsLocalCompleteIntersection.ker_isKoszulRegular` | Uses presentation independence to show every finite presentation is regular once one witness exists. |
| `RingHom.IsLocalCompleteIntersection.iff_presentation` | Lets any chosen finite presentation detect the intrinsic property. |
| `RingHom.IsLocalCompleteIntersection.finiteType` | Exposes the first standard finiteness consequence without unpacking a presentation. |
| `RingHom.IsLocalCompleteIntersection.finitePresentation` | Exposes the stronger canonical finiteness consequence needed by downstream algebra APIs. |
| `RingHom.IsLocalCompleteIntersection.instFinitePresentation` | Installs only the canonical consequence of a class hypothesis; it does not select or cache presentation data. |
| `RingHom.IsLocalCompleteIntersection.empty_polynomial_algEquiv` | Makes the empty polynomial algebra equivalence explicit, reusable concrete data for the identity case. |
| `RingHom.IsLocalCompleteIntersection.empty_identity_presentation` | Supplies an explicit empty presentation rather than hiding a witness inside the proof of identity regularity. |
| `RingHom.IsLocalCompleteIntersection.empty_identity_presentation_ker_eq_bot` | Isolates the computational kernel fact used by the identity proof. |
| `RingHom.IsLocalCompleteIntersection.bot_isKoszulRegularIdeal` | Isolates the regularity fact for the zero ideal, reusable independently of identity maps. |
| `RingHom.IsLocalCompleteIntersection.id` | Provides the identity law required by morphism-property consumers. |

`Fin n` occurs only in the existential class because the definition requires a
finite polynomial presentation. The comparison API accepts any `Finite` index
type and the base-change API keeps the three rings in independent universes.
No local presentation is exposed as typeclass data.

## Concrete-data audit

`RingHom.Generators`, `RingHom.Generators.ker`,
`empty_polynomial_algEquiv`, and `empty_identity_presentation` are explicit data
definitions and do not depend on `sorryAx`. The local-complete-intersection class
and `Generators.IsKoszulRegular` are Prop-valued. The finite-presentation
instance is derived from the Prop theorem `finitePresentation`; it carries no
hidden polynomial presentation witness in computational data.

## Exact proof-unit manifest

The following sixteen declarations in
`ReasLib/RingTheory/CompleteIntersection/Local/RingHom.lean` have bodies exactly
`:= sorry`:

1. `RingHom.IsLocalCompleteIntersection.iff_exists_koszulRegularPresentation`
2. `RingHom.IsLocalCompleteIntersection.exists_presentation`
3. `RingHom.IsLocalCompleteIntersection.of_presentation`
4. `RingHom.IsLocalCompleteIntersection.comp`
5. `RingHom.IsLocalCompleteIntersection.comp_ringEquiv`
6. `RingHom.IsLocalCompleteIntersection.ringEquiv_comp`
7. `RingHom.IsLocalCompleteIntersection.respectsIso`
8. `RingHom.IsLocalCompleteIntersection.isStableUnderBaseChange`
9. `RingHom.IsLocalCompleteIntersection.baseChange`
10. `RingHom.IsLocalCompleteIntersection.ker_isKoszulRegular`
11. `RingHom.IsLocalCompleteIntersection.iff_presentation`
12. `RingHom.IsLocalCompleteIntersection.finiteType`
13. `RingHom.IsLocalCompleteIntersection.finitePresentation`
14. `RingHom.IsLocalCompleteIntersection.empty_identity_presentation_ker_eq_bot`
15. `RingHom.IsLocalCompleteIntersection.bot_isKoszulRegularIdeal`
16. `RingHom.IsLocalCompleteIntersection.id`
