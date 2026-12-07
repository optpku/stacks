# Data Audit: Homology under derived scalar extension

This leaf contains no local proof placeholder. It owns three explicit comparison objects used by
tag `0GMT`.

## API design reasons

| Owner API | Design reason |
|---|---|
| `ModuleCat.derivedRestrictionHomologyIso` | Restriction is exact, so its homology comparison is canonical. The definition uses the existing derived representative and factorization isomorphisms rather than selecting a new representative. |
| `derivedExtensionHomologyComparisonAdjoint` | Applies homology to the unit of the derived adjunction and then transports through the restriction-homology isomorphism. Keeping this adjoint-side map named makes the mate construction inspectable. |
| `derivedExtensionHomologyComparison` | Transposes the adjoint-side map through the ordinary extension-restriction Hom equivalence; it is concrete comparison data, not an existence theorem. |

The degree `i`, ring map, and derived object remain explicit because they determine each component.
There are no added local instances or alternate homology functors.

## Proof-unit and axiom audit

There are no `:= sorry` declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/Homology.lean`. The three definitions may
inherit the proposition-valued proof debt of the derived adjunction and standard derived-category
factorizations, but no comparison map or isomorphism is a direct placeholder.
