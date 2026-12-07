# Proof Debt: Derived extension-restriction adjunction

This leaf owns the explicit cochain comparisons and the resulting derived adjunction for an
explicit homomorphism of commutative rings.

## API design reasons

| Owner API | Kind | Design reason |
|---|---|---|
| `derivedExtensionComplexCounit` | explicit natural transformation | Reuses the canonical homotopy-level left-derived counit for extension of scalars. |
| `derivedRestrictionComplexUnit` | explicit natural transformation | Uses exact restriction's canonical derived-category factorization; no resolution is selected. |
| `derivedExtensionOfScalars_isLeftDerived`, `derivedRestrictionOfScalars_isRightDerived` | proposition-valued instances | Record the two individual universal properties so other constructions can consume either side independently. |
| the two composite derived-functor instances | proposition-valued instances | Supply exactly the hypotheses needed by `Adjunction.derived`; they do not add functor or transformation data. |
| `derivedExtensionRestrictionAdjunction` | explicit adjunction data | Is assembled by the generic derived-adjunction constructor from the ordinary ModuleCat adjunction and the explicit unit/counit. |
| `derivedExtensionRestrictionHomEquiv` | component view | Exposes the adjunction's Hom equivalence without defining an independent bijection. |

The ring homomorphism is explicit because it determines both functors. Commutativity and the
aligned universe match the canonical ModuleCat change-of-rings functors; no `Algebra` structure or
local derived-functor instance is rebuilt by a caller.

## Proof-unit manifest

The following instances in
`ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/Adjunction.lean` have body exactly
`:= sorry`:

- `ModuleCat.derivedExtensionOfScalars_isLeftDerived`;
- `ModuleCat.derivedRestrictionOfScalars_isRightDerived`;
- `ModuleCat.derivedExtensionRestriction_isLeftDerived`;
- `ModuleCat.derivedRestrictionExtension_isRightDerived`.

All four targets are propositions. The adjunction and Hom equivalence are explicit data assembled
from those proposition certificates and canonical transformations.
