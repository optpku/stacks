# Lemma 15.60.3 integration

The chapter file recalls the derived extension-restriction adjunction and its two homology views.

## API design reasons

| Recalled API | Design reason |
|---|---|
| `ModuleCat.derivedExtensionRestrictionAdjunction` | Reuses the canonical derived adjunction for an explicit ring map rather than introducing an `Algebra`-dependent chapter wrapper. |
| `derivedExtensionRestrictionHomEquiv` | Gives the componentwise Hom equivalence directly from the same adjunction data. |
| `derivedRestrictionHomologyIso` | Records exact restriction's canonical compatibility with homology. |
| `derivedExtensionHomologyComparison` | Exposes the mate from extension of homology to homology after derived extension. |

The source has no proof unit. Adjunction proposition debt and homology comparison data are audited
in their respective ReasLib leaf documents.
