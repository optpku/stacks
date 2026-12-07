# Lemma 15.28.7 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `KoszulComplex.Cofiber.coprodScalarIso` | Gives the complex-level identification of adjoining a scalar with a homotopy cofiber. |
| `KoszulComplex.Cofiber.succSplitHom` | Exposes the explicit contraction/projection forward component. |
| `KoszulComplex.Cofiber.succSplitInv` | Exposes its explicit inclusion/left-wedge inverse. |
| `KoszulComplex.Cofiber.componentIso` | Shows how the two maps are assembled degreewise, including the special zero-degree branch. |

The companion maps are retained to make the isomorphism auditable and usable
in component calculations; they are not duplicate cone owners.
