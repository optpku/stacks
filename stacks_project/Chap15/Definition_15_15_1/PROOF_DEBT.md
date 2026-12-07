# Definition 15.15.1 API rationale

This chapter file is a tagged recall of
`ReasLib/RingTheory/Ideal/AssociatedPrime/AutoAssociated.lean`; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsAutoAssociatedRing` | Bundles locality and weak association of the canonical maximal ideal as one ring property, so downstream results can infer the intended ideal without an extra parameter. |
| `isAutoAssociatedRing_iff` | Provides the unbundled criterion for constructing or rewriting the class while preserving the canonical maximal-ideal formulation. |
| `IsAutoAssociatedRing.exists_torsionOf_isIdealOfDefinition` | Extracts the elementwise torsion-ideal witness needed by annihilator proofs, keeping the witness existential rather than selecting one globally. |

The field instance and further consequences remain in the owner. The chapter adds no alias,
notation, concrete witness, or local instance.
