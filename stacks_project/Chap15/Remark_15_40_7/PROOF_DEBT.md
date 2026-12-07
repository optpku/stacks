# Remark 15.40.7 API rationale

This chapter file is a tagged recall of the completed base-change construction and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `AdicCompletion.BaseChange.ideal` | Names the completed tensor-product ideal independently, so topology and completion statements share one filtration datum. |
| `AdicCompletion.BaseChange.ring` | Names the concrete completed base-change ring once rather than repeating a completion expression in every theorem. |
| `AdicCompletion.BaseChange.map` | Exposes the canonical map from the completed base change to the target as data. |
| `AdicCompletion.BaseChange.map_comp_algebraMap` | States the map's pre-completion specification, characterizing it without unfolding the completion lift. |
| `AdicCompletion.BaseChange.existsFormallySmoothLift` | Keeps the formally smooth lift existential because it is noncanonical, while returning surjectivity of its completed comparison in the same contract. |
| `AdicCompletion.BaseChange.toTargetSurjectiveOfBaseSurjective` | Isolates the source clause that a surjective base map makes the explicit lifted target map surjective. |
| `AdicCompletion.BaseChange.targetFiniteOfBaseFinite` | Exposes the independent module-finiteness consequence under a finite base map. |
| `AdicCompletion.BaseChange.mapBijectiveOfFlat` | States the flat-case isomorphism as bijectivity of the named completed map, avoiding a `RingEquiv` selected from an unproved theorem. |

Ideal, ring, and map are concrete data audited separately from all Prop-valued properties. No
deferred proof enters inverse data at statement stage.
