# Lemma 15.12.3 API rationale

This chapter file is a tagged recall of `ReasLib/RingTheory/Henselian/Pair/Local.lean`; it has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `localRing_henselization_isHenselizationOf` | States the local-ring universal property on the already selected pair-Henselization target, so the chapter does not choose another ring, map, or residue-field equivalence. |
| `localRing_henselization.instIsHenselizationOf` | Installs the property as a canonical instance because the base local ring and selected target determine it uniquely; downstream local Henselization APIs can then infer it without `letI`. |

The explicit theorem remains available for proof composition and auditing, while the instance is
only the ergonomic view of that same proposition. Concrete normalization data stays in the
ReasLib owner, where its axiom audit is centralized.
