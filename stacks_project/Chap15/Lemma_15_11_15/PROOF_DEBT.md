# Lemma 15.11.15 API rationale

This file recalls the largest-Henselian-ideal API from
`ReasLib/RingTheory/Henselian/LargestIdeal.lean` and has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `exists_largest_henselianIdeal` | Preserves the source-level existential statement without forcing callers to use the repository's selected representative. |
| `largestHenselianIdeal` | Supplies one stable, namespace-owned ideal for repeated constructions instead of allowing downstream files to choose incompatible witnesses. |
| `le_largestHenselianIdeal` | Exposes the universal upper-bound property directly, which is the fine-grained fact needed to compare an arbitrary Henselian ideal with the selected largest one. |

The existential theorem and concrete ideal are intentionally both public: the former mirrors the
mathematical statement, while the latter is reusable data. Its construction is audited in the
ReasLib owner rather than selected by a chapter-level `Classical.choose`.
