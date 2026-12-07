# Lemma 15.45.9 recall audit

| Recalled API | Design reason |
| --- | --- |
| `IsHenselizationOf.cohenMacaulay_tfae` | Preserves the full three-ring source formulation. |
| `IsHenselizationOf.cohenMacaulay_iff` | Supplies the ordinary pairwise rewrite in terms of canonical self-modules. |
| `IsStrictHenselizationOf.cohenMacaulay_iff` | Supplies the strict pairwise rewrite with the same formulation. |

The API uses `Module.CohenMacaulay R R` rather than adding another ring-level
predicate. The owner import is public, and this source facade has no
`:= sorry` proof units.
