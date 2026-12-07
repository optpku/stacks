# Lemma 15.47.6 integration

This facade recalls three atomic equivalences and the source-facing four-way characterization from
`ReasLib.RingTheory.Regular.JRing.Criteria`; it contains no chapter-local proofs.

## API reasons

| Recalled API | Reason |
|---|---|
| `IsJ2Ring.iff_finiteType_domain_isJ0` | Gives direct access to the finite type domain criterion. |
| `IsJ2Ring.iff_finite_isJ1` | Gives direct access to the finite-algebra criterion. |
| `IsJ2Ring.iff_hasResidueModels` | Gives direct access to the purely inseparable residue-model criterion. |
| `IsJ2Ring.characterizations` | Preserves the book's four-way `List.TFAE` without making downstream users unpack it for an individual direction. |

Splitting the criteria keeps each reusable theorem small; retaining `characterizations` preserves
the exact source packaging as a compatibility view.

