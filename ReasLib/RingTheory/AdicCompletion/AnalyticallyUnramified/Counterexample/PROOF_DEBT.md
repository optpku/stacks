# Analytically unramified counterexample

| API | Role | Design reason |
| --- | --- | --- |
| `IsAnalyticallyUnramified.exists_charZero_localDomain_counterexample` | reusable counterexample projection | Chap15 only uses the existence of a characteristic-zero, one-dimensional Noetherian local domain which is not analytically unramified. The recursively chosen finite-overring sequence is stronger source-specific data, so it remains in Remark 10.119.6 instead of becoming a required input or output of the library owner. |

The conclusion is a genuine existential proposition, so `:= sorry` records proof debt without
introducing a public chosen ring or sequence.  The ambient dimension equality is retained because
it is part of the source example, even though the current Chap15 consequence only uses analytic
ramification.

## Proof-unit manifest

| Declaration | File | Proof status |
| --- | --- | --- |
| `IsAnalyticallyUnramified.exists_charZero_localDomain_counterexample` | `ReasLib/RingTheory/AdicCompletion/AnalyticallyUnramified/Counterexample.lean` | `:= sorry` |
| `exists_charZero_nonstabilizing_finite_semilocal_domain_overring_sequence` | `stacks_project/Chap10/Remark_10_119_6.lean` | stronger source-facing sequence theorem, `:= sorry` |
