# API Rationale: Remark 15.91.5

| Recalled API | Design reason |
|---|---|
| `Module.Flat R (Localization.Away f)` | Away localization is canonically flat, so the fact is exposed as an instance and sampled with `inferInstance` rather than wrapped in a named chapter theorem. |
| `Module.Flat R (principalAdicCompletion f)` | Under `IsNoetherianRing R`, completion flatness is likewise canonical structural data and should participate in ordinary typeclass search. |
| `firstBeauvilleLaszloCounterexample_completion_not_flat` | The negative result must be an explicit proposition: failure of flatness is counterexample-specific and cannot be represented by a typeclass instance. |

The Noetherian hypothesis is scoped only over the positive completion instance. The counterexample
is imported from its reusable algebraic owner, making the contrast precise without adding a second
construction or any local instances.
