# Krull dimension of finite-variable formal power series

| API | Role | Design reason |
| --- | --- | --- |
| `MvPowerSeries.ringKrullDim_fin_field` | dimension formula | The formula is independent of the Cohen presentation and complete-local-ring instances in Remark 10.160.9. It belongs with the Krull-dimension owner and keeps the finite variable count explicit. |

The theorem is Prop-valued, so its `:= sorry` is proof debt only.  The source remark retains its
complete-local-ring and universally-catenary clauses; this leaf extracts only the formula actually
used by Chap15.

## Proof-unit manifest

| Declaration | File | Proof status |
| --- | --- | --- |
| `MvPowerSeries.ringKrullDim_fin_field` | `ReasLib/RingTheory/KrullDimension/MvPowerSeries.lean` | `:= sorry` |
| `ringKrullDim_mvPowerSeries_fin_field` | `stacks_project/Chap10/Remark_10_160_9.lean` | source-facing bridge, `:= sorry` |
