# Proof Debt: Algebra Epicenters

`Algebra.epicenter` is explicit equalizer data. `MatrixExpr` and
`MatrixExpr.Associated` contain explicit witness data; no data field is filled
with `sorry`.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Algebra/Epicenter/Matrix` | `Algebra.Epicenter.hasMatrixExpr_iff_tmul` | Convert a finite matrix expression into the balanced tensor equality and truncate a finite-support tensor relation in the converse direction. |
