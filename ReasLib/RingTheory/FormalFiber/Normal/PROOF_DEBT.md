# Proof debt: normal formal fibers

## API design

| Declaration | API reason |
|---|---|
| `FieldAlgebraProperty.normal` | Ordinary normality depends only on the algebra ring, but expressing it as a transparent field-algebra property lets the generic formal-fiber framework reuse the same predicate without an opaque wrapper. |
| `IsNormalRing.adicCompletion_of_formalFibers` | The formal-fiber proof is explicit because it is derived evidence rather than canonical typeclass structure. The conclusion names the maximal-ideal completion exactly, avoiding an extra selected ideal or completion equivalence. |

The property is an `abbrev` and therefore has no proof debt. The completion theorem is `Prop`-valued
and exports no selected normalization or inverse data.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `IsNormalRing.adicCompletion_of_formalFibers` | `ReasLib/RingTheory/FormalFiber/Normal.lean` | Apply the normal-formal-fiber completion criterion at the maximal ideal. |
