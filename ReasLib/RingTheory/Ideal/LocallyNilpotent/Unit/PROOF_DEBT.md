# Units modulo locally nilpotent ideals

| API | Role | Design reason |
| --- | --- | --- |
| `Ideal.IsLocallyNilpotent.isUnit_iff_quotient_mk` | canonical element-level criterion | The iff is the reusable mathematical content used by later Henselian arguments. It keeps the concrete ideal and its nilpotence proof explicit, rather than manufacturing a global `IsLocalHom` instance for one quotient map. |

The source-facing theorem keeps the longer Stacks name and remains a bridge; downstream code should use the namespaced owner. The theorem is Prop-valued and its body is intentionally `:= sorry` at the STATEMENT stage.

## Proof-unit manifest

| Declaration | File | Proof status |
| --- | --- | --- |
| `Ideal.IsLocallyNilpotent.isUnit_iff_quotient_mk` | `ReasLib/RingTheory/Ideal/LocallyNilpotent/Unit.lean` | `:= sorry` |
| `isUnit_iff_isUnit_quotient_mk_of_isLocallyNilpotent` | `stacks_project/Chap10/Lemma_10_32_4.lean` | source-facing bridge, `:= sorry` |
