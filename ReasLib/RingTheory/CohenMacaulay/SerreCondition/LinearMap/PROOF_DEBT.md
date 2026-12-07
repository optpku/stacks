# Serre conditions for linear maps: API design and proof debt

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `LinearMap.instSerreConditionSOneOfCodomain` | 5/5 | `S1` of the Hom module is canonical once the finite source and `S1` codomain are fixed, so the result is exposed as an instance. | `:= sorry` |
| `LinearMap.instSerreConditionSTwoOfCodomain` | 5/5 | The independent `S2` instance avoids routing through a conjunction theorem when only Serre structure is needed. | `:= sorry` |
| `LinearMap.isTorsionFree_and_serreConditionSTwo_of_codomain` | 4/5 | Packages the two domain-specific consequences used together by reflexivity arguments, while leaving the upstream `LinearMap.instIsTorsionFree` as the primitive torsion-free owner. | `:= sorry` |

The source module is required to be finite because depth of `Hom` uses a finite
presentation after Noetherian reduction.  No finiteness assumption is imposed on
the codomain beyond the canonical Serre and torsion-free properties actually
used by the statements.

## Exact proof-unit manifest

Every item below is declared in
`ReasLib/RingTheory/CohenMacaulay/SerreCondition/LinearMap.lean` with body
exactly `:= sorry`:

1. `LinearMap.instSerreConditionSOneOfCodomain`
2. `LinearMap.instSerreConditionSTwoOfCodomain`
3. `LinearMap.isTorsionFree_and_serreConditionSTwo_of_codomain`

`LinearMap.instIsTorsionFree` is checked as the canonical upstream instance and
is not redefined in this leaf.
