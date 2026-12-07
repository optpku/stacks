# Valuation strict transforms: API design and proof debt

This leaf adds the scalar structures needed to compare a strict transform
after base change and states the valuation-theoretic flattening result of
Lemma 15.26.2.

## API design reasons

| Declaration | Reuse | Design reason | Proof/data status |
| --- | ---: | --- | --- |
| `AffineBlowupChart.BaseChange.instAlgebraSourceChartTarget` | 5/5 | Registers the already-owned base-change chart map as the unique source-chart algebra structure on the target chart.  Consumers can use ordinary `algebraMap` and scalar-tower APIs instead of carrying the comparison map manually. | Explicit structure from `BaseChange.map`; not a proof unit. |
| `AffineBlowupChart.BaseChange.instModuleSourceChartStrictTransform` | 5/5 | Restricts the target-chart action on the strict transform along the preceding source-chart algebra map.  This is the exact scalar structure required by the two flatness clauses. | Explicit `Module.compHom` structure; not a proof unit. |
| `AffineBlowupChart.Valuation.existsFlatFinitelyPresentedStrictTransforms` | 5/5 | Returns one center and nonzero chart parameter together with approximation, flatness, and finite-presentation properties.  The witnesses remain inside `Exists`, so the API exposes mathematical existence rather than a noncanonical choice function. | `:= sorry`. |

The valuation subring `A` and domination proof `hA` are explicit because they
select the approximation problem.  In contrast, `IsDomain R`, `IsLocalRing R`,
`IsFractionRing R K`, finite type of `S`, and finiteness of `M` are canonical
ambient structures and remain typeclass arguments.  The four universes are
independent; the theorem does not impose an artificial common universe on the
base ring, fraction field, algebra, and module.

The two instances are kept in `AffineBlowupChart.BaseChange`, not in the
valuation namespace, because they are valid for every algebra base change.
Only the existential flattening theorem is valuation-specific.

## Concrete-data audit

Both public instances have explicit constructions: the first uses
`AffineBlowupChart.BaseChange.map`, and the second uses `Module.compHom` along
its induced algebra map.  Their current `#print axioms` output inherits
`sorryAx` through lower affine-chart map law fields; no carrier, scalar
function, center, or chart parameter is selected by a theorem in this leaf.

## Exact proof-unit manifest

The following declaration in
`ReasLib/RingTheory/ReesAlgebra/BlowupChart/StrictTransform/Valuation.lean` has
body exactly `:= sorry`:

1. `AffineBlowupChart.Valuation.existsFlatFinitelyPresentedStrictTransforms`

The two `AffineBlowupChart.BaseChange` instances are concrete structure owners
and are not proof units.
