# Proof Debt: Components of Geometrically Irreducible Pullbacks

This leaf owns the equivalences on irreducible components induced by the two
canonical pullback projections. It selects no component representatives.

## API design

| Declaration | Role and design reason | Proof/data status |
| --- | --- | --- |
| `GeometricallyIrreducible.pullbackSndComponentsEquiv` | Uses geometric irreducibility of the first structure map to expose the equivalence induced by the second projection. The definition is exactly the canonical `Scheme.Hom.irreducibleComponentsEquiv`. | Explicit noncomputable equivalence data; no `sorryAx`. |
| `GeometricallyIrreducible.pullbackSndComponentsEquiv_of` | Accepts geometric irreducibility as an ordinary proof for callers that do not want to install an ambient instance. The proof is pinned locally only while constructing the same canonical equivalence. | Explicit data adapter; no independent choice or `sorryAx`. |
| `GeometricallyIrreducible.pullbackSndComponentsEquiv_def` | States that the named equivalence is definitionally the one induced by `pullback.snd`, giving rewrite access without unfolding the owner. | `:= sorry`. |
| `GeometricallyIrreducible.pullbackFstComponentsEquiv` | Provides the symmetric first-projection interface when the second structure map is geometrically irreducible. Keeping both projections named avoids repeated pullback-symmetry transports. | Explicit noncomputable equivalence data; no `sorryAx`. |
| `GeometricallyIrreducible.pullbackFstComponentsEquiv_of` | Explicit-proof adapter for the first-projection equivalence, parallel to the second-projection API. | Explicit data adapter; no independent choice or `sorryAx`. |
| `GeometricallyIrreducible.pullbackFstComponentsEquiv_def` | Identifies the named first-projection equivalence with the canonical morphism-induced equivalence. | `:= sorry`. |

The bracketed and explicit-proof forms are both data definitions because they
produce the same canonical equivalence under two common styles of hypothesis
management. The local `letI` in each `_of` form is not exported.

## Concrete-data audit

The file prints axioms for all four equivalence definitions. Their data uses
only the pullback projections and Mathlib's component equivalence and does not
depend on `sorryAx`; no inverse is selected from either deferred `_def` theorem.

## Proof-unit manifest

The following theorem bodies are exactly `:= sorry` in
`ReasLib/AlgebraicGeometry/Scheme/Geometrically/IrreducibleComponents.lean`.

1. `GeometricallyIrreducible.pullbackSndComponentsEquiv_def`
2. `GeometricallyIrreducible.pullbackFstComponentsEquiv_def`
