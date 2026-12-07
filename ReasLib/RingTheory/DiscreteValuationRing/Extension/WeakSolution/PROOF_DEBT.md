# Proof debt: localized DVR branches and solution predicates

This leaf owns the canonical localized map attached to a bundled normalization branch and the
09EN weak/formal-smooth solution predicates.  The 09EM branch support is kept here because the same
map and explicit algebra orientation are consumed directly by the solution definitions.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `DVR.BaseChange.Branch.localAlgebra_map_eq` | Computation rule for the explicit branch algebra. | `:= sorry` equality |
| `DVR.BaseChange.Branch.targetIsDomain` | Canonical domain fact for a selected target localization. | `:= sorry` proposition-valued instance |
| `DVR.BaseChange.Branch.sourceIsDVR` | Canonical DVR fact for a selected source localization. | `:= sorry` proposition-valued instance |
| `DVR.BaseChange.Branch.targetIsDVR` | Canonical DVR fact for a selected target localization. | `:= sorry` proposition-valued instance |
| `DVR.BaseChange.Branch.localExtension` | Bundles the explicit localized map as a DVR extension. | `:= sorry` proposition |
| `IsWeakSolutionFor.branch_spec` | Eliminator from the global weak-solution predicate to one branch. | `:= sorry` proposition |
| `IsWeakSolutionFor.iff_forall_ideals` | Source ideal-pair presentation of weak solutions. | `:= sorry` proposition |
| `IsWeakSolutionFor.iff_map_maximalIdeal` | Maximal-ideal criterion in the source ideal-pair presentation. | `:= sorry` proposition |
| `IsWeakSolutionFor.iff_map_maximalIdeal_on_branch` | Maximal-ideal criterion in the bundled-branch presentation. | `:= sorry` proposition |
| `IsSolutionFor.branch_spec` | Eliminator from the formal-smooth solution predicate to one branch. | `:= sorry` proposition |
| `IsSolutionFor.iff_forall_ideals` | Source ideal-pair presentation of formal-smooth solutions. | `:= sorry` proposition |

## Proof-unit manifest

All eleven deferred declarations above are in
`ReasLib/RingTheory/DiscreteValuationRing/Extension/WeakSolution.lean`.  Each has one immediately
following `Proof strategy:` comment.  The definitions `IsWeakSolutionFor`, `IsSolutionFor`, and
`IsSeparableSolutionFor` are explicit propositions and have no proof debt.

## Data audit

`Branch.sourceLocal` and `Branch.targetLocal` are direct `Localization.AtPrime` abbreviations.
`Branch.localRingHom` is `Localization.localRingHom`, and `Branch.localAlgebra` is the explicit
`RingHom.toAlgebra` orientation of that map.  These data declarations contain no `sorry` and are
printed with `#print axioms` in the owner.  The local algebra is intentionally not a global
instance, avoiding diamonds among localization maps; only proposition-valued domain, DVR, and
extension facts remain deferred.

The printed data declarations can inherit `sorryAx` from Prop-valued lying-over and
integral-closure membership fields in the underlying bundled branch.  No localization carrier,
ring homomorphism, algebra operation, source ideal, or target ideal is chosen by such a proof.
