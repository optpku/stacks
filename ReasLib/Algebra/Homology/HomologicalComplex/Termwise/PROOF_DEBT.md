# Proof Debt: Termwise Module Properties

The predicates in these leaves are transparent degreewise properties.  Every deferred declaration
is proposition-valued; no complex, component, module structure, or morphism is chosen.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Termwise/FiniteProjective` | `IsTermwiseFiniteProjective.finite`, `IsTermwiseFiniteProjective.projective`, `IsTermwiseFiniteProjective.projectiveObject`, `IsTermwiseFiniteProjective.termwiseFinitePresentation`, `IsTermwiseFiniteProjective.of_finiteFree`, `isTermwiseFiniteProjective_iff`, `IsTermwiseFiniteProjective.termwiseFlat` | Unfold the degreewise predicate, pass from module-theoretic to categorical projectivity with the canonical `ModuleCat` instance, and apply the standard finite-free-to-projective, finite-projective-to-finite-presentation, and finite-projective-to-flat implications in every degree. |
| `Termwise/FinitePresentation` | `IsTermwiseFinitePresentation.finitePresentation`, `isTermwiseFinitePresentation_iff` | Unfold the degreewise finite-presentation predicate and expose its component projections. |
| `Termwise/Restriction` | `isTermwiseFlatAlong_iff_moduleFlat`, `isTermwiseFlat_restrictScalarsAlong_iff`, `IsTermwiseFlatAlong.flatAlong`, `IsTermwiseFlatAlong.moduleFlat`, `IsTermwiseFlat.along`, `IsTermwiseFlat.over` | Unfold the canonical degreewise `Module.FlatAlong` owner, identify it with categorical termwise flatness of `restrictScalarsAlong σ K`, expose the restricted-component bridge, then use `Module.Flat.trans` for a flat ring map followed by a termwise-flat module. |
