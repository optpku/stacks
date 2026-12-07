# Proof Debt: Exactness under Change of Rings

The two bundled exact functors are explicit data. Their `sorryAx` dependencies come only from
the proposition-valued exactness and preservation results listed below.

| Proof unit | Required mathematical content |
|---|---|
| `ModuleCat.restrictScalars_exact` | Show that restriction of scalars preserves kernels and cokernels, hence short exact sequences. |
| `ModuleCat.restrictScalars_preservesFiniteLimits` | Derive finite-limit preservation from exactness of restriction of scalars. |
| `ModuleCat.restrictScalars_preservesFiniteColimits` | Derive finite-colimit preservation from exactness of restriction of scalars. |
| `ModuleCat.extendScalars_rightExact` | Use the extension/restriction adjunction to prove that extension of scalars preserves finite colimits. |
| `ModuleCat.extendScalars_exact_iff_flat` | Identify left exactness of tensoring with `S` with flatness of the ring map. |
| `ModuleCat.extendScalars_exact_of_flat` | Extract exactness of extension of scalars from `extendScalars_exact_iff_flat`. |
| `ModuleCat.ExtendScalars.flat_of_isRightAdjoint` | A functor that is both extension of scalars and a right adjoint is left exact, hence the ring map is flat. |
