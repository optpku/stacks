# Proof Debt: Projective-Presentation Syzygies

`ProjectiveDimension/Syzygy` introduces no chosen resolution, map, or kernel data.  Its deferred
declarations are proposition-valued transports between the canonical projective-dimension owner,
bundled `ModuleCat` maps, and raw `LinearMap` presentations.

| Owner module | Proof unit | Required mathematical content |
| --- | --- | --- |
| `ProjectiveDimension/Syzygy` | `ModuleCat.ker_hasProjectiveDimensionLE_of_surjective`, `LinearMap.ker_hasProjectiveDimensionLE_of_surjective` | Form `LinearMap.shortComplexKer` from the surjection, apply `ShortExact.hasProjectiveDimensionLE_X₁`, and translate between the bundled and raw presentations. |
| `ProjectiveDimension/Syzygy` | `ModuleCat.ker_projective_of_surjective`, `LinearMap.ker_projective_of_surjective` | Apply the syzygy shift at degree zero and `projective_iff_hasProjectiveDimensionLE_zero`, then transport raw projectivity through `IsProjective.iff_projective`. |
| `ProjectiveDimension/Syzygy` | `ModuleCat.topKernel_projective_of_exact_of_dimLE`, `ModuleCat.topKernel_projective_of_exact`, `LinearMap.topKernel_projective_of_exact_of_dimLE`, `LinearMap.topKernel_projective_of_exact` | Induct through the exact projective chain, repeatedly apply the first-syzygy shift, and finish with the degree-zero projectivity criterion; the explicit inequality specializes both sharp and natural bounds. |
