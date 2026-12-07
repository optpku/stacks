# Proof Debt: Finite-Projective Resolutions

`FiniteProjective.HasResolutionLE` stores the finite-projective terms and exact maps explicitly.
Deferred declarations in this leaf are proposition-valued bridges; no resolution data is selected by
`sorry`.

| Proof unit | Required mathematical content |
| --- | --- |
| `HasResolutionLE.zero_iff` | Unfold the zero-length branch and identify finite projectivity. |
| `HasResolutionLE.hasLengthLE`, `toCoordinate`, `hasProjectiveDimensionLE` | Forget finite-term structure and transport the resulting bounded resolution to the canonical projective-dimension owner. |
| `HasResolutionLE.of_projectiveSyzygy` | Use Noetherian finiteness of kernels and the finite prefix `n < d` to truncate the chosen projective resolution at its projective canonical syzygy. |
| `HasResolutionLE.of_hasProjectiveDimensionLE`, `hasProjectiveDimensionLE_iff_hasResolutionLE` | Construct a finite free resolution of the finite module, use the projective-dimension syzygy criterion, then apply the preceding truncation theorem and package both directions. |
| `HasResolutionLE.exists_presentation`, `succ_of_presentation`, `succ_iff`, `of_exact_topKernel` | Decompose or construct the exact finite-projective sequence at its first presentation, and bundle the supplied finite/projective conditions or top kernel. |
| `HasFinProjResLE.zero_iff`, `hasLengthLE` | Expose the historical compatibility view without making it a second data owner. |
