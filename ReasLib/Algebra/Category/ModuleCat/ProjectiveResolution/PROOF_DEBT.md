# Proof Debt: Concrete Module Syzygies

`kernelSyzygy` and `kernelSyzygy.kernelIsoKer` are explicit data owners.  The remaining deferred
units are proposition-valued bridges; no kernel representative is chosen by `sorry`.

| Proof unit | Required mathematical content |
| --- | --- |
| `kernelSyzygy_zero`, `kernelSyzygy_one`, `kernelSyzygy_succ_succ` | Unfold the three recursive degree cases. |
| `kernelSyzygy.kernelIsoKer_hom_comp_subtype`, `kernelIsoKer_inv_comp_ι` | Apply uniqueness of the two supplied kernel limit cones. |
| `kernelSyzygy.projective_iff`, `projective_iff_dimLE`, `projective_of_dimLE`, `dimLE_of_projective` | Transport projectivity across `syzygyIsoKernel` and use the canonical syzygy criterion. |
| `ProjectiveResolution.syzygyProjective_iff`, `syzygyProjective_zero_iff` | Expose the source-facing compatibility view over the canonical categorical statement. |
| `Coordinate.HasLengthLE.of_projectiveSyzygy`, `of_projectiveKernelSyzygy` | Truncate the chosen projective resolution at the indicated syzygy, transporting the explicit-kernel case through `syzygyIsoKernel`. |
| `Coordinate.projectiveDimensionLE_tfae`, `projectiveDimensionLE_tfae_kernelSyzygy` | Combine the canonical projective-dimension TFAE with the canonical-to-coordinate bounded-resolution bridge and the explicit-kernel projectivity equivalence. |
