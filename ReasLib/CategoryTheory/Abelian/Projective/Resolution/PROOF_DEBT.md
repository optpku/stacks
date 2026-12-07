# Proof Debt: Categorical Projective-Resolution Syzygies

The syzygy objects, inclusions, maps, and bounded-resolution predicates in `Syzygy.lean` are
explicit data or predicates.  The remaining obligations are proposition-valued exactness and
dimension-shift statements; no object, morphism, or representative is selected from a deferred
existence proof.

| Owner module | Proof unit | Required mathematical content |
| --- | --- | --- |
| `Resolution/Syzygy` | `ProjectiveResolution.syzygy_zero`, `syzygy_one`, `syzygy_succ_succ` | Unfold the explicit recursive syzygy definition in the three index cases. |
| `Resolution/Syzygy` | `ProjectiveResolution.inclusion_comp_toSyzygy` | Expand the three degree cases and use the kernel condition, the augmentation identity, and the chain-complex relation. |
| `Resolution/Syzygy` | `ProjectiveResolution.shortExact` | Identify the syzygy row with the exact augmentation row at degree zero and the exact successor rows of the projective resolution. |
| `Resolution/Syzygy` | `ProjectiveResolution.HasLengthLE.hasProjectiveDimensionLE` | Extract the bounded projective-resolution witness and apply the finite-length projective-dimension criterion without imposing an ambient resolution choice. |
| `Resolution/Syzygy` | `ProjectiveResolution.projective_syzygy_iff`, `syzygy_projective_of_hasProjectiveDimensionLE`, `hasProjectiveDimensionLE_of_projective_syzygy` | Apply the projective-dimension criterion successively to the canonical short-exact syzygy rows. |
| `Resolution/Syzygy` | `ProjectiveResolution.hasProjectiveDimensionLE_syzygy_iff` | Induct on the syzygy index and use the successor shift in the preceding projective-dimension unit. |
| `Resolution/Syzygy` | `ProjectiveResolution.projectiveDimensionLE_tfae` | Combine the bounded truncation construction with the syzygy criterion and the chosen `HasProjectiveResolution` instance. |
