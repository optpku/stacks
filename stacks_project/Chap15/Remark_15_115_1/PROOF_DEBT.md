# API Rationale: Remark 15.115.1

| Recalled API | Design reason |
|---|---|
| `integralClosure.BaseChange.tensorMap` | The comparison from the base-changed normalization to the target normalization is canonical map data shared by all branch arguments. |
| `integralClosure.BaseChange.tensorMap_tmul` | The pure-tensor rule is exposed separately so calculations do not unfold the universal tensor-product construction. |
| `integralClosure.BaseChange.tensorMap_isIntegral` | Integrality of the comparison map is the algebraic property used to control spectra and normalization branches. |
| `DVR.BaseChange.tensorMap_kernel_isLocallyNilpotent` | Elementwise nilpotence of the kernel is the exact source property and records that reduction loses no prime-spectrum information without claiming injectivity. |
| `AlgProduct.Decomposition.Finite` | Finite product structure is packaged with explicit algebra data but without choosing an order for the factors. |
| `FieldExtension.TensorProduct.reduced_finiteProductOfFields` | The reduced generic fiber is abstractly a finite product of fields, preserving symmetry among its branches. |
| `FieldExtension.TensorProduct.reduced_localization_isField` | Each localized branch is a field; the theorem supplies this local fact without extracting global product coordinates. |
| `FieldExtension.TensorProduct.reduced_isReduced` | Reducedness is stated for the canonical reduction carrier and supports ring-theoretic APIs independently of decomposition. |
| `FieldExtension.TensorProduct.reduced_finiteDimensional` | Finite-dimensionality supplies finiteness of each generic-fiber branch over the base field. |
| `FieldExtension.TensorProduct.tensorEquivReduced` | Under separability, the raw tensor product is canonically equivalent to its reduction, so callers need no nilpotent quotient transport. |
| `FieldExtension.TensorProduct.reduced_finiteProductOfSeparableFields` | The product factors are finite separable field extensions, the precise structure needed for DVR normalization. |
| `integralClosure.BaseChange.sourceIsDedekindDomain` | The source normalization is packaged as a Dedekind domain, enabling its localizations to inherit DVR structure. |
| `integralClosure.BaseChange.targetIsDedekindRing` | The target normalization may be disconnected, so its correct owner property is a Dedekind ring rather than an artificially chosen domain factor. |
| `integralClosure.BaseChange.targetFiniteProductOfDedekindDomains` | The finite-product theorem exposes the domain factors abstractly while retaining permutation invariance. |
| `integralClosure.BaseChange.targetLocalizationIsDVR` | Localizing at a maximal target branch produces the DVR used for local ramification comparisons. |
| `integralClosure.BaseChange.sourceIsDVR_of_henselian` | Henselianity collapses the source normalization to one local branch, yielding a DVR without a chosen-prime parameter. |
| `integralClosure.BaseChange.targetExistsUnique_of_henselian` | Target branch uniqueness is stated existentially and uniquely over each source branch rather than installed as global choice data. |
| `integralClosure.BaseChange.sourceIsDVR_of_finitePurelyInseparable` | Finite purely inseparable base change preserves the single source normalization branch. |
| `integralClosure.BaseChange.targetIsDVR_of_finitePurelyInseparable` | The corresponding target normalization is a DVR, isolating the purely inseparable special case. |
| `integralClosure.BaseChange.sourceModuleFinite_of_finiteSeparable` | Finite separability ensures module-finiteness of the source normalization, stated independently of target finiteness. |
| `integralClosure.BaseChange.targetModuleFinite_of_finiteSeparable` | The target normalization receives its own module-finiteness theorem for downstream finite-algebra arguments. |
| `integralClosure.BaseChange.sourceModuleFinite_of_nagata` | The Nagata hypothesis provides source normalization finiteness without assuming separability of the field extension. |
| `integralClosure.BaseChange.targetModuleFinite_of_nagata` | Target normalization finiteness is separated because it uses the base-changed ring and may have several components. |
| `DVR.BaseChange.Branch` | A branch bundles a compatible pair of maximal ideals, retaining exactly the data needed for local base change. |
| `DVR.BaseChange.Branch.localExtension` | The branch's localized map is bundled as a DVR extension so ramification invariants use the standard extension API. |
| `integralClosure.BaseChange.spectrum_comap_surjective` | Spectrum surjectivity guarantees existence of branches while leaving their selection local to the caller. |

The interface follows the normalization pipeline: canonical tensor comparison, reduced generic
fiber, Dedekind normalization, and localized DVR branches.  Product decompositions and branches are
never globally enumerated or ordered.  Henselian, purely inseparable, finite separable, and Nagata
hypotheses receive separate theorems because they establish different pieces of finiteness or
locality and should not be folded into one overconstrained API.
