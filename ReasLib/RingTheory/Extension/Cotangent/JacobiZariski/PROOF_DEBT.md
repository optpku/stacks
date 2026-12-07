# Presentation-level Jacobi-Zariski sequences: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `tensor_presentation_conormal_map_mem_comp_generators_h1` | Isolates the cycle-preservation obligation needed to restrict the tensorized conormal map. |
| `tensor_presentation_cotangent_h1_to_comp_generators_h1` | Builds the explicit map into homology of a chosen composite presentation before any exactness theorem is assumed. |
| `tensor_presentation_cotangent_h1_to_h1_cotangent` | Composes with presentation independence to expose the canonical left Jacobi-Zariski map. |
| `compPresentationConormalLeftMap` | Names the left conormal map with `ULift` used only to put all three objects in one `ModuleCat` universe. |
| `compPresentationConormalRightMap` | Names the right conormal map independently, so its naturality and exactness can be reused. |
| `compPresentationConormalSequence_comp_eq_zero` | Separates the sole coherence proof required to package the conormal maps as a short complex. |
| `compPresentationConormalSequence` | Packages the explicit conormal row as data; exactness remains a separate property. |
| `presentationJacobiZariskiLeftMap` | Gives the universe-normalized left map used by the categorical short complex. |
| `presentationJacobiZariskiLeftSequence_comp_eq_zero` | Separates the composition-zero law from the maps and from later exactness. |
| `presentationJacobiZariskiLeftSequence` | Packages the first two Jacobi-Zariski arrows as explicit short-complex data. |
| `comp_presentation_conormal_sequence_exact_of_koszul_regular_kernel` | States the source clause that a finite Koszul-regular presentation makes the conormal row short exact. |
| `tensor_presentation_cotangent_h1_to_comp_generators_h1_exact_of_conormal_shortExact` | Transports short exactness of the conormal row to exactness on presentation homology. |
| `tensor_presentation_cotangent_h1_to_h1_cotangent_exact_of_comp_exact` | Moves exactness from chosen composite-presentation homology to canonical cotangent homology. |
| `jacobi_zariski_sequence_exact_with_zero_left_of_koszul_regular_kernel` | Bundles the two consequences that share the same Koszul-regular input, without making the conjunction the only API. |
| `presentationJacobiZariskiLeftSequence_injective_f_of_koszul_regular_kernel` | Exposes left injectivity atomically for consumers that do not need middle exactness. |
| `presentationJacobiZariskiLeftSequence_exact_of_koszul_regular_kernel` | Exposes middle exactness atomically for homological consumers. |

The finite hypothesis is required only for the presentation whose kernel is
assumed Koszul-regular. `ULift` is an implementation-level universe
normalization and does not change any algebraic hypothesis. Maps and complexes
are defined before their exactness properties, preventing proof obligations
from being hidden inside opaque witness data.

## Concrete-data audit

`compPresentationConormalLeftMap` and
`compPresentationConormalRightMap` do not depend on `sorryAx`.
`tensor_presentation_cotangent_h1_to_comp_generators_h1` inherits only its
Prop-valued cycle-membership proof, and the canonical map inherits that same
proof through composition. Each short complex inherits only its Prop-valued
composition-zero field. No inverse, basis, presentation, or exactness witness is
selected by a data declaration.

## Exact proof-unit manifest

The following nine declarations in
`ReasLib/RingTheory/Extension/Cotangent/JacobiZariski.lean` have bodies exactly
`:= sorry`:

1. `tensor_presentation_conormal_map_mem_comp_generators_h1`
2. `compPresentationConormalSequence_comp_eq_zero`
3. `presentationJacobiZariskiLeftSequence_comp_eq_zero`
4. `comp_presentation_conormal_sequence_exact_of_koszul_regular_kernel`
5. `tensor_presentation_cotangent_h1_to_comp_generators_h1_exact_of_conormal_shortExact`
6. `tensor_presentation_cotangent_h1_to_h1_cotangent_exact_of_comp_exact`
7. `jacobi_zariski_sequence_exact_with_zero_left_of_koszul_regular_kernel`
8. `presentationJacobiZariskiLeftSequence_injective_f_of_koszul_regular_kernel`
9. `presentationJacobiZariskiLeftSequence_exact_of_koszul_regular_kernel`
