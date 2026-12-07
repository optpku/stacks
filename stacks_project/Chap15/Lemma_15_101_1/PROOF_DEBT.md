# API Rationale: Lemma 15.101.1

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ShortComplex.IdealPower.stageHomology` | The quotient-complex homology at exponent `n + 1` is the basic computational stage and centralizes the positive indexing convention. |
| `CategoryTheory.ShortComplex.IdealPower.tower` | The stage homologies and transition maps are bundled into the target sequential inverse system. |
| `CategoryTheory.ShortComplex.IdealPower.ambientTower` | Quotients of the ambient homology form a distinct source tower, making the comparison nontrivial and reusable. |
| `CategoryTheory.ShortComplex.IdealPower.comparisonApp` | The stagewise forward comparison is exposed for formulas, kernels, cokernels, and power-compatibility proofs. |
| `CategoryTheory.ShortComplex.IdealPower.comparison` | The natural transformation owns compatibility of all forward stage maps. |
| `CategoryTheory.ShortComplex.IdealPower.limitComparison` | The induced inverse-limit map is canonical data independent of any chosen inverse or finite-term proof. |
| `CategoryTheory.ShortComplex.IdealPower.FiniteTerms` | Finiteness of the three short-complex terms is bundled as the reusable hypothesis producing all six consequences. |
| `CategoryTheory.ShortComplex.IdealPower.Comparison.Shift` | A shifted reverse comparison packages the explicit maps and their compatibility at one fixed positive displacement. |
| `CategoryTheory.Pro.SequentialHom.IsShiftInverse` | The generic predicate records both shifted composites as transition morphisms without specializing to homology towers. |
| `CategoryTheory.ShortComplex.IdealPower.FiniteTerms.existsShift` | The existence theorem supplies one uniform positive shift and reverse comparison from finite terms. |
| `CategoryTheory.ShortComplex.IdealPower.Comparison.proMap` | The canonical pro-morphism is the quotient-category image of the forward tower comparison. |
| `CategoryTheory.ShortComplex.IdealPower.FiniteTerms.proMap_isIso` | Pro-isomorphism is stated on the canonical map, avoiding selection of an inverse representative. |
| `CategoryTheory.ShortComplex.IdealPower.FiniteTerms.limitIso` | The limit equivalence packages the two-sided comparison after finite-term hypotheses are available. |
| `CategoryTheory.ShortComplex.IdealPower.FiniteTerms.limitIso_hom` | The forward-map formula identifies the chosen isomorphism with the pre-existing canonical limit comparison. |
| `CategoryTheory.ShortComplex.IdealPower.FiniteTerms.towerIsMittagLeffler` | Mittag-Leffler stabilization is an independent structural consequence needed beyond limit comparison. |
| `CategoryTheory.ShortComplex.IdealPower.Comparison.ImageStabilizes` | The pointwise predicate records equality of transition images at a fixed shift and stage. |
| `CategoryTheory.ShortComplex.IdealPower.FiniteTerms.existsImageStabilization` | A single uniform positive shift is supplied for all stages instead of separate noncanonical witnesses. |
| `CategoryTheory.ShortComplex.IdealPower.Comparison.HasKernelBound` | The predicate isolates annihilation of the forward comparison kernel by one ideal power. |
| `CategoryTheory.ShortComplex.IdealPower.Comparison.HasCokernelBound` | The companion predicate isolates the independently useful cokernel bound. |
| `CategoryTheory.ShortComplex.IdealPower.Comparison.HasUniformBound` | The conjunction bundles the common exponent needed by quotient-category isomorphism criteria. |
| `CategoryTheory.ShortComplex.IdealPower.FiniteTerms.existsUniformBound` | Finite terms produce one positive exponent valid for every stage and both obstructions. |
| `CategoryTheory.ShortComplex.IdealPower.Comparison.toStageQuotient` | This quotient map is the concrete ambient-to-stage morphism on which power compatibility is stated. |
| `CategoryTheory.ShortComplex.IdealPower.Comparison.PowerCompatible` | The predicate records that the shifted inverse agrees with multiplication on the `I^c` part. |
| `CategoryTheory.ShortComplex.IdealPower.FiniteTerms.existsPowerCompatible` | The strongest package chooses one shift inverse satisfying both pro-inverse and power-compatibility conditions. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.FiniteTerms.existsShift` | The typed clause preserves the exact positive shift, reverse-map, and two-composite statement of part (1). |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.FiniteTerms.proMap_isIso` | This clause confirms that the theorem concerns the canonical pro-map for the supplied short complex and ideal. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.FiniteTerms.limitIso` | The typed check fixes the orientation from ambient-homology quotients to quotient-complex homology. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.FiniteTerms.towerIsMittagLeffler` | This clause exposes Mittag-Leffler directly on the quotient-complex homology tower. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.FiniteTerms.existsImageStabilization` | The source form makes the one-shift-for-all-stages quantifier order explicit. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.FiniteTerms.existsUniformBound` | The source form records positivity and the simultaneous kernel-cokernel bound under one witness. |
| `typed source specialization of CategoryTheory.ShortComplex.IdealPower.FiniteTerms.existsPowerCompatible` | The final clause displays the shared shift inverse and compatibility condition for every stage. |

Data definitions are separated from predicates and finite-term existence theorems so downstream
proofs can work at the weakest layer.  The seven typed checks are source specializations rather than
duplicate declarations; they document quantifier order, map orientation, and witness sharing.  No
local instance hides `FiniteTerms`, because it is explicit evidence about the chosen short complex.
