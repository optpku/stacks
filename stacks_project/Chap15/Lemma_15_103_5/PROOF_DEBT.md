# API Rationale: Lemma 15.103.5

| Recalled API | Design reason |
|---|---|
| `typed specialization of ModuleCat.DerivedExtension.approximation` | The source check confirms that the approximation theorem is map-level and accepts any explicit commutative-ring homomorphism. |
| `ModuleCat.DerivedExtension.Approximation` | The structure packages enlarged subcomplexes, induced maps, and all three control clauses as one reusable witness. |
| `ModuleCat.DerivedExtension.mapCardinal` | The map-cardinality bound is isolated because it is reused in constructing controlled enlargements. |
| `ModuleCat.DerivedExtension.ApproximationAt` | A pointwise predicate states existence for one requested size bound without choosing an approximation globally. |
| `ModuleCat.DerivedExtension.approximation_at` | This theorem supplies the bounded approximation at an explicit cardinal. |
| `ModuleCat.DerivedExtension.Cpx` | The complex package centralizes the source/target complexes and base-change isomorphism used by every map. |
| `CochainComplex.totalCardinal` | Total cardinality measures all terms uniformly and is independent of the derived-extension application. |
| `ModuleCat.DerivedExtension.pairCardinal` | The paired bound simultaneously controls the two subcomplexes being enlarged. |
| `ModuleCat.DerivedExtension.restrictionComplex` | Restriction of scalars is exposed at complex level before deriving or passing to homology. |
| `ModuleCat.DerivedExtension.comparison` | The canonical comparison morphism connects extension of the restricted complex with the target complex. |
| `ModuleCat.DerivedExtension.restrict` | This map records the original restriction-side inclusion used by the approximation. |
| `ModuleCat.DerivedExtension.homologyMap` | The induced homology map is public for kernel and image control clauses. |
| `ModuleCat.DerivedExtension.sourceMap` | The enlarged source inclusion is distinct data because its cardinal and kernel behavior are controlled separately. |
| `ModuleCat.DerivedExtension.targetMap` | The enlarged target inclusion is exposed symmetrically for image and cardinal control. |
| `ModuleCat.DerivedExtension.Enlargement` | This structure packages the pair of containing subcomplexes without yet imposing homological conditions. |
| `ModuleCat.DerivedExtension.KernelControl` | The first atomic predicate states exactly the required kernel containment. |
| `ModuleCat.DerivedExtension.ImageControl` | The second atomic predicate records the required image containment independently. |
| `ModuleCat.DerivedExtension.CardinalBound` | The third predicate isolates size control from homological correctness. |
| `ModuleCat.DerivedExtension.Controls` | The conjunction is an ergonomic interface for arguments that require all three atomic properties. |

Concrete maps are public because the control predicates refer to their kernels and images.  The three
conditions remain atomic to permit weaker downstream uses, while `Controls` and `Approximation`
package the full source statement.  Explicit ring homomorphisms avoid installing competing algebra
instances.
