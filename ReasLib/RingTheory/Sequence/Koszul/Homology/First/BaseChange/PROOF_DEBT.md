# First Koszul homology under base change: API design and proof debt

This leaf fixes an explicit comparison morphism and separately records the
flatness hypotheses that make it surjective.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `KoszulComplex.Homology.H1.BaseChange.family` | Names the scalar-extended finite family using the canonical right inclusion into `A' tensor[A] B`. | Transparent abbreviation. |
| `KoszulComplex.Homology.H1.BaseChange.sourceObj` | Restricts source first homology to the base ring explicitly, avoiding an ambient scalar-action diamond. | Transparent abbreviation. |
| `KoszulComplex.Homology.H1.BaseChange.sourceH0` | Names the correspondingly restricted zeroth homology, the object whose flatness controls right exactness. | Transparent abbreviation. |
| `KoszulComplex.Homology.H1.BaseChange.sourceH0Iso` | Uses the canonical zeroth-homology quotient presentation after restriction of scalars. | Explicit canonical isomorphism with inherited proof-law debt. |
| `KoszulComplex.Homology.H1.BaseChange.sourceH0_flat_iff` | Lets clients state flatness either on homology or on the familiar quotient by the generated ideal. | `:= sorry`. |
| `KoszulComplex.Homology.H1.BaseChange.sourceH0Flat` | Registers the canonical flatness consequence for typeclass-driven homology comparison. | `:= sorry`; Prop instance only. |
| `KoszulComplex.Homology.H1.BaseChange.targetObj` | Restricts target first homology only from the tensor-product ring to `A'`, matching the codomain of extension of scalars. | Transparent abbreviation. |
| `KoszulComplex.Homology.H1.BaseChange.sourceModel` | Names the restricted low-degree source model before taking homology. | Transparent abbreviation. |
| `KoszulComplex.Homology.H1.BaseChange.sourceOutgoingCokernelFlat` | Supplies exactly the outgoing-cokernel flatness required by the generic short-complex comparison. | `:= sorry`; Prop instance only. |
| `KoszulComplex.Homology.H1.BaseChange.targetModel` | Restricts the target model successively through `A'` and `A`, making both scalar changes explicit. | Transparent abbreviation. |
| `KoszulComplex.Homology.H1.BaseChange.sourcePower` | Names arbitrary coordinate powers of the regular `B`-module after restriction to `A`. | Transparent abbreviation with an independent coordinate universe. |
| `KoszulComplex.Homology.H1.BaseChange.directTargetPower` | Records direct restriction of a tensor-product power along `A -> A' tensor[A] B`. | Transparent abbreviation. |
| `KoszulComplex.Homology.H1.BaseChange.targetPower` | Records the corresponding successive restriction through `A'`. | Transparent abbreviation. |
| `KoszulComplex.Homology.H1.BaseChange.targetPowerIso` | Uses the canonical direct-versus-successive restriction isomorphism rather than a chosen linear equivalence. | Explicit isomorphism data. |
| `KoszulComplex.Homology.H1.BaseChange.canonicalPiLinearMap` | Defines coordinatewise application of `B -> A' tensor[A] B` as an actual linear map. | Explicit linear-map data. |
| `KoszulComplex.Homology.H1.BaseChange.piMap` | Packages that coordinatewise map between the named restricted module objects. | Explicit categorical morphism. |
| `KoszulComplex.Homology.H1.BaseChange.sourceRing` | Names the regular `B`-module restricted to `A`, the degree-zero source. | Transparent abbreviation. |
| `KoszulComplex.Homology.H1.BaseChange.directTargetRing` | Names the tensor-product ring restricted directly to `A`. | Transparent abbreviation. |
| `KoszulComplex.Homology.H1.BaseChange.targetRing` | Names the same ring after successive restriction through `A'`. | Transparent abbreviation. |
| `KoszulComplex.Homology.H1.BaseChange.targetRingIso` | Supplies the canonical direct-versus-successive restriction isomorphism in degree zero. | Explicit isomorphism data. |
| `KoszulComplex.Homology.H1.BaseChange.canonicalRingLinearMap` | Exposes the underlying canonical `A`-linear map on coefficient rings. | Explicit linear-map data. |
| `KoszulComplex.Homology.H1.BaseChange.ringMap` | Packages the degree-zero map between the named restricted objects. | Explicit categorical morphism. |
| `KoszulComplex.Homology.H1.BaseChange.relationBoundary_naturality` | Isolates the left commutative square for the low-degree models. | `:= sorry`. |
| `KoszulComplex.Homology.H1.BaseChange.linearCombination_naturality` | Isolates the right commutative square. | `:= sorry`. |
| `KoszulComplex.Homology.H1.BaseChange.modelMap` | Bundles the three displayed components and the two named naturality laws. | Explicit short-complex map with Prop law debt. |
| `KoszulComplex.Homology.H1.BaseChange.sourceHomologyIso` | Identifies source-model homology with the restricted canonical owner. | Explicit canonical isomorphism with inherited law debt. |
| `KoszulComplex.Homology.H1.BaseChange.targetHomologyIso` | Performs the parallel two-step target identification. | Explicit canonical isomorphism with inherited law debt. |
| `KoszulComplex.Homology.H1.BaseChange.restrictedMap` | Composes the fixed model homology map with the two fixed identifications before applying adjunction. | Explicit morphism data. |
| `KoszulComplex.Homology.H1.BaseChange.map` | Defines the public `A'`-linear comparison as the adjoint of `restrictedMap`, rather than extracting a map from surjectivity. | Explicit morphism data. |
| `KoszulComplex.Homology.H1.BaseChange.map_adjunct` | Gives the computation rule that uniquely characterizes the public comparison under adjunction. | `:= sorry`. |
| `KoszulComplex.Homology.H1.BaseChange.map_surjective_of_h0_flat` | States the generic right-exactness result using flat zeroth homology. | `:= sorry`. |
| `KoszulComplex.Homology.H1.BaseChange.map_surjective` | Rewrites the hypothesis into the source-facing quotient-flat condition. | `:= sorry`. |
| `KoszulComplex.Homology.H1.BaseChange.map_epi` | Registers the canonical categorical epi consequence for downstream homological arguments. | `:= sorry`; Prop instance only. |
| `KoszulComplex.Homology.H1.BaseChange.target_isZero_of_source_isZero` | Packages the common vanishing consequence of the surjective comparison. | `:= sorry`. |

The three rings share the current homogeneous `ModuleCat` universe, while the
coordinate power API retains its independent universe. Flatness is attached
only to the quotient/zeroth-homology object that controls right exactness; no
flatness of `A'` over `A` is required.

## Concrete-data audit

The family and object abbreviations are transparent. The coordinate and ring
maps, restriction isomorphisms, and the public comparison are explicitly
constructed. `piMap` and `ringMap` inherit `sorryAx` only through the
Prop-valued coherence fields of the scalar-restriction identity isomorphisms;
their underlying linear maps are `canonicalPiLinearMap` and
`canonicalRingLinearMap`, whose axiom audits contain no `sorryAx`. `modelMap`
inherits only the two Prop-valued naturality laws, while the homology
isomorphisms inherit categorical proof laws from their canonical owners. No
morphism or inverse is selected from a surjectivity or existence proof.

## Exact proof-unit manifest

The following ten declarations in
`ReasLib/RingTheory/Sequence/Koszul/Homology/First/BaseChange.lean` have bodies
exactly `:= sorry`:

1. `KoszulComplex.Homology.H1.BaseChange.sourceH0_flat_iff`
2. `KoszulComplex.Homology.H1.BaseChange.sourceH0Flat`
3. `KoszulComplex.Homology.H1.BaseChange.sourceOutgoingCokernelFlat`
4. `KoszulComplex.Homology.H1.BaseChange.relationBoundary_naturality`
5. `KoszulComplex.Homology.H1.BaseChange.linearCombination_naturality`
6. `KoszulComplex.Homology.H1.BaseChange.map_adjunct`
7. `KoszulComplex.Homology.H1.BaseChange.map_surjective_of_h0_flat`
8. `KoszulComplex.Homology.H1.BaseChange.map_surjective`
9. `KoszulComplex.Homology.H1.BaseChange.map_epi`
10. `KoszulComplex.Homology.H1.BaseChange.target_isZero_of_source_isZero`
