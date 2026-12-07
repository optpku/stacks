# Proof Debt: Products on Tor

This leaf owns the canonical graded Tor product, unit, and first-variable functoriality for tag
`068K`.

## API design reasons

| Owner API | Design reason |
|---|---|
| `model` | Names the existing strong-localization derived-tensor model used by the canonical product. An explicit-model layer remains available below. |
| `degree_eq` | Isolates the conversion from sums of negative cohomological degrees to addition of Tor degrees. |
| `singleRightComplexIso` | Reuses the canonical functorial degree-zero single-complex comparison rather than proving a new componentwise equivalence. |
| `singleComplex_eq_tensorObj` | Provides the current equality bridge between total tensor and the single complex on the ordinary tensor product. It remains a proposition compatibility boundary. |
| `singleDerivedTensorIsoOf`, `singleTensorIsoOf` | Separate the derived fixed-right and ambient monoidal comparisons, each parameterized by an explicit model. |
| `reindex` | Applies `degree_eq` to the exact homology object appearing after the cohomology product. |
| `obj_eq_homology_singleTensor` | Records the representation equality underlying Tor without exposing quotient implementation details downstream. |
| `objIsoHomologySingleTensor` | Packages the representation law as the isomorphism consumed by multiplication. |
| `derivedMultiplicationOf` | Assembles associators, braiding, model comparisons, and ordinary algebra multiplications as an explicit morphism. |
| `mulOf` | Constructs the Tor product from an explicit model, keeping the model-sensitive layer reusable. |
| `mul` | Uses the named canonical model to expose the source-facing product without creating a second Tor owner. |
| `unit` | Is a transparent view of functoriality along the algebra structure map in degree zero. |
| `map_mul` | States the multiplication square independently for consumers needing only multiplicativity. |
| `map_unit` | States the degree-zero unit equation independently of the graded multiplication law. |
| `map_scalar` | Records linearity for the second-algebra action, which is distinct from first-variable functoriality. |
| `map_preserves_mul_and_unit` | Packages exactly the two principal clauses of tag `068K` without introducing a parallel graded-algebra-hom data structure. |

The model of `mulOf` is an explicit mathematical input; ambient monoidal and braided structures
are coherent typeclass data. `HasDerivedCategory.standard` is a local elaboration pin. Ring maps
and degrees remain explicit because they determine the actual functorial morphisms and target
objects.

## Proof-unit manifest

The following declarations in `ReasLib/Algebra/Category/ModuleCat/Tor/Product.lean` have body
exactly `:= sorry`:

- `CategoryTheory.ModuleCat.Tor.Product.degree_eq`;
- `CategoryTheory.ModuleCat.Tor.Product.singleComplex_eq_tensorObj`;
- `CategoryTheory.ModuleCat.Tor.Product.reindex`;
- `CategoryTheory.ModuleCat.Tor.Product.obj_eq_homology_singleTensor`;
- `CategoryTheory.ModuleCat.Tor.Product.map_mul`;
- `CategoryTheory.ModuleCat.Tor.Product.map_unit`;
- `CategoryTheory.ModuleCat.Tor.Product.map_scalar`;
- `CategoryTheory.ModuleCat.Tor.Product.map_preserves_mul_and_unit`.

All listed targets are propositions. The model, comparison isomorphisms, multiplication maps,
product, and unit are explicit concrete definitions. They may inherit the listed equality and
functoriality laws but are never selected wholesale by `sorry`.
