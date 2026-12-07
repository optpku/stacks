# Proof Debt: fixed-factor totalization on homotopy categories

`leftFixed` and `rightFixed` are concrete applications of `Functor.Homotopy.lift` to the explicit
termwise totalization functors.  The only deferred inputs to those data are the proposition that
the corresponding functor preserves homotopies.

| Owner API | Design reason | Required mathematical content |
|---|---|---|
| `Functor.Homotopy.BifunctorTotal.leftPreservesHomotopy`, `rightPreservesHomotopy` | The two tensor slots are kept symmetric and independently reusable. These facts are propositions rather than instances because preservation is tied to the selected fixed factor. | Apply the generic bifunctor homotopy formula in the varying slot after totalization. |
| `Functor.Homotopy.BifunctorTotal.leftFixed`, `rightFixed` | Named functors are preferable to repeating a long `map₂CochainComplex`/`flip`/quotient expression. Their object and map data come from the explicit `Homotopy.lift`; no functor is selected by `sorry`. | Descend the raw fixed-factor functor through the homotopy quotient using the corresponding preservation proof. |
| `leftFixedFactors`, `rightFixedFactors` | These canonical factorization isomorphisms are kept next to the lifted functors so downstream code can compare raw complexes with quotient objects without rebuilding a lift uniqueness argument. | Specialize `Homotopy.liftFactors` to each fixed slot. |
| `leftFixed_obj`, `leftFixed_map`, `rightFixed_obj`, `rightFixed_map` | Fine-grained computation rules isolate definitional/canonical quotient calculations from later triangulated arguments. | Unfold the lifted functor and its factorization on objects and quotient maps. |
| `leftFixedIsTriangulated`, `rightFixedIsTriangulated` | Triangulatedness lives in the separate `Triangulated` leaf so consumers of the underlying functor do not inherit stronger categorical assumptions. These are proposition-valued class facts, not new functor data. | Show totalization preserves mapping-cone triangles and transport the result through the homotopy lift. |

The two preservation theorems, four computation laws, and the two triangulated instances are the
deferred proof units.  `leftFixed`, `rightFixed`, and their factorization
isomorphisms retain explicit constructions; their `sorryAx` dependency, when present, is inherited
only through the preservation propositions supplied to those constructors.
