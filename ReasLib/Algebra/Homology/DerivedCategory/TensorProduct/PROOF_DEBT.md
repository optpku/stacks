# Proof Debt: Historical module derived-tensor facade

This leaf owns the tag `064M` facade used by Chapter 15. The canonical mathematical owners are
`DerivedTensor.Right` and `DerivedTensor.Bifunctor`; the declarations here provide stable
ring-indexed names and comparisons, not a second derived tensor product.

## API design reasons

| Owner API | Kind | Design reason |
|---|---|---|
| `tensorRightRepresentative`, `tensorRightRepresentativeIso` | canonical representative view | Reuses the existing `DerivedCategory.Q.objPreimage` and its comparison isomorphism. No representative is selected by a new theorem or `sorry`. |
| `tensorRightFunctor`, `tensorRightFunctorSourceIso` | source comparison | Makes the old chosen-representative presentation visibly equal to the canonical fixed-right source functor. This is kept separate from derivability. |
| `tensorRightFunctor_hasLeftDerivedFunctor` | proposition-valued instance | A `DerivedTensor.Right.Has` witness supplies the exact left-derived existence proposition. Monoidality alone is intentionally insufficient. |
| `derivedTensorProduct`, `derivedTensorProductCounit` | historical abbreviations | Delegate definitionally to the canonical fixed-right functor and counit, preserving old call sites without owning new data. |
| `DerivedTensorProduct.bifunctorIso`, `objIsoBifunctor` | comparison abbreviations | Expose functor-level and object-level comparisons with the two-variable owner so clients do not rebuild curry transports. |
| `DerivedTensorProduct.comm` and historical `derivedTensorProduct_comm` spellings | symmetry views | Delegate to the generic bifunctor braiding; the several names are compatibility views of one isomorphism. |
| `derivedTensorProduct_commShift` | structure view | Reuses the generic fixed-right shift comparison rather than installing another shift datum. |
| `derivedTensorProduct_isTriangulated` | proposition | States exactness of the historical functor in the standard `Functor.IsTriangulated` vocabulary. |

The local names `Mod`, `Cpx`, `KMod`, and `DMod` are type-level abbreviations only. They reduce
statement noise and introduce no public notation or instances. The fixed right factor is explicit
because it determines the functor; availability and categorical coherence remain typeclasses.

## Proof-unit manifest

Exactly these declarations in `ReasLib/Algebra/Homology/DerivedCategory/TensorProduct.lean` have
body `:= sorry`:

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `DerivedCategory/TensorProduct` | `CategoryTheory.DerivedCategory.tensorRightFunctor_hasLeftDerivedFunctor` | Transport the canonical fixed-right derivability witness across `tensorRightFunctorSourceIso`. |
| `DerivedCategory/TensorProduct` | `CategoryTheory.derivedTensorProduct_isTriangulated` | Reuse triangulatedness of the canonical K-flat fixed-right derived tensor functor. |

All other public data in the leaf is an explicit definition or abbreviation assembled from the
canonical derived-category and derived-tensor owners. The axiom audit must therefore distinguish
these two proposition proofs from representative, functor, counit, and isomorphism data.
