# Proof Debt: Derived tensor under change of rings

This owner contains the reusable APIs for tags `06Y6` and `0BYK`. It composes canonical scalar
extension with canonical fixed-right derived tensoring; it does not define a parallel derived
tensor implementation.

## API design reasons

| Owner API | Kind | Design reason |
|---|---|---|
| `CategoryTheory.derivedTensorChangeOfRings` | explicit functor | The definition is exactly derived extension along the explicit ring map `sigma` followed by fixed-right derived tensoring by `N`. Both inputs determine the functor and therefore remain explicit. |
| scoped notation `K \u2297[R]^L[A] N` | source notation | Uses `algebraMap R A` only in the notation layer. The owner keeps an explicit ring homomorphism, allowing non-canonical maps and avoiding an unnecessary `Algebra R A` requirement in the core API. |
| `derivedTensorChangeOfRings_commShift` | explicit structure | Composes the existing shift structures of scalar extension and derived tensoring; no shift comparison is selected by proof. |
| `derivedTensorChangeOfRings_isTriangulated` | proposition | Records exactness of the composite in the standard `Functor.IsTriangulated` vocabulary. |
| `derivedTensorChangeOfRingsObjIso` | definitional comparison | Makes the objectwise scalar-extension factorization available as an `Iso`; it is reflexive because the functor is defined by composition. |
| `derivedTensorChangeOfRingsMap` | explicit natural transformation | Varies the fixed right factor through the canonical two-variable derived tensor functor, so functoriality is shared with the bifunctor owner. |
| `derivedTensorChangeOfRingsMap_app` | component law | Exposes the transported `(id, f)` component without asking clients to unfold whiskering and curry comparisons. |
| `derivedTensorChangeOfRingsMapOfComplex` | complex specialization | Applies the same map to `DerivedCategory.Q.map f`; it is a convenience view, not a second transformation. |
| the two `..._isIso` theorems | proposition gates | Separate the derived-object `IsIso f` criterion from the source-level `QuasiIso f` criterion, matching the evidence available at each layer. |

The current aligned universe and commutative-ring assumptions match the ModuleCat scalar-extension
and tensor owners used by this facade. No local algebra instance, tensor model, or representative
is installed.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Tensor/ChangeOfRings.lean` have body exactly
`:= sorry`:

- `CategoryTheory.derivedTensorChangeOfRings_isTriangulated`;
- `CategoryTheory.derivedTensorChangeOfRingsMap_app`;
- `CategoryTheory.derivedTensorChangeOfRingsMap_isIso`;
- `CategoryTheory.derivedTensorChangeOfRingsMapOfComplex_isIso`.

The functor, shift structure, object isomorphism, and both natural transformations are explicit
data. They may inherit upstream derivability proof debt but are not whole-declaration placeholders.
