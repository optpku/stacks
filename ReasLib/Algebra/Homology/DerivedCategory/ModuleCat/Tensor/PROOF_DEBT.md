# Proof Debt: Derived tensor availability for module categories

This leaf installs only proposition-valued availability gates for the canonical generic derived
tensor owners. It does not define a second tensor functor or choose a resolution.

## API design reasons

| Owner API | Design reason |
|---|---|
| `ModuleCat.hasDerivedTensor` | Supplies fixed-factor total left-derived tensoring for modules. The `Has` target is a `Prop`, so the instance records existence without selecting public functor data. |
| `ModuleCat.hasDerivedTensorBifunctor` | Keeps genuine two-variable derivability separate from fixed-factor derivability; consumers needing naturality in both variables can ask for exactly this gate. |
| `ModuleCat.derivedTensorBifunctorRightCompatible` | Connects the two-variable owner to its fixed-right view for one explicit derived object `E`. It does not assert or install a global strong-monoidal localization. |
| scoped notation `K \u2297[R]^L L` | Delegates directly to `DerivedTensor.Right.obj`; the notation introduces no alternate data owner and is scoped to avoid global parser pollution. |

The commutative-ring and same module-universe boundary matches the canonical ModuleCat tensor and
derived-category instances currently used by the implementation. `E` is explicit because the
compatibility proposition depends on that object; the ambient category and derived-category
availability remain typeclass structure.

## Proof-unit manifest

The following instances in `ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Tensor.lean` have
body exactly `:= sorry`:

- `ModuleCat.hasDerivedTensor`;
- `ModuleCat.hasDerivedTensorBifunctor`;
- `ModuleCat.derivedTensorBifunctorRightCompatible`.

All three targets are propositions. The scoped notation is explicit syntax over existing data.
