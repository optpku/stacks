# Regular maps from fields: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.Regular.instAlgebraMap` | Turns geometric regularity of a field algebra into the canonical regularity instance for its structure map. |
| `RingHom.Regular.isRegularRing_of_field` | Extracts target-ring regularity from an explicit regular-map proof without requiring a local instance. |
| `RingHom.Regular.algebraMap_iff_isSeparableOver` | Owns the field-extension specialization where regularity is exactly Stacks-style separability. |
| `Algebra.IsGeometricallyRegular.of_regularMap` | Supplies the reverse bridge from a regular field structure map to the algebra-level predicate. |

These APIs remain field-specific because the residue-field fiber of a field map
collapses to the target algebra; that simplification is not valid for a general
base ring. The equivalence uses `Algebra.IsSeparableOver`, not a finite-only
separability predicate, so no finite-dimensional hypothesis is forced.

## Exact proof-unit manifest

The following four declarations in `ReasLib/RingTheory/Regular/Field.lean` have
bodies exactly `:= sorry`:

1. `RingHom.Regular.instAlgebraMap`
2. `RingHom.Regular.isRegularRing_of_field`
3. `RingHom.Regular.algebraMap_iff_isSeparableOver`
4. `Algebra.IsGeometricallyRegular.of_regularMap`
