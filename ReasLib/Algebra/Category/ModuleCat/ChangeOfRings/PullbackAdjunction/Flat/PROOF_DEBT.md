# Flat pullback adjunction API

## API design reasons

| Declaration | Kind | Design reason |
|---|---|---|
| `CategoryTheory.ModuleCat.Pullback.Flat.property` | object property | Requires algebraic flatness componentwise on the existing pullback category, reusing `ModuleCat.flat` rather than defining another flatness predicate. |
| `CategoryTheory.ModuleCat.Pullback.Flat.Category` | category view | Is the standard full subcategory selected by `property`, preserving the ambient pullback morphisms definitionally. |
| `CategoryTheory.ModuleCat.Pullback.Flat.baseChange_mem` | closure theorem | Isolates the proposition that both scalar-extension components of a flat module remain flat. |
| `CategoryTheory.ModuleCat.Pullback.Flat.baseChangeFunctor` | concrete functor | Restricts the shared base-change functor with `ObjectProperty.lift`; no new object or morphism map is chosen. |
| `CategoryTheory.ModuleCat.Pullback.Flat.rightAdjoint_mem` | closure theorem | Records the substantive descent statement that a fibre product of componentwise flat modules is flat over the pullback ring. |
| `CategoryTheory.ModuleCat.Pullback.Flat.rightAdjointFunctor` | concrete functor | Restricts the already-owned right adjoint using `rightAdjoint_mem`, giving consumers an explicit functor between the two full subcategories. |
| `CategoryTheory.ModuleCat.Pullback.Flat.unit_isIso` | reconstruction theorem | Uses the canonical adjunction unit and the standard `IsIso` predicate; it does not construct a second inverse morphism. |
| `CategoryTheory.ModuleCat.Pullback.Flat.baseChangeFunctor_isEquivalence` | equivalence property | Packages the source conclusion as `Functor.IsEquivalence` on the explicit base-change functor without selecting quasi-inverse data. |

The mathematical input `S` remains explicit and all ring structures are inferred.  Bundled
objects of `ModuleCat.Flat` carry their flatness proofs, avoiding local reconstruction of
`Module.Flat` instances.  `unit_isIso` instead accepts `hL` explicitly because it applies to an
arbitrary ambient `ModuleCat` object.  No local notation or instance is introduced.

The direct imports expose exactly the shared pullback adjunction and the `ModuleCat.Flat` full
subcategory that occur in public types.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Category/ModuleCat/ChangeOfRings/PullbackAdjunction/Flat.lean` have body exactly
`:= sorry`:

- `CategoryTheory.ModuleCat.Pullback.Flat.baseChange_mem`;
- `CategoryTheory.ModuleCat.Pullback.Flat.rightAdjoint_mem`;
- `CategoryTheory.ModuleCat.Pullback.Flat.unit_isIso`;
- `CategoryTheory.ModuleCat.Pullback.Flat.baseChangeFunctor_isEquivalence`.

## Concrete-data axiom audit

Private-overlay compilation reports:

```text
property            [propext, Classical.choice, Quot.sound]
Category            [propext, Classical.choice, Quot.sound]
baseChangeFunctor   [propext, sorryAx, Classical.choice, Quot.sound]
rightAdjointFunctor [propext, sorryAx, Classical.choice, Quot.sound]
```

The two functors are explicit `ObjectProperty.lift` constructions.  Their `sorryAx` dependencies
enter only through the proposition-valued membership fields `baseChange_mem` and
`rightAdjoint_mem`; the underlying object and morphism maps are shared owner data.
