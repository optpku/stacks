# Finite-projective pullback adjunction API

## API design reasons

| Declaration | Kind | Design reason |
|---|---|---|
| `CategoryTheory.ModuleCat.Pullback.FiniteProjective.property` | object property | Expresses finite projectivity componentwise on the existing pullback category.  Reusing `ObjectProperty` supplies the standard full-subcategory and lift interface without defining another bundled predicate. |
| `CategoryTheory.ModuleCat.Pullback.FiniteProjective.Category` | category view | Is definitionally the full subcategory cut out by `property`, so its morphisms remain the canonical pullback-module morphisms. |
| `CategoryTheory.ModuleCat.Pullback.FiniteProjective.baseChange_mem` | closure theorem | Isolates the only proof needed to restrict the existing base-change functor: scalar extension preserves finite projectivity in each component. |
| `CategoryTheory.ModuleCat.Pullback.FiniteProjective.baseChangeFunctor` | concrete functor | Uses `ObjectProperty.lift` on the shared `extendScalarsToPullback`; it does not choose a second object or morphism map. |
| `CategoryTheory.ModuleCat.Pullback.FiniteProjective.baseChangeFunctor_isEquivalence` | equivalence property | Uses `Functor.IsEquivalence` on the explicit functor, which is sufficient for categorical consumers and avoids choosing quasi-inverse data at statement stage. |

The only explicit input is `S`, the mathematical pullback square.  Finite projectivity is carried
by `ModuleCat.FiniteProjective` and the componentwise object property rather than reconstructed as
local `Module.Finite` and `Module.Projective` instances.  No local notation or instance is needed.

No restricted right-adjoint functor is exposed in this leaf.  The source result asks for an
equivalence of the explicit base-change functor, and there is no current consumer of separately
bundled inverse data.  Adding such a functor now would enlarge the concrete-data surface without
removing a downstream obligation.

The direct public imports are exactly the full-subcategory API, the finite-projective ModuleCat
owner, and the shared pullback adjunction owner; all three occur in public declaration types or
constructors.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Category/ModuleCat/ChangeOfRings/PullbackAdjunction/FiniteProjective.lean` have
body exactly `:= sorry`:

- `CategoryTheory.ModuleCat.Pullback.FiniteProjective.baseChange_mem`;
- `CategoryTheory.ModuleCat.Pullback.FiniteProjective.baseChangeFunctor_isEquivalence`.

`property`, `Category`, and `baseChangeFunctor` are explicit data.  Private-overlay compilation
reports:

```text
property          [propext, Classical.choice, Quot.sound]
Category          [propext, Classical.choice, Quot.sound]
baseChangeFunctor [propext, sorryAx, Classical.choice, Quot.sound]
```

Thus `property` and `Category` contain no deferred data.  The functor's sole `sorryAx` dependency
enters through its proposition-valued `baseChange_mem` field; its object and morphism maps are the
explicit shared base-change functor.
