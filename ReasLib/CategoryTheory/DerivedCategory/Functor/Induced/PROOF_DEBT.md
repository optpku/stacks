# Proof Debt: Induced Homotopy-to-Derived Functors

The induced-functor leaves separate concrete functor data from the Prop-valued computation and
comparison statements.  The public owners are `Functor.Homotopy.toDerived`,
`Functor.Homotopy.comp`, and `Functor.Homotopy.Comp`; none imports a chapter module.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Preadditive` | `Functor.Homotopy.toDerived_obj`, `Functor.Homotopy.toDerived_map` | Compute the object and morphism actions of the homotopy-to-derived construction. |
| `Preadditive` | `Functor.Homotopy.comp_obj`, `Functor.Homotopy.comp_map` | Compute the two-stage action on homotopy categories. |
| `Preadditive` | `Functor.Homotopy.Comp.toDerived_obj`, `Functor.Homotopy.Comp.toDerived_map` | Compute the derived target of a two-stage homotopy construction. |
| `Preadditive` | `Functor.Homotopy.Comp.isomorphicOfIso`, `Functor.Homotopy.Comp.isomorphic` | Transport the canonical comparison isomorphism to the corresponding `IsIsomorphic` propositions. |
| `TotalLeftDerived` | `Functor.Homotopy.LeftDerived.total_def`, `Functor.Homotopy.LeftDerived.counit_def` | Expose the defining total-left-derived functor and counit equations. |
