# Proof debt: universe-polymorphic free modules

## API design

| Declaration family | API reason |
|---|---|
| `ModuleCat.Free.obj`, `map`, `functor` | The free module is explicit `Finsupp` data in `Type (max u v)`. Using the maximum universe avoids forcing the ring and generator type into one universe while keeping the categorical object well-typed. |
| `ModuleCat.Free.mk`, `map_mk` | A named generator and its functorial formula are the fine-grained interface used by concrete presentations and extensionality. |
| `ModuleCat.Free.desc`, `desc_mk`, `hom_ext` | These declarations expose the universal property without requiring callers to unfold `Finsupp.lift`; the image-of-generators function remains explicit input data. |
| `ModuleCat.Free.toGenerators`, `desc_toGenerators`, `toGenerators_desc`, `homEquiv` | The two directions and their inverse laws package maps out of a free module as an actual equivalence, useful independently of the adjunction. |
| `ModuleCat.Free.homEquiv_naturality_left_symm`, `homEquiv_naturality_right`, `adjunction` | Naturality is separated from the equivalence data so the adjunction constructor receives exactly its two coherence proofs. |
| `ModuleCat.Free.counit`, `counit_mk`, `counit_app_epi` | The counit is the canonical functorial free presentation. Its component is globally epi because every module element has the explicit generator `mk R m` as a preimage. |

The object, map, generator, descent map, equivalence, adjunction, and counit are explicit data.
Their reported `sorryAx` can only enter through functor, inverse-law, naturality, or epi proof fields;
no free module, morphism, inverse function, or preimage is selected by an unproved existence theorem.

## Proof-unit manifest

| Declaration family | File | Intended proof unit |
|---|---|---|
| `map_id`, `map_comp`, `map_mk` | `ReasLib/Algebra/Category/ModuleCat/Free/Adjunction.lean` | Prove the `Finsupp.lmapDomain` identity, composition, and generator formulas. |
| `desc_mk`, `hom_ext`, `desc_toGenerators`, `toGenerators_desc` | `ReasLib/Algebra/Category/ModuleCat/Free/Adjunction.lean` | Establish the free-module universal property on generators. |
| `homEquiv_naturality_left_symm`, `homEquiv_naturality_right` | `ReasLib/Algebra/Category/ModuleCat/Free/Adjunction.lean` | Verify naturality of the universal-property equivalence in both variables. |
| `counit_mk`, `counit_app_epi` | `ReasLib/Algebra/Category/ModuleCat/Free/Adjunction.lean` | Compute the adjunction counit on generators and use those generators as explicit preimages. |
