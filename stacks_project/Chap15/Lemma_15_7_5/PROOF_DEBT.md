# Lemma 15.7.5 API

This leaf restricts the explicit relative module adjunction from Situation 15.7.1 and Lemma 15.7.2
to the full subcategories cut out by flatness.  Object properties, full subcategories, and the
restricted functor are concrete definitions; only preservation, reconstruction, and equivalence
laws remain proposition-valued proof debt.

## API design reasons

| Declaration | Kind | Design reason |
| --- | --- | --- |
| `FiberProductBaseChangeSituation.relativeFlatModuleProperty` | object property | Defines flatness of a `D'`-module after restriction to the actual pullback base `B'`.  The ring map is taken from the chosen situation instead of inferred through a potentially ambiguous algebra tower. |
| `FiberProductBaseChangeSituation.RelativeFlatModuleCat` | full subcategory | Reuses `ObjectProperty.FullSubcategory` so morphisms and inclusion are canonical; no bespoke bundled flat-module category is introduced. |
| `FiberProductBaseChangeSituation.relativeFlatPullbackProperty` | pullback object property | Requires flatness separately on the `D`-component over `B` and the `C'`-component over `A'`, exactly matching the two projections of the relative pullback category. |
| `FiberProductBaseChangeSituation.RelativeFlatPullbackCat` | full subcategory | Restricts the existing relative pullback category by the componentwise property and preserves its comparison isomorphism unchanged. |
| `FiberProductBaseChangeSituation.relativeModuleFunctor_obj_mem_flatPullbackProperty` | preservation law | Isolates the Prop evidence that the explicit relative base-change functor lands in the flat pullback subcategory; this is the only proof consumed by the restricted-functor constructor. |
| `FiberProductBaseChangeSituation.relativeFlatBaseChangeFunctor` | restricted functor | Uses `ObjectProperty.lift` on the existing `relativeModuleFunctor`, so its action on objects and morphisms remains definitionally tied to the canonical base-change data. |
| `FiberProductBaseChangeSituation.relativeModuleFiberProduct_flat` | descent law | States flatness of the fibre-product module independently of equivalence, allowing consumers to use the descent direction without installing categorical equivalence instances. |
| `FiberProductBaseChangeSituation.relativeModuleAdjunctionMap_isIso_of_flat` | reconstruction law | Exposes the unit-isomorphism statement for one flat module, the precise local reconstruction result used to prove full faithfulness. |
| `FiberProductBaseChangeSituation.relativeFlatBaseChangeFunctor_isEquivalence` | source-facing categorical clause | Packages the final result in the standard `Functor.IsEquivalence` proposition on the explicit restricted functor rather than creating a second equivalence functor as unfinished data. |

The local `Situation` notation only abbreviates the four rings and their ambient commutative-ring
instances.  It is nonexported and does not hide any mathematical input.  No local algebra/module
instance is added: all restriction maps and pullback comparison data are projections of `S`, which
avoids diamonds between the two paths through the fibre-product square.

Flatness of a particular object remains an ordinary proposition argument in the descent and
reconstruction laws.  It is not installed as a temporary instance because the result types do not
need typeclass search to recover it.  By contrast, `Functor.IsEquivalence` is the established
categorical class-valued conclusion and is therefore retained as the final API.

## Proof-unit manifest

The following declarations in `stacks_project/Chap15/Lemma_15_7_5.lean` have body exactly
`:= sorry`:

- `FiberProductBaseChangeSituation.relativeModuleFunctor_obj_mem_flatPullbackProperty`;
- `FiberProductBaseChangeSituation.relativeModuleFiberProduct_flat`;
- `FiberProductBaseChangeSituation.relativeModuleAdjunctionMap_isIso_of_flat`;
- `FiberProductBaseChangeSituation.relativeFlatBaseChangeFunctor_isEquivalence`.

The two object properties, two full subcategories, and `relativeFlatBaseChangeFunctor` remain
explicit concrete definitions.

## Concrete-data axiom audit

The private-overlay check reports:

```text
relativeFlatModuleProperty,
RelativeFlatModuleCat:
  [propext, Classical.choice, Quot.sound]

relativeFlatPullbackProperty,
RelativeFlatPullbackCat,
relativeFlatBaseChangeFunctor:
  [propext, sorryAx, Classical.choice, Quot.sound]
```

The pullback-domain property and full subcategory inherit `sorryAx` through the explicit
`relativeModuleCategory` comparison data from Situation 15.7.1.  The restricted functor also
consumes the unfinished proposition
`relativeModuleFunctor_obj_mem_flatPullbackProperty`.  These are transitive proof dependencies of
explicit definitions; neither full subcategory nor the functor is a whole-declaration data
placeholder.  The ordinary relative-flat module property and its full subcategory are already
free of `sorryAx`.
