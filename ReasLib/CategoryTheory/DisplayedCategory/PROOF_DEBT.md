# Proof Debt: Displayed-Category Support

This support layer keeps all non-`Prop` displayed data explicit.  The object family, dependent
hom family, identity and composition operations, total-category projections, fiber inclusions,
displayed functors, and displayed natural-transformation components are not selected from
existence statements.  The current `sorryAx` dependencies are confined to the proposition-valued
category laws, functor laws, naturality laws, and based-category compatibility fields listed below.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Structure` | `DisplayedCategory.id_comp`, `comp_id`, `assoc` | Verify the dependent category laws after primitive equality transport of the base arrow. |
| `Transport` | object and base-arrow cast laws | Reduce successive, inverse, and compositional transports to `Eq.rec`; establish the stated injectivity and equivalence API. |
| `Transport/Endpoint` | `Hom.cast_obj` endpoint laws | Verify source/target transport, its transitivity and equivalence, independently of base-arrow transport. |
| `Total` | extensionality, category laws, and hom-lift certificates | Prove dependent extensionality of total objects and morphisms, verify the total category/projection laws, and validate `isHomLift_of_eq`. |
| `Total/Transport` | endpoint casts for total morphisms | Verify transport through source and target total-object equalities, including cancellation, injectivity, and the common-endpoint equality criterion. |
| `Fiber` | intrinsic fiber category, inclusion, and `IsHomLift` instances | Verify the transported identity/composition in the intrinsic fiber and the direct `lift_isHomLift`/inclusion certificates. |
| `Fiber/Computation` | `ofLift`/`ofBase` inverse and inclusion computation | Verify both the typeclass-driven and explicit-base-equality reconstructions of fiber morphisms and their inverse-to-inclusion laws. |
| `Fiber/Comparison` | `toFunctorFiber`, `equivalence`, and `HasFibers` | Verify the strict-fiber comparison, its equivalence, and the induced canonical `HasFibers` instance. |
| `Fiber/Functor` | `DisplayedFunctor.fiberFunctor.*` | Verify restriction of displayed identity/composition maps and compatibility with total inclusions. |
| `Fiber/Functor/Category` | fixed-fiber evaluation functor | Verify functoriality of evaluating displayed functors and identity-base transformations at a chosen intrinsic fiber. |
| `Fiber/NatTrans` | `fiberApp`, fiber restriction, and normalized composition | Verify identity-base fiber naturality for arbitrary `F : C ⥤ C'` and the transport used by `vcomp`. |
| `Functor` | reindex calculus, extensionality, displayed identity/composition, and totalization | Check `reindex_obj`, heterogeneous `reindex_map`, `ext`, totalization, displayed map laws against `F.map_id` and `F.map_comp`, and the reindexed `id_comp`/`comp_id`/`assoc` laws. The functor equality in these laws is the canonical `Functor.id_comp`/`Functor.comp_id`/`Functor.assoc`, not a base-category equality. |
| `Functor/Computation` | identity/composite component readouts | Prove the small computation lemmas for displayed object and morphism maps. |
| `Functor/Reindex` | cancellation, injectivity, and composition compatibility | Verify the equivalence calculus for equality transport of displayed functors and its compatibility with displayed composition. |
| `Functor/Category` | fixed-base category and totalization functor | Verify the normalized identity/composition readouts; the category laws and functor laws reduce to the corresponding `DisplayedNatTrans` laws. |
| `NatTrans` | displayed naturality, reindex calculus, and normalized vertical composition | Prove naturality after transporting along `α.naturality`, verify `reindex_trans`, `comp_reindex`, the reindexed `id_comp`/`comp_id`/`assoc` laws, `total_reindex`, and the `vcomp` unit/associativity/totalization laws. |
| `NatTrans/Reindex` | cancellation and injectivity | Verify the equivalence calculus for equality transport of displayed natural transformations. |
| `NatTrans/Whiskering` | left/right/horizontal composition | Verify dependent naturality and compatibility of whiskering with totalization. |
| `Based/Total` | `DisplayedCategory.Total.toBased` | Verify the based projection wrapper and its projection equality. |
| `Based` | `DisplayedFunctor.toBased`, `toBasedOver`, `DisplayedNatTrans.toBased` | Establish the same-base and general based-functor projection equalities and the hom-lift condition for a same-base displayed natural transformation. |

The six domain adapters under Chap13 follow the same rule.  Their concrete owners remain in the
resolution, realization, Grothendieck, and Postnikov modules; each adapter only supplies the
neutral `DisplayedCategory` packaging and a named `reindex_eq_cast` or `changeBase_eq_cast` bridge.
Their law fields are proposition-valued and may inherit the owner proof debt.  The Grothendieck
total bridge is now definitionally `DisplayedCategory.Total (displayedCategory ...)`; the legacy
`Map/Total/Displayed` and `Map/Total/Displayed/Computation` paths are import-compatible check leaves,
not a second equivalence owner.  Consequently there is no separate unit/counit proof debt for the
Grothendieck total category.
