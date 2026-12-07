# API rationale: commutative squares of scalar extension

This leaf has no theorem proof units.  Both declarations are explicit
categorical data assembled from Mathlib owners, and their `#print axioms`
audit must remain free of `sorryAx`.

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `ModuleCat.extendScalarsCommSq` | 5/5 | A commuting square, rather than a pushout square, is the weakest input needed to compare the two scalar-extension routes.  The four ring maps stay explicit because none is canonically recoverable from the other three.  The equality `f.comp p = g.comp q` is an ordinary proposition, not a typeclass: many different squares may coexist for the same rings.  Returning `CatCommSqOver` keeps the two functors and their natural isomorphism in the canonical categorical owner. |
| `ModuleCat.extendScalarsToPullback` | 5/5 | Downstream descent and formal-gluing constructions consume the induced functor into the categorical pullback.  It is derived from `extendScalarsCommSq`, rather than rebuilding the two components and comparison, so there is one owner for the commutative-square data. |
| `moduleCatBaseChangeSquare` | 4/5 | The chapter name is retained as a source-facing `abbrev`, so existing 15.6--15.7 consumers keep their exact square type while reusable code imports the namespaced owner. |
| `moduleCatBaseChangeToCategoricalPullback` | 4/5 | The labeled 15.6.3.1 declaration remains a source-faithful `abbrev` of the canonical pullback functor.  It preserves the textbook entry without creating a second data owner. |

The four rings currently share one universe because Mathlib's
`ModuleCat.extendScalarsComp` is stated with all of its rings in one universe.
This is an implementation boundary rather than a mathematical assumption.  A
future universe-polymorphic version should first generalize that lower-level
owner instead of rebuilding its comparison isomorphism here.

This owner deliberately does not assume `Algebra` instances.  Ring homomorphisms
are the primary inputs to `ModuleCat.extendScalars`; installing arbitrary
ambient algebra structures would create instance diamonds and would obscure
which maps form the square.

For formal gluing, this is the low-level dependency needed to construct the
base-change functor
`LocalizedModule.Away.Gluing f ⥤ LocalizedModule.Away.Gluing (fun i ↦ φ (f i))`.
Each overlap comparison comes from the square formed by the localization maps
and `Localization.awayMap φ`; only after that concrete functor exists should a
formal-gluing datum be represented by an isomorphism between the canonical
localized gluing of the base module and the base-changed local gluing.

## Proof-unit manifest

There are no `:= sorry` declarations in this leaf.

The compatibility declarations `moduleCatBaseChangeSquare` and
`moduleCatBaseChangeToCategoricalPullback` in
`stacks_project/Chap15/15_6_3_1.lean` are explicit abbreviations, not proof
units.  Their `#print axioms` audit should therefore match the two canonical
owners and remain free of `sorryAx`.
