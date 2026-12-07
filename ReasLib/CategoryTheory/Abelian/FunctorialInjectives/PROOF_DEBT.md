# Proof debt: functorial injective embeddings

## API design

| Declaration family | API reason |
|---|---|
| `HasFunctorialInjectives` | The class stores the actual endofunctor and natural embedding together with only Prop-valued mono/injective fields. This is canonical ambient structure when a category has a selected functorial construction. |
| `HasFunctorialInjectives.mono_ι`, `obj`, `map` | These are direct instance and notation-level projections from the stored data, preventing clients from repeatedly unfolding the class. |
| `HasFunctorialInjectives.arrowFunctor` | The arrow view is derived from the primary natural transformation, so new constructions do not need a separate source-functor equality. |
| `arrowFunctor.comp.left`, `arrowFunctor.obj.left`, `arrowFunctor.obj.right`, `arrowFunctor.obj.hom`, `arrowFunctor.map.right` | These formulas make the derived arrow view computationally usable while keeping all casts inside the owner. |
| `HasFunctorialInjectives.presentation` | Each object gets the explicit chosen target and component map already stored by the class; only the injective/mono proof fields are added. |
| `HasFunctorialInjectives.ι.commSq`, `ι.naturality` | The square and equality forms serve diagrammatic and rewriting clients without duplicating the map data. |
| `HasFunctorialInjectives.sourceObj_eq`, `ofArrowFunctor` | These are compatibility APIs for the former arrow-functor presentation. `ofArrowFunctor` explicitly uses `J ⋙ Arrow.rightFunc`; proof debt appears only in naturality and mono fields. |
| `EnoughInjectives` instance | A functorial choice canonically supplies an ordinary injective presentation, so the weaker property should be inferred automatically. |

The class, derived arrow functor, presentations, and compatibility constructor contain explicit
object/map data. Any `sorryAx` enters only through functor laws, naturality, mono, injectivity, or
equality proofs; no target object or embedding map is chosen by an unproved existential theorem.

## Proof-unit manifest

| Declaration family | File | Intended proof unit |
|---|---|---|
| `mono_ι` | `ReasLib/CategoryTheory/Abelian/FunctorialInjectives/Definition.lean` | Lift componentwise monomorphisms to a mono natural transformation. |
| `arrowFunctor.comp.left`, `arrowFunctor.obj.left`, `arrowFunctor.obj.right`, `arrowFunctor.obj.hom`, `arrowFunctor.map.right` | `ReasLib/CategoryTheory/Abelian/FunctorialInjectives/Definition.lean` | Unfold the derived natural-transformation arrow functor. |
| `ι.commSq`, `ι.naturality` | `ReasLib/CategoryTheory/Abelian/FunctorialInjectives/Definition.lean` | Restate naturality in square and reassociated equality form. |
| `sourceObj_eq` | `ReasLib/CategoryTheory/Abelian/FunctorialInjectives/Definition.lean` | Evaluate the supplied source-functor equality at one object. |
| `ofArrowFunctor` law fields | `ReasLib/CategoryTheory/Abelian/FunctorialInjectives/Definition.lean` | Transport arrow components along the source identification and prove naturality and monicity. |
