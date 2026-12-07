# Localizer-Morphism Proof Debt

The comparison isomorphism in `Computation.lean` is the explicit canonical data supplied by
Mathlib's `CatCommSq` instance.  Its `#print axioms` audit contains only `propext`,
`Classical.choice`, and `Quot.sound`; in particular, its data does not depend on `sorryAx`.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Localization/LocalizerMorphism/Resolution/{Right,Left}` | identity and composition computations, comparison naturality, functor computations, natural-transformation laws, and `nonempty_iff` | Unpack Mathlib's right/left resolution categories for an arbitrary localizer morphism. The model, comparison, model morphism, target morphism, model functor, target-model functor, and natural-transformation components are explicit; only proposition-valued laws are deferred. |
| `Localization/LocalizerMorphism/Computation` | `facIso.hom_naturality`, `facIso.inv_naturality`, `localizedFunctor.map_localization`, `localizedFunctor.map_Q` | Expose naturality of the canonical localization square and solve it for the induced map by conjugation. |
| `Localization/LocalizerMorphism/Comma/Basic` | the target/source denominator functor laws and their object/map computations | Map denominator objects and refinements under the underlying functor; only functoriality and projection equalities are deferred. |
| `Localization/LocalizerMorphism/Comma/Computation` | the costructured/structured-arrow object, map, and projection formulas | Unfold the standard `map₂` construction and normalize it through `facIso`. |
| `Localization/LocalizerMorphism/Comma/Functoriality/{Target,Source}` | identity and composition comparison naturality and component formulas | Establish functoriality in the localizer morphism for ordinary target/source denominator categories using explicit identity-component isomorphisms. |
| `Localization/LocalizerMorphism/Comma/Projection` | naturality and computation laws for `compProjIso` and `diagramIso` | Show that the induced localization-comma functors commute with source/target projection; the isomorphism components themselves are explicit identities. |
| `Localization/LocalizerMorphism/Comma/Comparison` | component compatibility and naturality for the target/source `commaIso` declarations | Compare the two denominator-to-localization-comma routes using localization of mapped denominators and naturality of `facIso`. |
| `Localization/LocalizerMorphism/Comma/Final` | full/faithful and final/initial instances for denominator and localization-comma functors | Use target/source refinements with full faithfulness and the appropriate target calculus, then transfer finality through `commaIso` and denominator-comma finality. |
| `Localization/LocalizerMorphism/Comma/EssentiallyConstant` | filtered/cofiltered essential-constancy comparison theorems | Compose final/initial reindexing, the canonical projection diagram isomorphism, and, when requested, reflection through a retract-closed full subcategory. |
| `Localization/LocalizerMorphism/Shift` | `facIso.homCommShift`, `localizedFunctor.commShiftIso_hom_app`, `localizedFunctor.commShiftIso_inv_app` | Show that the canonical localization comparison respects shifts and expose both component formulas for the induced functor on source-localization objects. |
| `Localization/LocalizerMorphism/Triangulated` | `localizedFunctor.hasTriangulatedStructure` | Reflect a triangulated structure through an exact localization that is essentially surjective on arrows. |
| `Localization/LocalizerMorphism/Triangulated` | `localizedFunctor.isTriangulated` | Specialize structure descent to the canonical shift comparisons and triangulated instances on the three input functors. |
