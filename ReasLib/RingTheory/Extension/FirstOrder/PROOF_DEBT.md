# Universal first-order thickenings: API design and proof debt

| Declaration | Classification | Design reason |
| --- | --- | --- |
| `Algebra.Extension.FirstOrder.IsUniversal` | `promote` | The universal property belongs to an algebra extension, not to Chap10. Its leading universe parameter records the size of testing algebras; writing `IsUniversal.{x} P` is honest about Lean's universe boundary while avoiding raw `@` applications. |
| `Algebra.Extension.FirstOrder.IsUniversal.existsUniqueLiftAt` | `promote` | This is the direct consumer theorem at the predicate's testing universe. It prevents downstream users from destructuring the conjunction. |
| `Algebra.Extension.FirstOrder.IsUniversal.existsUniqueLift` | `promote` / bridge | Its hypothesis is explicitly `IsUniversal.{max x y}` for a target in `Type x`. This records the only generally valid resizing direction: lift a smaller target into the predicate universe. |
| `Algebra.Extension.FirstOrder.IsUniversal.baseChange` | `promote` / generalize | Arbitrary base change is the natural owner theorem; localization of the base ring is a specialization, rather than a target-localization theorem mislabeled as source localization. |
| `Algebra.Extension.FirstOrder.IsUniversal.localization` | `promote` | Target localization is independent of the textbook item and consumes Mathlib's canonical `Extension.localization`. |
| `Algebra.Extension.FirstOrder.IsUniversal.existsUniqueDerivation` | `promote` | Applying universality to a trivial square-zero extension gives the reusable derivation-level universal property. |
| `Algebra.Extension.FirstOrder.IsUniversal.formallyUnramified` | `promote` / generalize | Universality alone forces the source ring to be formally unramified; no target formal-unramifiedness instance is required. |
| `Algebra.Extension.FirstOrder.IsUniversal.tensorMapBaseChange_bijective` | `promote` / generalize | The canonical tensor-extended Kaehler map is bijective from universality alone, with an inverse induced by unique derivation extension. |
| `Algebra.Extension.kerCotangentEquiv` | `reuse_existing` / bridge | Mathlib's `Extension.Cotangent` remains the conormal carrier. The bridge shows that a square-zero kernel presents it directly, without a second proof-indexed type or local module instances. |

## Concrete-data audit

`kerCotangentEquiv` is built from Mathlib's canonical quotient map
`Extension.Cotangent.mk`. Its inverse is obtained from the proved bijectivity of
that map under the explicit square-zero hypothesis. The declaration does not
depend on `sorryAx` and chooses no extension, presentation, basis, or module
structure.

## Exact proof-unit manifest

There are no `sorry` proof units in the declarations listed above.
`existsUniqueLift`, `baseChange`, and `localization` transport the lifting
property through the corresponding `ULift`, tensor-product, and localization
universal properties. The derivation, unramifiedness, and Kaehler comparison
theorems are also complete and do not depend on `sorryAx`.
