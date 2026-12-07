# API Rationale: Remark 15.92.11

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.DerivedCompletion.Reflector` | The structure packages a completion functor, unit, landing property, and universal property so selected data cannot become inconsistent. |
| `DerivedCategory.DerivedCompletion.Reflector.completion` | The projection exposes the concrete functor carried by any reflector witness. |
| `DerivedCategory.DerivedCompletion.existsReflector` | Existence is kept Prop-valued and proves the mathematics before any global selection is made. |
| `DerivedCategory.DerivedCompletion.chosenReflector` | A single noncomputably chosen reflector supplies stable downstream data; selection occurs only after existence is established. |
| `DerivedCategory.DerivedCompletion.chosenReflector_spec` | The specification reconnects the selected reflector to the existential theorem and audits the choice. |
| `DerivedCategory.DerivedCompletion.chosenReflectorIso` | Any supplied reflector is canonically isomorphic to the chosen one, proving independence from the selection. |
| `DerivedCategory.derivedCompletion` | The public completion functor is the selected reflector's projection, giving users a concise stable name. |
| `DerivedCategory.derivedCompletionOf` | The object-level abbreviation makes completion usable without spelling the functor application. |
| `DerivedCategory.toDerivedCompletion` | The adjunction unit is canonical concrete natural-transformation data and represents the universal map. |
| `DerivedCategory.toDerivedCompletion_naturality` | The component equation is exposed for rewriting without unfolding the natural transformation. |
| `DerivedCategory.derivedCompletionOf_isDerivedComplete` | This verifies that every selected completion object lies in the reflective subcategory. |

Choice is isolated in `chosenReflector`; all public functor and unit data derive from it, and the
specification/isomorphism APIs prove that mathematical results do not depend on the choice. The
facade does not create a second reflector or local instance.
