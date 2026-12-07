# API Rationale: Lemma 15.92.10

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.DerivedCompletion.existsReflector` | Reflector existence is Prop-valued and independent of any later global choice of completion functor. |
| `DerivedCategory.DerivedCompletion.chosenReflector_spec` | Once a reflector is selected, its specification proves the chosen data satisfies the universal property. |
| `DerivedCategory.toDerivedCompletion` | The unit map is canonical concrete data attached to the selected reflector and is the main entry point for users. |
| `DerivedCategory.DerivedCompletion.toDerivedCompletion_comp_lift` | This equation exposes the universal factorization law without requiring callers to unfold the adjunction construction. |
| `DerivedCategory.CechCompletion.functor` | A finite generating family gives an explicit Cech internal-Hom model, useful for calculations even though the abstract reflector is generator-independent. |
| `DerivedCategory.CechCompletion.unit` | The concrete Cech unit is separated from the functor so its naturality and component formulas can be used directly. |
| `DerivedCategory.CechCompletion.obj_isDerivedComplete` | This theorem verifies that the explicit construction lands in the intended reflective subcategory. |
| `DerivedCategory.CechCompletion.unit_bijective` | The Hom-set bijection states the full universal property of the explicit Cech model, not only objectwise completeness. |

The owner distinguishes existential reflector evidence, selected canonical data, and an explicit
generator-dependent computational model. Choice is confined to `chosenReflector`; its specification
and the Cech universal property prevent opaque selection from leaking into mathematical statements.
