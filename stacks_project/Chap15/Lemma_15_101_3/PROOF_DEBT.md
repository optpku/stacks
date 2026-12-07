# API Rationale: Lemma 15.101.3

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IdealPower.QuotientComplex.comparison_isIso` | The main theorem attaches invertibility to the canonical pro-comparison while keeping boundedness and termwise finiteness as explicit mathematical inputs. |
| `typed specialization of CategoryTheory.DerivedCategory.IdealPower.QuotientComplex.comparison_isIso` | The typed check records the exact Noetherian, bounded-below, bounded-above, and finite-term source assumptions without creating a chapter-only wrapper. |
| `CategoryTheory.DerivedCategory.IdealPower.QuotientComplex.stage` | A stage is exposed so computations can address the quotient by `I^(n+1)` directly rather than unfold the whole system. |
| `CategoryTheory.DerivedCategory.IdealPower.QuotientComplex.step` | The transition map is public because compatibility and pro-morphism proofs need its concrete direction and indexing convention. |
| `CategoryTheory.DerivedCategory.IdealPower.QuotientComplex.system` | The derived-tensor quotient stages are bundled as the canonical sequential system used by the comparison theorem. |
| `CategoryTheory.DerivedCategory.IdealPower.QuotientComplex.standardSystem` | The termwise quotient-complex tower remains a distinct model, making the comparison meaningful rather than identifying two constructions by definition. |
| `CategoryTheory.DerivedCategory.IdealPower.QuotientComplex.comparison` | The natural transformation owns stagewise coherence before passage to the pro-category. |
| `CategoryTheory.Pro.SequentialHom.ofNatTrans` | This generic bridge turns a coherent sequential natural transformation into the explicit representative format used for pro-morphisms. |
| `CategoryTheory.Pro.SequentialHom.toHom` | The quotient-category projection exposes the actual pro-category morphism whose invertibility is asserted. |

The system is indexed so stage `n` means exponent `n + 1`; exposing `stage` and `step` prevents that
convention from being duplicated downstream.  Boundedness proofs remain ordinary parameters rather
than instances because they are properties of the chosen complex, while the Noetherian ring
structure is canonical ambient data.
