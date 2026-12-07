# API Rationale: Lemma 15.97.7

| Recalled API | Design reason |
|---|---|
| `LinearMap.ProductRange.exists_fgIdeal` | A finitely generated ideal is the algebraic certificate for the locus where a product-range map splits; existence avoids choosing generators or a complement globally. |

The ideal witness remains existential because no canonical generating set is available. The theorem
is placed on the generic product-range construction, making it reusable beyond eta complexes.
