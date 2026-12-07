# API Rationale: Lemma 15.9.4

| Recalled API | Design reason |
|---|---|
| `Algebra.exists_quotient_unit_and_etale_away_of_zeroLocus` | A closed-set condition produces an element that is a quotient unit and whose away localization is etale. |
| `Algebra.exists_quotient_unit_and_etale_away_of_zeroLocus_subset_etaleLocus` | The etale-locus inclusion wrapper matches the geometric hypothesis most callers possess. |

Element choice remains existential; the two entry points separate raw zero-locus data from the
canonical etale-locus formulation.
