# API Rationale: Lemma 15.108.2

| Recalled API | Design reason |
|---|---|
| `typed specialization of Algebra.UnramifiedAt.exists_etale_away_of_geometricallyUnibranch_of_injective` | The theorem existentially produces an element outside the chosen prime whose away localization is etale under exactly the local geometric-unibranch and injectivity hypotheses. |

The element is existential because no canonical etale neighborhood exists.  Unramifiedness at the
prime and local-ring-map injectivity are explicit evidence, while the contracted localization's
geometric-unibranch property is canonical ambient structure.
