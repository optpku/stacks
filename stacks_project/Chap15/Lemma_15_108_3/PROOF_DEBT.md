# API Rationale: Lemma 15.108.3

| Recalled API | Design reason |
|---|---|
| `typed specialization of Algebra.EssEtale.of_geometricallyUnibranch_of_injective via Algebra.essEtale_iff_exists_etale` | The source check converts the intrinsic essentially-etale conclusion into an existential etale algebra and localization presentation. |

The owner theorem uses canonical local, finite-type, and geometric-unibranch structures.  Injectivity,
maximal-ideal equality, and residue separability remain explicit map-specific hypotheses.  The etale
presentation is existential so no intermediate algebra or localization submonoid is selected globally.
