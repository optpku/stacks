# API Rationale: Lemma 15.104.2

| Recalled API | Design reason |
|---|---|
| `HomologicalComplex₂.CoaugmentedResolution.ProductTotal.map_quasiIso_of_columnwise` | The reusable theorem states that columnwise quasi-isomorphisms pass to product totals in any abelian category with exact countable products. |
| `AddCommGrpCat specialization of HomologicalComplex₂.CoaugmentedResolution.ProductTotal.map_quasiIso_of_columnwise` | The source check records the abelian-group case while reusing the same generic map and quasi-isomorphism criterion. |

Keeping the owner categorical prevents a proof about product exactness from being tied to one concrete
category.  The specialization documents source fidelity and introduces no new map, instance, or
assumption.
