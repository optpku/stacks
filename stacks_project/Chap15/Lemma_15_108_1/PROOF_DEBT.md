# API Rationale: Lemma 15.108.1

| Recalled API | Design reason |
|---|---|
| `Ideal.comap_ne_bot_of_localization_etale` | The strongest structural case packages localization and etaleness into a direct nonzero-contraction criterion. |
| `Ideal.comap_ne_bot_of_flat_localization_unramified` | This atomic variant isolates the weaker flat-localization plus unramified hypotheses. |
| `Ideal.comap_ne_bot_of_flat_localization_quasiFinite` | The quasi-finite criterion is independent of unramifiedness and supports dimension-theoretic applications. |
| `Ideal.comap_ne_bot_of_flat_localization_integral` | Integrality supplies a separate lying-over route to the same contraction conclusion. |
| `Ideal.comap_ne_bot_of_flat_fiber_specialization_eq` | The fiber formulation replaces finiteness conditions by flatness and absence of a nontrivial specialization. |
| `Ideal.comap_ne_bot_of_genericPoint_fiber_specialization_eq` | This companion specializes to preservation of the generic point and a fiber specialization equality. |
| `Ideal.comap_ne_bot_of_unique_genericFiber` | The minimal topological criterion uses uniqueness of the point over the generic point. |

The seven theorems are not bundled into a disjunction because callers generally possess one concrete
hypothesis package and should not strengthen it.  Each uses the canonical ideal comap and existing
map/algebra predicates; no chosen lying-over prime or generic-fiber point is exported.
