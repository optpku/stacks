# API Rationale: Lemma 15.4.1

| Recalled API | Design reason |
|---|---|
| `LinearMap.IsArtinReesBound.perturb_of_finite_exact` | Finite exact complexes retain an Artin--Rees bound after sufficiently deep perturbation. |
| `Function.Exact.perturb_of_finite_artinRees` | The companion theorem states preservation of exactness once the two Artin--Rees bounds are known. |
| `LinearMap.IsArtinReesBound.of_exact_of_congr_mod_pow` | Congruence modulo a high ideal power transfers an Artin--Rees bound across an exact comparison. |
| `Function.Exact.of_congr_mod_pow_and_artinRees` | Exactness follows directly from congruence plus the bound, the calculation-ready wrapper. |

Bounds and exactness are distinct properties.  Finite-generation hypotheses appear only where they
produce a bound; perturbation depth remains explicit.
