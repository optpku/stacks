# API Rationale: Lemma 15.91.13

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.Tor.isZero_one_extension_principalPowerIdeal_of_glueingPair` | The statement is naturally a vanishing result for the first derived tensor functor, so `IsZero` in `ModuleCat` is the canonical categorical formulation rather than an elementwise Tor equality. |

The principal-power stage and glueing-pair evidence remain explicit mathematical inputs. No
projectivity, Noetherianity, or finiteness assumption is added because the ring-level glueing
condition already contains the required quotient compatibility.
