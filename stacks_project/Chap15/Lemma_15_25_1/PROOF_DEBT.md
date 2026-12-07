# Lemma 15.25.1 API rationale

This entry is a tagged recall and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `PrimeLocalization.DetectsEquality` | Names the finite prime-localization detection hypothesis without choosing a family in chapter data. |
| `Module.FinitePresentation.ofFlatPrimeLocalizations` | Reusable polynomial-module descent theorem with explicit detection and local finite-presentation inputs. |

The owner keeps `n` explicit and uses `Fin n` as the canonical finite variable
type.  It assumes only `R`-flatness of `M`, not flatness over the polynomial
ring.
