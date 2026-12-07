# API Rationale: Lemma 15.125.2

| Recalled API | Design reason |
|---|---|
| `ValuationRing.generalizedValuationRing_tfae` | The TFAE packages the standard equivalent definitions of a generalized valuation ring without privileging divisibility, ideal order, or module criteria. |
| `PreValuationRing.iff_dvd_total` | The project-level predicate is connected directly to total divisibility, the elementwise criterion used by later finite-presentation theorems. |

TFAE and direct iff serve different proof styles.  The canonical owner remains `PreValuationRing`;
the chapter introduces no competing generalized-valuation class.
