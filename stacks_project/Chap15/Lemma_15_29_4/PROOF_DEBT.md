# Lemma 15.29.4 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `LocalizedModule.Away.Cech.Alternating.extended.homotopyEquivalent_zero_of_isUnit_at` | Matches the source conclusion for a specified unit entry. |
| `LocalizedModule.Away.Cech.Alternating.familyMap.isSplitMono_of_isUnit_at` | Exposes the algebraic split-mono input independently of homotopy packaging. |
| `LocalizedModule.Away.Cech.Alternating.extended.isContractible_of_isUnit_at` | Uses the canonical contractibility predicate for clients that do not need a homotopy equivalence object. |
| `LocalizedModule.Away.Cech.Alternating.extended.homotopyEquivalent_zero_of_exists_isUnit` | Supplies the common existential-unit convenience statement. |

The equivalences remain under `Nonempty` because the source provides existence,
not a distinguished contraction. No arbitrary homotopy data is exported.

