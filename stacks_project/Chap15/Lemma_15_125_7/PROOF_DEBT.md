# API Rationale: Lemma 15.125.7

| Recalled API | Design reason |
|---|---|
| `IsBezout.localization` | The Bezout property is stable under localization, stated at the standard ring-class level. |
| `IsBezout.localizationAtPrime_valuationRing` | A prime localization of a Bezout domain is canonically a valuation ring. |
| `ValuationRing.iff_local_bezout_domain` | The local Bezout-domain criterion characterizes valuation rings and provides the converse structural bridge. |

General localization stability, the prime-local consequence, and the local characterization are
distinct reusable facts.  They use canonical localization structures and require no selected
divisibility witnesses.
