# API Rationale: Lemma 15.81.9

| Recalled API | Design reason |
|---|---|
| `Module.finitePresentationRelativeTo_of_shortExact` | Extension closure when the left and right modules are relatively finitely presented. |
| `Module.finitePresentationRelativeTo_quotient_of_shortExact` | Quotient criterion requiring only finiteness of the kernel source and relative finite presentation of the middle term. |

The owner keeps injectivity, surjectivity, and exactness as explicit linear-map hypotheses and exposes
the two mathematically distinct closure directions separately.
