# API Rationale: Lemma 15.105.19

| Recalled API | Design reason |
|---|---|
| `typed product-of-valuation-rings HasWeakDimensionLE instance` | The source check specializes the more general Bezout-domain product result and imposes no finiteness on the index type. |
| `typed product-of-fraction-rings IsLocalization instance` | The localization submonoid is componentwise nonzerodivisors, exactly capturing denominators in an arbitrary product. |

Both conclusions are canonical instances because their structures are uniquely determined by the
factor data.  The second theorem keeps the chosen fraction rings explicit and avoids falsely treating
the product as a fraction field of a domain.
