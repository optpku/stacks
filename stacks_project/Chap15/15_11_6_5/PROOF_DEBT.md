# 15.11.6.5 API rationale

This facade deletes four local quotient abbreviations and directly recalls the canonical owner.

| Recalled API | Design reason |
|---|---|
| `AlgEquiv.prodQuotientOfIsIdempotentElem` | An algebra equivalence is the correct data owner for decomposition by an idempotent and its complement; specializing it to the quotient algebra preserves canonical projection formulas without a parallel chapter wrapper. |
