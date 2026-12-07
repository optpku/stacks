# Proof Debt: Idempotent Localizations

`Idempotent.lean` owns the map-level localization predicate and its reusable
surjective-kernel constructor.  All deferred declarations are Prop-valued.

| Proof unit | Required mathematical content |
|---|---|
| `RingHom.isIdempotentLocalization_iff` | Translate between `Submonoid.IsLocalizationMap` and `IsLocalization.Away` using the algebra structure induced by the ring map. |
| `RingHom.IsIdempotentLocalization.of_surjective` | Apply `IsLocalization.away_of_isIdempotentElem` to the map-induced algebra structure and translate back to the map-level predicate. |
| `IsIdempotentElem.moduleFinite_quotientOneSub` | Transport module finiteness from localization away from `e` to the canonical quotient by `1 - e`. |

