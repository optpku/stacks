# Proposition 15.50.12 integration

The five clauses are canonical recalls and introduce no local proof debt.

| Recalled API | Design reason |
|---|---|
| `inferInstance : IsGRing K` | Every field canonically has the G-ring property, so the universe-polymorphic result should be consumed through instance inference. |
| `inferInstance : IsGRing R` | A Noetherian complete local ring has canonical G-ring structure; inference avoids reconstructing the same local instance in each consumer. |
| `inferInstance : IsGRing ℤ` | This checks composition of the generic characteristic-zero Dedekind instance with existing integer-ring structure instead of adding an integer-specific theorem. |
| `IsGRing.dedekindOfFractionRingCharZero` | The generic Dedekind theorem owns exactly the arithmetic fraction-field hypothesis needed by the source clause and remains useful beyond integers. |
| `IsGRing.of_finiteType` | The base and finite-type algebra remain explicit because the target alone cannot identify them; the theorem is the standard transfer view over a canonical base G-ring instance. |
