# Proposition 15.52.3 integration

All five clauses recall canonical owners and introduce no local proof debt.

| Recalled API | Design reason |
|---|---|
| `inferInstance : IsExcellentRing K` | Excellence of a field is canonical target-only structure, so it is inferred as an instance. |
| `inferInstance : IsExcellentRing R` | Complete Noetherian local rings canonically satisfy excellence; inference avoids a chapter-local adapter. |
| `inferInstance : IsExcellentRing ℤ` | This deliberately tests composition of the characteristic-zero Dedekind instance with the existing integer-ring structure instead of adding an integer-specific theorem. |
| `IsExcellentRing.dedekindOfFractionRingCharZero` | The generic Dedekind theorem owns exactly the arithmetic hypothesis used by clause (4). |
| `IsExcellentRing.of_finiteType` | The finite-type theorem keeps its base explicit because the target algebra does not determine a unique source ring. |
