# Proposition 15.48.7 integration

This proposition is a recall facade for canonical J-2 instances and transfer theorems. It contains
no chapter-local proof debt.

## API reasons

| Recalled API | Design reason |
|---|---|
| `inferInstance : IsJ2Ring K` | J-2 for a field is canonical and universe-polymorphic, so instance inference is preferable to a field-specific theorem argument. |
| `inferInstance : IsJ2Ring R` | A Noetherian complete local ring has canonical J-2 structure; inference keeps the standard structural hypotheses as the only public inputs. |
| `inferInstance : IsJ2Ring ℤ` | The integer instance is obtained through the generic characteristic-zero Dedekind route, avoiding an integer-only duplicate API. |
| `IsJ2Ring.of_localRing_dimensionOne` | The local dimension-one bridge retains the source equality hypothesis explicitly because dimension evidence is theorem data, not canonical typeclass structure. |
| `IsJ2Ring.of_nagataRing_dimensionOne` | This companion isolates the Nagata-ring route and lets nonlocal consumers reuse the dimension-one argument without rebuilding localization facts. |
| `IsJ2Ring.dedekindOfFractionRingCharZero` | The full Dedekind-domain statement is the reusable owner; the fraction-field characteristic assumption is kept explicit at its weakest natural boundary. |
| `IsJ2Ring.of_finiteType` | Stability under finite-type extension belongs to the J-2 namespace and consumes the canonical base instance, leaving essentially-finite-type variants to the same owner family. |
