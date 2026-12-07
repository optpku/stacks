# Lemma 15.48.4 integration

The proof debt is owned by `ReasLib.RingTheory.Derivation.RegularAdjoinRoot`; the chapter now contains
only tagged checks and no `sorry`.

| Recalled API | Reason |
|---|---|
| `Derivation.isRegularRing_adjoinRoot_sub_C_of_isUnit` | Primitive form with the detecting derivation explicit and canonical `AdjoinRoot` as the hypersurface carrier. |
| `Derivation.isRegularRing_adjoinRoot_sub_C_of_exists` | Source-facing existential form that does not select a derivation. |

The reusable principal-quotient step remains in `Derivation.RegularQuotient`; this owner adds only
the polynomial specialization and the coefficientwise derivation computation.

