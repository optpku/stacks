# Lemma 15.65.8 integration

This facade recalls biproduct summand closure and the underlying retract instances; it has no local
instance or proof debt.

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.isMPseudoCoherent_left_of_biprod` | The left-summand fixed-cutoff corollary gives the exact source orientation without rebuilding a retract diagram. |
| `DerivedCategory.isMPseudoCoherent_right_of_biprod` | The right-summand fixed-cutoff theorem is separate because biproduct symmetry is not definitional at the object-property level. |
| `DerivedCategory.isPseudoCoherent_left_of_biprod` | The all-cutoff left corollary avoids forcing consumers to instantiate the fixed-cutoff theorem for every integer. |
| `DerivedCategory.isPseudoCoherent_right_of_biprod` | The corresponding right corollary directly serves the second source clause. |
| `DerivedCategory.isMPseudoCoherent_isStableUnderRetracts` | The canonical fixed-cutoff retract instance is the generic root from which biproduct summand closure follows. |
| `DerivedCategory.isPseudoCoherent_isStableUnderRetracts` | The all-cutoff retract instance exposes the structural closure property to generic categorical consumers. |
