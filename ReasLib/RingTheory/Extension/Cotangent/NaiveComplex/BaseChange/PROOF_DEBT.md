# Naive cotangent base-change proof debt

The `0FUY`, `0FUZ`, `0FJU`, and `0FV1` statement owners separate canonical maps from their
mathematical properties.  The concrete declarations `scalarExtendedCochain`, `comparison`,
`truncGEComparison`, `selfComparison`, `selfTruncGEComparison`, `presentationComparison`,
`presentationTruncGEComparison`, `baseChangeSourceMap`, `baseChangeComparison`,
`baseChangeDegreeZeroComparison`, `naiveCotangentBaseChangeMap`,
`naiveCotangentBaseChangeH1Comparison`, `underivedBaseChangeObject`, `chainMap`, `cochainMap`,
`underivedComparison`, and `derivedComparison` contain no local `sorry`.

Their `#print axioms` output may still mention `sorryAx` inherited from imported additive-functor,
adjunction, or comparison coherence laws.  Every carrier, object assignment, and morphism formula
in this leaf is nevertheless explicit; no comparison map is selected by a new sorry-backed
witness.

The following theorem bodies are exactly `:= sorry`.

1. `Algebra.NaiveCotangent.DerivedBaseChange.targetIsGE`
2. `Algebra.NaiveCotangent.DerivedBaseChange.selfTargetIsGE`
3. `Algebra.NaiveCotangent.DerivedBaseChange.selfTruncGEComparison_isIso`
4. `Algebra.NaiveCotangent.DerivedBaseChange.presentationTargetIsGE`
5. `Algebra.NaiveCotangent.DerivedBaseChange.presentationTruncGEComparison_isIso`
6. `Algebra.H1Cotangent.baseChangeDegreeZeroComparison_bijective`
7. `Algebra.H1Cotangent.baseChangeComparison_surjective`
8. `Algebra.Presentation.naiveCotangentBaseChangeH1Comparison_surjective`
9. `Algebra.NaiveCotangent.Pushout.underivedComparison_isIso_of_flat`
10. `Algebra.NaiveCotangent.Pushout.derivedComparison_isIso_of_flat_of_hasTorAmplitudeIn`
11. `Algebra.H1Cotangent.baseChangeComparison_ker_finiteProjective`
