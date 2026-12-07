# Proof Debt: Termwise Tor-Amplitude

| API | Design reason | Proof strategy |
|---|---|---|
| `DerivedCategory.HasTorAmplitudeIn.of_isZero` | Supplies the neutral vanishing case for induction and closure arguments. | Tensoring a zero object remains zero, hence has support in every interval. |
| `DerivedCategory.HasTorAmplitudeIn.of_bounded_of_termwise` | Converts concrete bounded termwise bounds into the invariant derived predicate without exposing a truncation construction. | Induct over the finite stupid-truncation range and apply triangle closure. |

Both declarations in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/Termwise.lean`
have body exactly `:= sorry`; both conclusions are propositions.
