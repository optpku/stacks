# API Rationale: Lemma 15.86.3

| Recalled API | Design reason |
|---|---|
| `Algebra.NaiveCotangent.Pushout.chainMap` | Lowest-level pushout comparison on the concrete chain model. |
| `Algebra.NaiveCotangent.Pushout.cochainMap` | Cochain-complex packaging of the same explicit comparison. |
| `Algebra.NaiveCotangent.Pushout.underivedComparison` | Canonical underived-category comparison for ordinary homology arguments. |
| `Algebra.NaiveCotangent.Pushout.derivedComparison` | Derived-category image used by Tor-amplitude arguments. |
| `Algebra.NaiveCotangent.Pushout.underivedComparison_isIso_of_flat` | Flatness criterion for invertibility of the named underived map. |
| `Algebra.NaiveCotangent.Pushout.derivedComparison_isIso_of_flat_of_hasTorAmplitudeIn` | Derived invertibility criterion exposing the additional Tor-amplitude requirement. |

The four data layers make computation and categorical transport explicit.  The two `IsIso` results
state exactly where flatness alone suffices and where Tor amplitude is additionally required.
