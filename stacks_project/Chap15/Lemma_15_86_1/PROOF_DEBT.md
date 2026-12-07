# API Rationale: Lemma 15.86.1

| Recalled API | Design reason |
|---|---|
| `Algebra.NaiveCotangent.DerivedBaseChange.selfTargetIsGE` | Concentration statement for the canonical self-presentation target, separated from comparison-map data. |
| `Algebra.NaiveCotangent.DerivedBaseChange.selfComparison` | Explicit derived-to-underived base-change comparison for the self-presentation. |
| `Algebra.NaiveCotangent.DerivedBaseChange.selfTruncGEComparison` | Explicit comparison after applying the source truncation. |
| `Algebra.NaiveCotangent.DerivedBaseChange.selfTruncGEComparison_isIso` | Invertibility proposition for the already named truncated comparison. |
| `Algebra.NaiveCotangent.DerivedBaseChange.presentationTargetIsGE` | Presentation-relative concentration statement retaining the chosen presentation explicitly. |
| `Algebra.NaiveCotangent.DerivedBaseChange.presentationComparison` | Explicit base-change map for an arbitrary chosen presentation. |
| `Algebra.NaiveCotangent.DerivedBaseChange.presentationTruncGEComparison` | Presentation-level truncated comparison map. |
| `Algebra.NaiveCotangent.DerivedBaseChange.presentationTruncGEComparison_isIso` | Invertibility proposition for that canonical map. |

The self-presentation and chosen-presentation layers are both useful.  Every comparison is concrete
data defined before its `IsIso` theorem, so no morphism is selected from an existence proof.
