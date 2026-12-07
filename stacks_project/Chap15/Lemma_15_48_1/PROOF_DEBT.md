# Lemma 15.48.1 integration

The chapter is a recall facade for `ReasLib.RingTheory.Derivation.Extension` and has no local proof
debt.

## API reasons

| Recalled API | Reason |
|---|---|
| `Derivation.Extension.existsUnique_adicCompletion` | Uses `ExistsUnique` instead of choosing a completion derivation from deferred proof data. |
| `Derivation.Extension.existsUnique_localization` | Works with any canonical localization model through `[IsLocalization S A]`. |
| `Derivation.Extension.exists_pow_smul_of_finiteType_awayIso` | Keeps the genuine source outputs, the clearing exponent and extended derivation, existential. |

All quotient-stage and Cauchy-sequence constructions from the former chapter proof remain private
proof strategy rather than public API.

