# API integration rationale: Lemma 10.21.5

This item is kept source-facing because its three clauses transport existing
Mathlib owners into the exact principal-ideal and complementary-idempotent
presentation used by the text.  Creating parallel ReasLib declarations would
duplicate the canonical mathematics.

| Source API | Canonical owner and design reason |
|---|---|
| `exists_idempotent_generator_of_fg_of_sq` | `Ideal.isIdempotentElem_iff_of_fg` owns the finitely generated idempotent-ideal criterion.  The chapter statement retains the explicit generator `e` and equality `I = R ∙ e` required by the source. |
| `quotient_isLocalization_Away_one_sub_of_idempotent_generator` | `IsLocalization.Away.quotient_of_isIdempotentElem` owns the quotient/localization construction.  The chapter bridge transports it across the source equality for `I`. |
| `zeroLocus_eq_basicOpen_one_sub_of_idempotent_generator` | `PrimeSpectrum.zeroLocus_eq_basicOpen_of_isIdempotentElem` owns the topological identity.  The chapter bridge preserves the source's ideal-valued zero locus. |

No local instance or notation is needed.  The principal ideal is an explicit
input equality rather than an inferred structure because its generator is
mathematical data and is not canonical.

## Proof-unit manifest

| Proof unit | File |
|---|---|
| `exists_idempotent_generator_of_fg_of_sq` | `stacks_project/Chap10/Lemma_10_21_5.lean` |
| `quotient_isLocalization_Away_one_sub_of_idempotent_generator` | `stacks_project/Chap10/Lemma_10_21_5.lean` |
| `zeroLocus_eq_basicOpen_one_sub_of_idempotent_generator` | `stacks_project/Chap10/Lemma_10_21_5.lean` |

All three obligations are Prop-valued statement-stage placeholders; no data
definition in this item depends on `sorryAx`.
