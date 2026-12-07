# Moret-Bailly p-adic tensor square: API design and proof debt

This leaf retains the explicit element in `ℤ_[p] ⊗[ℤ] ℤ_[p]` as concrete data and separates
its algebraic and henselian consequences into proposition-valued interfaces for tag `0FWU`.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `padicInteger_tensor_self_pIdeal_eq_span` | 4/5 | Identifies the ideal obtained by extending `maximalIdeal ℤ_[p]` with the principal ideal used by the source statement. This bridge prevents every henselian-pair argument from reopening `PadicInt.maximalIdeal_eq_span_p` and `Ideal.map_span`. | `:= sorry` |
| `padicInteger_tensor_self_moretBaillyIdempotent` | 5/5 | The source gives an explicit tensor formula, so the element is retained as deterministic data rather than hidden inside an existential. The unit `u` and `[Invertible (2 : ℤ_[p])]` are explicit inputs because they are exactly the data needed to form the expression. | complete data definition |
| `padicInteger_tensor_self_moretBaillyIdempotent_isIdempotent` | 5/5 | Separates the law of the explicit element from its computation. The equation `u ^ 2 = 1 + p` is an explicit proposition, not an instance, because it is selected evidence about `u`. | `:= sorry` |
| `padicInteger_tensor_self_moretBaillyIdempotent_ne_zero` | 4/5 | Nonvanishing is independently useful for ruling out the zero idempotent and should not require unpacking the final existential theorem. | `:= sorry` |
| `padicInteger_tensor_self_moretBaillyIdempotent_ne_one` | 4/5 | The complementary nontriviality fact is kept atomic so callers can use the explicit element without destructuring a conjunction. | `:= sorry` |
| `padicInteger_tensor_self_exists_nontrivial_idempotent_of_two_lt` | 5/5 | This is the ergonomic odd-prime consequence. It hides the auxiliary square-root and inverse-of-two construction while preserving the source's existential conclusion. | `:= sorry` |
| `padicInteger_tensor_self_not_isLocalRing` | 4/5 | Nonlocality is a reusable geometric/ring-theoretic consequence of the nontrivial idempotent, independent of the selected henselian ideal. | `:= sorry` |
| `padicInteger_tensor_self_not_henselianRing` | 5/5 | This is the source-facing first clause: it names the exact principal ideal in the tensor square and states failure of the henselian-pair structure directly. | `:= sorry` |

`p` is explicit and `[Fact p.Prime]` is structural evidence used throughout Mathlib's p-adic
integer API. The stronger inequality `2 < p` appears only on the existential odd-prime
corollary; it is deliberately absent from the explicit element and its conditional laws. No
global notation or local instance is introduced. The local notations `Aₚ`, `mₚ`, and `pAₚ` abbreviate
canonical types and ideals only inside the owner file.

The concrete element is built directly from tensor constructors, multiplication, subtraction,
the input unit, and `⅟(2 : ℤ_[p])`. Its `#print axioms` output has no `sorryAx`; all deferred
content is confined to proposition-valued declarations.

## Exact proof-unit manifest

All deferred declarations are in `ReasLib/RingTheory/Henselian/PadicTensorSquare.lean` and have
bodies exactly `:= sorry`.

1. `padicInteger_tensor_self_pIdeal_eq_span` -- rewrite the p-adic maximal ideal as `(p)` and
   commute `Ideal.map` with `Ideal.span`.
2. `padicInteger_tensor_self_moretBaillyIdempotent_isIdempotent` -- prove the tensor factor is an
   involution and calculate the square of `(1 - x) / 2`.
3. `padicInteger_tensor_self_moretBaillyIdempotent_ne_zero` -- distinguish the two tensor factors,
   for example after a suitable scalar extension.
4. `padicInteger_tensor_self_moretBaillyIdempotent_ne_one` -- apply the symmetric distinction to
   the complementary idempotent.
5. `padicInteger_tensor_self_exists_nontrivial_idempotent_of_two_lt` -- obtain invertibility of
   `2` and a p-adic unit `u` with `u ^ 2 = 1 + p`, then package the three atomic facts.
6. `padicInteger_tensor_self_not_isLocalRing` -- rule out locality using the nontrivial
   idempotent.
7. `padicInteger_tensor_self_not_henselianRing` -- identify the quotient by the extended maximal
   ideal as local and derive a contradiction to tensor-square nonlocality.
