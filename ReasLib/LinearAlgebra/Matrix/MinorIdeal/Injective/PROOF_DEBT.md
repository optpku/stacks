# Rank-minor injectivity criteria: API design and proof debt

This leaf owns the source criterion and its two Noetherian companions for Lemma 15.15.6 (`00MX`).

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `LinearMap.RankMinorIdeal.injective_iff_fullRank_and_annihilator_eq_bot` | 5/5 | This is the non-Noetherian core: it uses the canonical `exteriorRank`, `rankMinorIdeal`, and ideal annihilator without exposing a chosen matrix or localization model. | `:= sorry` |
| `LinearMap.RankMinorIdeal.injective_iff_fullRank_and_one_le_depth` | 5/5 | Positive depth is the canonical Noetherian formulation and composes directly with the depth API. | `:= sorry` |
| `LinearMap.RankMinorIdeal.injective_iff_fullRank_and_eq_top_or_exists_isRegular` | 5/5 | This is the source-facing length-one reformulation, retaining the explicit regular element while sharing the same rank invariant. | `:= sorry` |

The map is between canonical finite coordinate modules, as in the source.  Locality is required by
the weakly-associated-prime and depth arguments; Noetherianity occurs only on the two depth/regular
element companions.  No basis, localized map, matrix witness, or regular element is selected as
public data.

## Exact proof-unit manifest

All three deferred declarations are in
`ReasLib/LinearAlgebra/Matrix/MinorIdeal/Injective.lean`, have bodies exactly `:= sorry`, and occur
in the table order.  Their immediate comments record the localization/Cramer core and the two
Noetherian rewrites.  Proof filling will need narrow private imports for the weak associated-prime,
closed-fiber, and `ReasLib.RingTheory.Depth.RegularSequence` APIs; these are proof dependencies,
not part of the public statement closure.

All three corresponding theorem bodies were complete in the original chapter file.  The rows are
migration debt created by moving that proof machinery behind the stable rank-minor interfaces.
