# Lemma 15.15.6 API rationale

This file is a tagged recall of the rank-minor criteria owned by the reusable linear-map API; it
has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `LinearMap.RankMinorIdeal.injective_iff_fullRank_and_annihilator_eq_bot` | States the basic criterion at the weakest local-ring boundary: full exterior rank plus zero annihilator of the rank-minor ideal. |
| `LinearMap.RankMinorIdeal.injective_iff_fullRank_and_eq_top_or_exists_isRegular` | Gives the Noetherian regular-element alternative directly, avoiding an unnecessary detour through depth when a witness is needed. |
| `LinearMap.RankMinorIdeal.injective_iff_fullRank_and_one_le_depth` | Exposes the invariant depth formulation used by later commutative-algebra arguments. |
| `LinearMap.exteriorRank` | Names the canonical rank detected by exterior powers independently of any basis or matrix presentation. |
| `LinearMap.rankMinorIdeal` | Names the determinantal ideal attached to the map, giving all three criteria one stable ideal rather than rebuilding minors locally. |

The invariants are concrete definitions; the three equivalences are separate Prop views with
precisely different Noetherian requirements. The obsolete chapter-local coordinate bridge is not
part of this facade.
