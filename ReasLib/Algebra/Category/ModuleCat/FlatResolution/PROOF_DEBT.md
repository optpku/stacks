# Proof Debt: Finite Flat Resolutions

`HasFiniteFlatResolutionLengthLE` is an explicit recursive proposition.  Its finite family,
differentials, augmentation, exactness conditions, and endpoint conditions are all present in
the definition; no non-Prop datum is supplied by `sorry`.  The owner-level `#print axioms`
audit reports only the expected foundational axioms for the recursive proposition and no
`sorryAx`.

## API design

The recursive `HasFiniteFlatResolutionLengthLE` predicate is the concrete resolution-side owner;
the Tor-dimension predicate remains the invariant-side owner. Their equivalence is public because
construction arguments and abstract Tor arguments naturally start on opposite sides. The two
directional companions support theorem chaining, while the length-zero theorem exposes the sharp
identification with flatness.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `FlatResolution` | `hasFiniteFlatResolutionLengthLE_zero_iff` | Unfold the length-zero branch of the recursive predicate. |
| `FlatResolution` | `hasTorDimensionLE_iff_hasFiniteFlatResolutionLengthLE` | Pass between a Tor-dimension bound and a finite flat resolution using a finite-interval flat representative and the flat cutoff-cokernel criterion. |
| `FlatResolution` | `HasTorDimensionLE.hasFiniteFlatResolutionLengthLE` | Apply the forward implication of the main equivalence. |
| `FlatResolution` | `HasFiniteFlatResolutionLengthLE.hasTorDimensionLE` | Apply the reverse implication of the main equivalence. |
| `FlatResolution` | `hasTorDimensionLE_zero_iff_flat` | Compose the main equivalence at zero with the recursive zero branch. |

## Proof-unit manifest

The five theorem declarations in `ReasLib/Algebra/Category/ModuleCat/FlatResolution.lean`
have body exactly `:= sorry`; the recursive predicate is an explicit `def`.
