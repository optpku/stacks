# Proof Debt: Flat Representatives and Tor-Amplitude

The representative predicates are explicit existential properties owned by the generic monoidal
derived-category leaves.  This module contributes only proposition-valued equivalences and their
directional companions; no complex, isomorphism, or truncation map is selected by a `sorry`.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `TorAmplitude/FlatRepresentative` | `hasTorAmplitudeIn_iff_hasFlatRepresentativeIn` | Starting from finite Tor-amplitude, choose a bounded-above termwise-flat resolution and truncate it to `[a, b]`, using `FlatCokernel.ofTorAmplitudeIn_cokernel` at the lower cutoff.  Conversely, use bounded termwise-flatness to compute each derived tensor and read its support from the representative. |
| `TorAmplitude/FlatRepresentative` | `HasTorAmplitudeIn.hasFlatRepresentativeIn` | Project the forward implication of `hasTorAmplitudeIn_iff_hasFlatRepresentativeIn`. |
| `TorAmplitude/FlatRepresentative` | `HasFlatRepresentativeIn.hasTorAmplitudeIn` | Project the reverse implication of `hasTorAmplitudeIn_iff_hasFlatRepresentativeIn`. |
| `TorAmplitude/FlatRepresentative` | `hasTorAmplitudeGE_iff_hasFlatRepresentativeGE` | Starting from lower Tor-amplitude, choose a termwise-flat K-flat representative and smart-truncate it below `a`, using flatness of the cutoff cokernel.  Conversely, compute derived tensor with the K-flat representative and use its strict lower support bound. |
| `TorAmplitude/FlatRepresentative` | `HasTorAmplitudeGE.hasFlatRepresentativeGE` | Project the forward implication of `hasTorAmplitudeGE_iff_hasFlatRepresentativeGE`. |
| `TorAmplitude/FlatRepresentative` | `HasFlatRepresentativeGE.hasTorAmplitudeGE` | Project the reverse implication of `hasTorAmplitudeGE_iff_hasFlatRepresentativeGE`. |

The equivalences are the canonical roots because they record both mathematical directions. The
four directional companions exist for ergonomic theorem chaining and avoid repeated `.mp`/`.mpr`
at consumers.

## Data audit

`HasFlatRepresentativeIn` and `HasFlatRepresentativeGE` unfold to explicit existential data whose
complexes, derived-category isomorphisms, support conditions, K-flatness, and termwise flatness are
all visible in their types.  This leaf does not define a choice-based representative datum.

## Proof-unit manifest

All six declarations in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/FlatRepresentative.lean`
have body exactly `:= sorry`.
