# Lemma 15.67.9 integration

This facade recalls homology-based Tor-amplitude assembly and owns no proof or truncation
isomorphism.

| Recalled API | Design reason |
|---|---|
| `HasTorAmplitudeIn.of_bounded_of_homology` | The typed source theorem consumes the literal intervals `[a-i,b-i]` on unshifted homology objects and returns one interval for the bounded derived object. |
| `HasFiniteTorDimension.of_bounded_of_homology` | The finiteness companion works when homology groups have potentially different finite intervals and no common endpoints are supplied. |
| `DerivedCategory.hasTorAmplitudeIn_single_iff` | The single-object shift formula is the atomic bridge converting module Tor bounds into derived interval bounds. |
| `HasTorAmplitudeIn.of_isGE_isLE_of_shiftedCohomology` | This finite-support assembly theorem takes t-structure bounds plus a common interval on the shifted-cohomology family. |
| `HasTorAmplitudeIn.of_bounded_of_shiftedCohomology` | The bounded-object specialization packages the same shifted-family criterion for the common input type used downstream. |
| `DerivedCategory.TruncGE.homologyIso` | The canonical truncation homology isomorphism is named data reused by the assembly proof rather than reconstructed in the chapter. |
