# API Rationale: Lemma 15.84.5

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IsPerfectOver.tensorBaseChange_of_finitePresentation` | Source-faithful tensor-product base-change theorem retaining the section's finite-presentation hypothesis. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.tensorBaseChange` | Canonical tensor-product base-change theorem at the weaker flatness boundary. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.baseChange` | Pushout-form API for a target algebra presented independently of a literal tensor product. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.baseChangeOfIso` | Comparison-isomorphism form covering Tor-independent or externally identified base-change squares. |
| `CategoryTheory.DerivedCategory.HasTorAmplitudeIn.extension` | Fine-grained interval-valued Tor-amplitude preservation used by the perfectness owner. |
| `CategoryTheory.DerivedCategory.HasFiniteTorDimension.extension` | Existential finite-Tor-dimension corollary for callers that do not need explicit bounds. |

The four perfectness views share the same scalar-extension construction.  Property-level amplitude
APIs stay public so downstream arguments can reuse the proof without assuming pseudo-coherence.
