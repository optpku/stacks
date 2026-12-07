# API Rationale: Remark 15.113.11

| Recalled API | Design reason |
|---|---|
| `integralClosure.Tame.tameInertiaCard_dvd_ramificationIdx` | The tame cardinal divides the ramification index, providing the basic arithmetic relation without selecting a quotient factor. |
| `integralClosure.Tame.ramificationIdxIn_eq_tameScale_mul_tameCard` | The factorization names the remaining wild scale and makes the tame/wild decomposition of ramification explicit. |
| `integralClosure.Tame.tameScale_spec` | The specification theorem characterizes the scale independently of its implementation as a natural-number quotient. |
| `integralClosure.Tame.rootsOfUnity_eq_tameCard` | The roots-of-unity order is identified with tame inertia cardinality, connecting residue-field and group-theoretic invariants. |
| `integralClosure.Tame.scaledCharacter` | The scaled character is named homomorphism data because it absorbs the wild ramification factor needed for tower compatibility. |
| `integralClosure.Tame.scaledCharacter_coe_apply` | The coercion formula explains the scaled character on inertia elements without exposing its bundled construction. |
| `integralClosure.Tame.scaledQuotientMap` | Factoring the scaled character through tame inertia gives the canonical quotient-level map. |
| `integralClosure.Tame.scaledQuotientMap_mk` | The representative rule supports concrete evaluation and simplification on quotient classes. |
| `integralClosure.Tame.scaledQuotientMap_bijective` | Bijectivity is the classification statement for the scaled target and supplies an inverse without noncanonical choices. |
| `integralClosure.Tame.scaledCharacter_ker` | The kernel theorem confirms that scaling does not change the wild-inertia kernel. |
| `integralClosure.Tame.scaledCharacter_surjective` | Surjectivity isolates the target-coverage property used in cardinality computations. |
| `integralClosure.Tame.scaledCharacter_conj_compatible` | Conjugation compatibility makes the scaled construction equivariant under change of the prime above the base. |
| `integralClosure.Tower.Tame.scaledCharacter_naturality` | Homomorphism-level naturality is the central tower law and composes directly with the named tower maps. |
| `integralClosure.Tower.Tame.scaledCharacter_naturality_apply` | The pointwise naturality rule avoids repeated extensionality and coercion normalization in calculations. |

The scaled interface separates natural-number invariants, character maps, quotient maps, and their
laws.  This is intentional: arithmetic proofs use the scale specification, representation proofs
use kernels and equivariance, and tower proofs use the named transported maps.  Characteristic-zero
and positive-characteristic specifications remain separate to keep their assumptions minimal.
