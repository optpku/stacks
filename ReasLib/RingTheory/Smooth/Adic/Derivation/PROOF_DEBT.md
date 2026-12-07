# Proof debt: derivations across adically formally smooth maps

## API design

| Declaration | API reason |
|---|---|
| `RingHom.exists_derivationExtension` | Uses an explicit ring homomorphism `f` as the generic owner, so the result is not tied to a chosen `Algebra A B` instance.  The adic ideal and formal-smoothness proof are map-specific inputs, while adic completeness is a canonical typeclass fact about `B`. |
| `RingHom.exists_derivationExtension_of_completeLocal` | Specializes the generic theorem to the maximal ideal of a Noetherian complete local target and the canonical algebra map, exactly matching Lemma 15.49.1. |

The extension derivation is existential because formal smoothness asserts existence, not a
canonical lift.  The pointwise compatibility equation is directly usable and avoids exporting a
chosen dual-number lift or square-zero projection.  The complete-local theorem retains the source
Noetherian, local, and local-homomorphism hypotheses rather than silently strengthening the generic
owner.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `RingHom.exists_derivationExtension` | `ReasLib/RingTheory/Smooth/Adic/Derivation.lean` | Encode `D` as a dual-number map, lift it by adic formal smoothness, and take the square-zero component as the target derivation. |
| `RingHom.exists_derivationExtension_of_completeLocal` | `ReasLib/RingTheory/Smooth/Adic/Derivation.lean` | Instantiate the generic theorem at `IsLocalRing.maximalIdeal B` and use complete-local adic completeness. |

