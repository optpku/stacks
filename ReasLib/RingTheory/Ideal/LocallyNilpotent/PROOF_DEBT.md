# Proof debt: locally nilpotent ideals and idempotents

This leaf owns the reusable API for lifting idempotents across maps with locally nilpotent kernel.
All deferred declarations are proposition-valued; no idempotent lift is chosen as public data.

## API design rationale

- `RingHom` is the map-first namespace because the kernel condition belongs to a homomorphism, not
  to a particular quotient presentation.  The source is only required to be a `CommRing`; the
  target stays a `Ring`, matching Mathlib's root lifting theorem and avoiding an unnecessary
  commutativity assumption.
- `Ideal.IsLocallyNilpotent` is kept as the hypothesis instead of strengthening it to ideal
  nilpotence or adding Noetherian assumptions.  Its elementwise characterization is exactly what
  the Mathlib theorem consumes.
- The unique-lift, injective, surjective, and bijective statements are separate APIs so a caller
  can use the needed half without destructing a bundled `Function.Bijective` proof.  The quotient
  results live under `Ideal.IsLocallyNilpotent` and are thin specializations of the map layer.
- Lifts are expressed by `∃!` and bijectivity rather than a public `Classical.choose` definition:
  there is no canonical lift, and downstream proofs should depend on its specification and
  uniqueness instead of an implementation choice.

| Declaration | Deferred argument |
| --- | --- |
| `RingHom.existsUnique_idempotent_lift_of_ker_isLocallyNilpotent` | Convert `Ideal.IsLocallyNilpotent` with `Ideal.isLocallyNilpotent_iff`, then apply mathlib's `existsUnique_isIdempotentElem_eq_of_ker_isNilpotent`. |
| `RingHom.idempotentMap_injective_of_ker_isLocallyNilpotent` | Apply uniqueness of the preceding lift theorem to two idempotents with the same image. |
| `RingHom.idempotentMap_surjective_of_surjective_of_ker_isLocallyNilpotent` | Put the target idempotent in the range using surjectivity, then use the existence part of the lift theorem. |
| `RingHom.idempotentMap_bijective_of_surjective_of_ker_isLocallyNilpotent` | Combine the preceding injectivity and surjectivity theorems. |
| `Ideal.IsLocallyNilpotent.quotient_idempotentMap_bijective` | Specialize the map-level bijection to `Ideal.Quotient.mk I`, using quotient surjectivity and its kernel description. |
| `Ideal.IsLocallyNilpotent.existsUnique_idempotent_lift_quotient` | Unpack the quotient idempotent-map bijection, or specialize the map-level unique-lift theorem. |
