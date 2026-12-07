# Proof debt: Artinian characterizations

The owner is stated for semirings, matching Mathlib's canonical predicate; the
Chapter 10 facade uses its commutative-ring specialization.  Both proof units
are proposition-valued and introduce no data or instance.

## API design rationale

`IsArtinianRing` is already Mathlib's predicate, so the owner is a rewrite-ready
iff rather than a parallel chain-condition structure.  The chain is represented
as `ℕ →o (Ideal R)ᵒᵈ`: monotonicity in the order dual is the canonical encoding
of a descending ideal chain, keeps the statement semiring-general, and avoids
forcing callers to rebuild an indexed family plus an antitone proof.  The
instance-based readout is separate so ordinary downstream goals can use
`antitone_chain_condition` without carrying the iff around.

| Proof unit | Required mathematical content |
|---|---|
| `IsArtinianRing.iff_ideal_antitone_chain_condition` | Specialize Mathlib's `monotone_stabilizes_iff_artinian` to the self-module `R`, unfold `IsArtinianRing`, and identify ideal order with the opposite order used by `ℕ →o (Ideal R)ᵒᵈ`. |
| `IsArtinianRing.antitone_chain_condition` | Apply the forward direction of the preceding characterization to an ambient `IsArtinianRing R` instance. |
