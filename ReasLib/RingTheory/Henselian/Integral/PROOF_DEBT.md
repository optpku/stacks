# Proof debt: integral extensions of henselian local rings

The map-level declarations in this leaf are the canonical core.  Algebra-map
specializations are supplied separately because a target can carry more than
one algebra structure; making them global instances would create ambiguous
search paths.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `RingHom.IsIntegral.henselianLocalRing` | Map-level transfer of henselian locality to an integral domain target.  The explicit `hf` keeps the theorem reusable for arbitrary ring homomorphisms. | `:= sorry` |
| `RingHom.IsIntegral.isLocalHom_of_henselian` | Locality companion for the same map, needed by localization and residue-field APIs without reconstructing the henselian conclusion. | `:= sorry` |
| `RingHom.IsIntegral.strictHenselianLocalRing` | Strict-henselian map-level transfer, retaining the stronger source predicate rather than hiding it behind an ordinary henselian wrapper. | `:= sorry` |
| `HenselianLocalRing.of_isIntegral` | Algebraic convenience view of the map-level theorem for common `[Algebra.IsIntegral R S]` use sites. | `:= sorry` |
| `HenselianLocalRing.isLocalHom_of_isIntegral` | Algebra-map locality companion; named explicitly so the base algebra structure remains visible. | `:= sorry` |
| `StrictHenselianLocalRing.of_isIntegral` | Strict-henselian algebra specialization, matching the ordinary namespace API. | `:= sorry` |

`IsDomain S` is retained on every theorem because the source results concern
integral extensions into a domain; it is not replaced by a stronger global
field assumption.

## Proof-unit manifest

1. `RingHom.IsIntegral.henselianLocalRing` --
   `ReasLib/RingTheory/Henselian/Integral.lean`.
2. `RingHom.IsIntegral.isLocalHom_of_henselian` -- same file.
3. `RingHom.IsIntegral.strictHenselianLocalRing` -- same file.
4. `HenselianLocalRing.of_isIntegral` -- same file.
5. `HenselianLocalRing.isLocalHom_of_isIntegral` -- same file.
6. `StrictHenselianLocalRing.of_isIntegral` -- same file.

These declarations refactor completed proofs from the historical chapter
implementation into map-level owners and algebra-map companions.  All six
outputs are propositions or Prop-valued class structures; no carrier or map is
chosen by a placeholder.
