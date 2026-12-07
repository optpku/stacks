# Proof Debt: Domains in Directed Ring Colimits

This leaf installs the canonical domain property of a directed ring colimit.
It stays independent of valuation-theoretic applications and depends only on
Mathlib's ring-colimit owner.

## API design

| Declaration | Role and design reason | Assumption boundary |
| --- | --- | --- |
| `Ring.DirectLimit.isDomain` | A directed colimit of domains has a canonical `IsDomain` proof, so the result is an instance rather than an explicit theorem argument at every use site. The carrier and transition maps remain Mathlib's existing `Ring.DirectLimit` data. | The index is nonempty and directed, every stage is a commutative domain, and `DirectedSystem A φ` records coherence. Injectivity of transition maps is not added as a separate parameter because the domain proof is owned at the directed-system level. |

The declaration introduces no new carrier, map, or chosen representative. Its
`sorryAx` is confined to the proof of the proposition-valued `IsDomain`
instance.

## Proof-unit manifest

The instance body below is statement-stage proof debt and is exactly `:= sorry`
in `ReasLib/RingTheory/DirectLimit/Domain.lean`.

1. `Ring.DirectLimit.isDomain`
