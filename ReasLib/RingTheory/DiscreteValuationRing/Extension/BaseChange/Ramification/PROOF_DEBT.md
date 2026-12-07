# Proof debt: ramification on DVR base-change branches

This leaf keeps raw tensor branches and reduced tensor branches as separate views of the same
canonical maximal factor.  The bridge is by the existing tensor-to-reduction equivalence; no field
factor enumeration is selected.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `DVR.Field.BaseChange.RawBranch.isScalarTower` | Coherence law for the explicit `B`- and `L`-algebra maps on the raw quotient field. | `:= sorry` proposition |
| `DVR.Field.BaseChange.IsUnramified.rawBranch` | Source-facing unramifiedness of every maximal raw tensor branch. | `:= sorry` proposition |
| `DVR.Field.BaseChange.IsTamelyRamified.rawBranch` | Source-facing tame ramification of every maximal raw tensor branch. | `:= sorry` proposition |
| `DVR.Field.BaseChange.IsUnramified.branch` | Canonical reduced-tensor branch view for normalization consumers. | `:= sorry` proposition |
| `DVR.Field.BaseChange.IsTamelyRamified.branch` | Tame analogue on the canonical reduced-tensor branch. | `:= sorry` proposition |

## Proof-unit manifest

| Declaration | Owner file |
| --- | --- |
| `DVR.Field.BaseChange.RawBranch.isScalarTower` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/BaseChange/Ramification.lean` |
| `DVR.Field.BaseChange.IsUnramified.rawBranch` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/BaseChange/Ramification.lean` |
| `DVR.Field.BaseChange.IsTamelyRamified.rawBranch` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/BaseChange/Ramification.lean` |
| `DVR.Field.BaseChange.IsUnramified.branch` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/BaseChange/Ramification.lean` |
| `DVR.Field.BaseChange.IsTamelyRamified.branch` | `ReasLib/RingTheory/DiscreteValuationRing/Extension/BaseChange/Ramification.lean` |

## Data audit

`RawBranch.ring` is the explicit ideal quotient.  Its field structure is
`Ideal.Quotient.field`; `fractionAlgebra` and `baseAlgebra` are explicit `RingHom.toAlgebra`
constructions from the quotient map.  Their only deferred data-adjacent obligation is the
proposition-valued scalar-tower coherence law.  No carrier, field operation, algebra map, or branch
selection is supplied by `sorry`.
