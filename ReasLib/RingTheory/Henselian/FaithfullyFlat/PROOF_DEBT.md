# Proof debt: faithful flatness of Henselizations

This leaf records structural faithful-flatness facts for the existing
`IsHenselizationOf` and `IsStrictHenselizationOf` predicates.  The module and
ring-map views are both public because downstream arguments alternate between
tensor/module APIs and map-level faithful-flatness APIs.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `IsHenselizationOf.moduleFaithfullyFlat` | Canonical module instance, so tensor and descent lemmas can find faithful flatness automatically once the henselization predicate is present. | `:= sorry` Prop instance |
| `IsHenselizationOf.faithfullyFlat` | Ring-hom view of the same fact; exposing it avoids repeated coercion from the module instance in map-level statements. | `:= sorry` |
| `IsStrictHenselizationOf.moduleFaithfullyFlat` | Strict-henselization module instance, kept separate to preserve the stronger source predicate and its normal typeclass behavior. | `:= sorry` Prop instance |
| `IsStrictHenselizationOf.faithfullyFlat` | Ring-hom companion for strict henselizations, matching the ordinary henselization API. | `:= sorry` |

The local `#synth` checks are smoke tests rather than additional API.  No
`letI` or local instance is needed: these are canonical facts attached to the
source predicates.

## Proof-unit manifest

1. `IsHenselizationOf.moduleFaithfullyFlat` --
   `ReasLib/RingTheory/Henselian/FaithfullyFlat.lean`.
2. `IsHenselizationOf.faithfullyFlat` -- same file.
3. `IsStrictHenselizationOf.moduleFaithfullyFlat` -- same file.
4. `IsStrictHenselizationOf.faithfullyFlat` -- same file.
