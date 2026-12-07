# Proof debt: complete local rings are henselian

This is a narrow specialization leaf.  Mathlib owns the general adic
completeness criterion; the project owner only installs the canonical local
ring instance for `IsCompleteLocalRing`.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `IsCompleteLocalRing.henselianLocalRing` | Canonical typeclass instance for the maximal-ideal henselian pair.  An instance is appropriate because the local ideal and completion structure are determined by `R`; no extra proof-local pin is needed downstream. | `:= sorry` Prop instance |

The theorem deliberately has no separate ideal argument: `maximalIdeal R` is
the defining ideal of the complete-local owner.

## Proof-unit manifest

1. `IsCompleteLocalRing.henselianLocalRing` --
   `ReasLib/RingTheory/Completion/Henselian.lean`.
