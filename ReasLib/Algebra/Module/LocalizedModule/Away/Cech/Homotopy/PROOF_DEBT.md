# Contractibility of extended Cech complexes: API design and proof debt

This leaf owns the unit-entry criterion and its homotopical consequences for
Stacks tag `0G6J`.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `LocalizedModule.Away.Cech.Alternating.familyMap.isSplitMono_of_isUnit_at` | States the reusable algebraic input at the canonical family-map level; a unit localization factor supplies a section. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.extended.isContractible_of_isUnit_at` | Promotes the split augmented conerve directly to Mathlib's canonical `Contractible` predicate. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.extended.homotopyEquivalent_zero_of_isUnit_at` | Exposes the textbook homotopy-equivalence conclusion without selecting a particular contracting equivalence as public data. | `:= sorry`. |
| `LocalizedModule.Away.Cech.Alternating.extended.homotopyEquivalent_zero_of_exists_isUnit` | Packages the common existential input `exists i, IsUnit (f i)` so callers need not destruct it repeatedly. | `:= sorry`. |

`Nonempty (HomotopyEquiv ...)` is intentional: the source asserts existence of
a contraction, not a distinguished homotopy equivalence. The split-mono and
contractibility statements remain atomic Prop APIs, so no witness is hidden in
a public definition.

## Exact proof-unit manifest

All declarations in
`ReasLib/Algebra/Module/LocalizedModule/Away/Cech/Homotopy.lean` are
proposition-valued and have bodies exactly `:= sorry`:

1. `LocalizedModule.Away.Cech.Alternating.familyMap.isSplitMono_of_isUnit_at`
2. `LocalizedModule.Away.Cech.Alternating.extended.isContractible_of_isUnit_at`
3. `LocalizedModule.Away.Cech.Alternating.extended.homotopyEquivalent_zero_of_isUnit_at`
4. `LocalizedModule.Away.Cech.Alternating.extended.homotopyEquivalent_zero_of_exists_isUnit`

