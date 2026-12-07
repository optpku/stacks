# Proof Debt: Japanese and Nagata Schemes

This leaf provides scheme-level forms of the ring-theoretic Japanese,
universally Japanese, and Nagata properties. It exposes neighborhood
statements as propositions and never selects a global affine cover.

## API design

| Declaration | Role and design reason | Proof/data status |
| --- | --- | --- |
| `Scheme.affineOpenSections_isDomain` | Supplies the domain structure on sections of a nonempty affine open in an integral scheme. The nonemptiness proof is explicit because the empty affine open need not have the intended domain behavior. | `:= sorry`. |
| `Scheme.affineOpenSectionsIsN2Ring` | Packages the `IsN2Ring` predicate using the locally induced domain instance, keeping this proof-dependent instance out of global search. | Transparent Prop abbreviation; no concrete data. |
| `Scheme.IsJapanese` | Preserves the source definition: every point has a nonempty affine `N-2` neighborhood. This cannot be replaced blindly by the neutral local-ring-property owner because the domain instance depends on integral-scheme nonemptiness. | Transparent Prop abbreviation tagged `033S`. |
| `Scheme.exists_affineOpen_isN2Ring` | Gives the forward neighborhood eliminator used by proofs without forcing them to unfold `IsJapanese`. | `:= sorry`; the existential neighborhood is genuine source content. |
| `Scheme.isJapanese_iff` | Supplies the symmetric unfolding rule for rewriting and constructors. | `:= sorry`. |
| `Scheme.UniversallyJapanese` | Uses `Scheme.HasRingPropertyLocally` because `UniversallyJapaneseRing` is a neutral affine-local ring property. | Transparent Prop abbreviation tagged `033S`. |
| `Scheme.exists_affineOpen_universallyJapaneseRing` | Exposes a pointwise affine neighborhood from the locally owned property. | `:= sorry`; no neighborhood is chosen globally. |
| `Scheme.universallyJapanese_iff` | Makes the pointwise affine-neighborhood characterization available as an `iff`. | `:= sorry`. |
| `Scheme.Nagata` | Uses the same neutral local owner for `NagataRing`, avoiding a parallel scheme structure or bundled cover. | Transparent Prop abbreviation tagged `033S`. |
| `Scheme.exists_affineOpen_nagataRing` | Provides the direct pointwise elimination theorem for Nagata schemes. | `:= sorry`. |
| `Scheme.nagata_iff` | Exposes the full affine-neighborhood characterization for construction and rewriting. | `:= sorry`. |

The existential neighborhood theorems and the `_iff` theorems are both kept:
the former are ergonomic eliminators, while the latter support constructors
and bidirectional rewriting. None of them publishes a chosen cover.

## Proof-unit manifest

The following theorem bodies are exactly `:= sorry` in
`ReasLib/AlgebraicGeometry/Scheme/Normal/Nagata/Basic.lean`.

1. `Scheme.affineOpenSections_isDomain`
2. `Scheme.exists_affineOpen_isN2Ring`
3. `Scheme.isJapanese_iff`
4. `Scheme.exists_affineOpen_universallyJapaneseRing`
5. `Scheme.universallyJapanese_iff`
6. `Scheme.exists_affineOpen_nagataRing`
7. `Scheme.nagata_iff`

The four predicate abbreviations are transparent Prop owners and are not
theorem-level placeholders.
