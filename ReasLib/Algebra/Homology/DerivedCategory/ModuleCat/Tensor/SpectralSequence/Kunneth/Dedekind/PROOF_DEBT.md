# Proof Debt: The Kunneth sequence over a Dedekind domain

This leaf owns the three Dedekind-domain consequences of the Kunneth spectral sequence for tag
`0H80`.

## API design reasons

| Owner API | Design reason |
|---|---|
| `Kunneth.torIsZeroAboveOne` | Isolates the global-dimension-one Tor vanishing fact in the exact `Tor.IsZeroAbove` form consumed by spectral-sequence arguments. |
| `Kunneth.degeneratesAtTwo` | Takes an explicit Kunneth predicate proof for an explicit spectral sequence, rather than installing degeneration as an instance. |
| `Kunneth.existsShortExactSequence` | Keeps the edge maps and their zero-composition proof inside one existential proposition with `ShortExact`, ensuring the two maps are chosen coherently and avoiding public proof-selected arrows. |

The Dedekind-domain class is the precise shared hypothesis. `K`, `L`, `E`, and the total degree
remain explicit mathematical inputs; no finite-generation assumption is added.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Tensor/SpectralSequence/Kunneth/Dedekind.lean`
have body exactly `:= sorry`:

- `CategoryTheory.Kunneth.torIsZeroAboveOne`;
- `CategoryTheory.Kunneth.degeneratesAtTwo`;
- `CategoryTheory.Kunneth.existsShortExactSequence`.

All three targets are propositions. In particular, the short-exact-sequence arrows occur only
under existential quantifiers and are not installed as standalone concrete data.
