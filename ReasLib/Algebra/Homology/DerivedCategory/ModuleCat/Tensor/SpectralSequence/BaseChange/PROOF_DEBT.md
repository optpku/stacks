# Proof Debt: Tor spectral sequence for flat base change

This leaf owns the tensor-square base-change Tor spectral-sequence interface for tag `0620`.

## API design reasons

| Owner API | Design reason |
|---|---|
| `pageTwo` | Displays `Tor_i^A(Tor_j^B(M,N),A')` as an `A'`-module through the canonical derived restriction/change-of-scalars route. |
| `abutment` | Retains the canonical `B tensor_A A'` action on the base-changed modules and their Tor, rather than forgetting to `A'`. |
| `ConvergesTo`, `ConvergesTo.spec` | Store the convergent filtered complex and abutment identifications only existentially in `Prop`. |
| `IsBaseChange`, `IsBaseChange.spec` | Bundle page-two identification after restriction along `includeRight` together with convergence; the restriction is visible because page and abutment naturally live over different rings. |
| `IsBaseChange.pageTwoIso` | Gives the page identification at explicit bidegrees under `Nonempty`, avoiding a chosen coherent family of isomorphisms. |
| `IsBaseChange.converges` | Projects convergence without exposing a selected filtered complex. |
| `existsBaseChange` | Keeps flatness of `B`, `M`, and `N` as explicit theorem evidence. These facts are local to the comparison and should not become ambient instances. |

`A` and `A'` are explicit because they determine the base-change square and the right-inclusion
restriction. `B` is inferred from `M` and `N` where possible. The commutative-ring and algebra
instances encode the canonical tensor-product algebra; no local replacement instances enter the
public API.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Tensor/SpectralSequence/BaseChange.lean` have
body exactly `:= sorry`:

- `CategoryTheory.DerivedCategory.TorSpectralSequence.BaseChange.ConvergesTo.spec`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.BaseChange.IsBaseChange.spec`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.BaseChange.IsBaseChange.pageTwoIso`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.BaseChange.IsBaseChange.converges`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.BaseChange.existsBaseChange`.

Every listed target is a proposition. `pageTwo` and `abutment` are transparent data abbreviations
over canonical restriction, scalar-extension, derived tensor, homology, and Tor owners. The axiom
audit shows that the abutment contains no `sorryAx`; the page formula inherits only the existing
proposition-valued derived scalar-extension availability, not a witness selected in this leaf.
