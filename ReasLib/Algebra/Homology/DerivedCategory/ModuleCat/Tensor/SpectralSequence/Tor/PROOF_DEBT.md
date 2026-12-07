# Proof Debt: Tor spectral sequences

This leaf owns the bounded-below chain-complex Tor spectral-sequence interfaces for tag `061Z`.
The public formulas use homological indexing while the underlying owner remains the canonical
cohomological spectral-sequence type.

## API design reasons

| Owner API | Design reason |
|---|---|
| `cochainView` | Centralizes the canonical `chainToCochain` conversion, preventing repeated and potentially inconsistent sign conventions. |
| `IsBoundedBelow`, `IsBoundedBelow.spec` | Express boundedness as a proposition about the cochain view. The integer bound remains existential data inside `Prop`, not an instance or public choice. |
| `abutment` | Makes the homological-to-cohomological sign reversal explicit in one transparent formula. |
| `firstPageTwo`, `firstPageTwoObject` | Separate the mathematical Tor term from the reindexed spectral-sequence entry; callers can state either side without duplicating signs. |
| `secondPageOne`, `secondPageOneObject`, `secondPageOneMap` | Record the termwise Tor page, its reindexing, and the map induced by the chain differential as transparent canonical data. |
| `ConvergesTo`, `ConvergesTo.spec` | Keep filtered-complex convergence and abutment isomorphisms existential in `Prop`; no filtered complex is selected globally. |
| `IsFirst`, `IsFirst.spec`, `IsFirst.pageTwo`, `IsFirst.converges` | Package the homology-first page-two formula and convergence, with stable projection theorems for consumers. |
| `IsSecond`, `IsSecond.spec`, `IsSecond.converges` | Package the terms-first page-one formula and differential compatibility. The family of page-one isomorphisms is existential inside `Prop`, avoiding proof-selected public data. |
| `existsFirst`, `existsSecond` | State the two source clauses separately, each as proposition-valued existence. |
| `existsPair` | Supports consumers needing both filtrations without identifying their spectral-sequence data. |

The chain complex and module are explicit mathematical inputs. `IsBoundedBelow K` is explicit
evidence rather than a typeclass because boundedness is theorem-specific and may have several
proofs. Natural-number Tor degrees and integer chain degrees are kept distinct so the reindexing
cannot be hidden by coercion inference.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Tensor/SpectralSequence/Tor.lean` have body
exactly `:= sorry`:

- `CategoryTheory.DerivedCategory.TorSpectralSequence.IsBoundedBelow.spec`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.ConvergesTo.spec`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.IsFirst.spec`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.IsFirst.pageTwo`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.IsFirst.converges`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.IsSecond.spec`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.IsSecond.converges`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.existsFirst`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.existsSecond`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.existsPair`.

All listed targets are propositions. The chain conversion, page terms, differential, and abutment
are transparent data abbreviations over canonical owners. The axiom audit shows no direct
`sorryAx` in the chain conversion, Tor page terms, or page-one differential; the abutment inherits
only lower-level proposition-valued derived-tensor availability.
