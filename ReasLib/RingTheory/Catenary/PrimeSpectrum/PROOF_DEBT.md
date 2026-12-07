# Proof debt: prime chains in catenary spectra

This leaf keeps `IsCatenaryRing` as the canonical ring-level owner and exposes
only interval/chain consequences.  The two chain statements are atomic so
cardinality bounds and equality can be used independently.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `IsCatenaryRing.primeChainsBounded` | Finite-chain bound on a comparable prime interval, suitable for dimension estimates.  The bound is an explicit natural number rather than a hidden supremum witness. | `:= sorry` |
| `IsCatenaryRing.maximalPrimeChainsHaveSameLength` | Equality of maximal-chain cardinalities in the same interval, preserving the source catenary conclusion without introducing a second chain structure. | `:= sorry` |

The interval is written with the canonical `PrimeSpectrum` order and the
finite-chain condition remains explicit; no noetherian or domain assumption is
added beyond `IsCatenaryRing`.

## Proof-unit manifest

1. `IsCatenaryRing.primeChainsBounded` --
   `ReasLib/RingTheory/Catenary/PrimeSpectrum.lean`.
2. `IsCatenaryRing.maximalPrimeChainsHaveSameLength` -- same file.
