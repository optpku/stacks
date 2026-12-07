# Proof debt: quasi-finite localizations over henselian bases

This leaf exposes prime-local consequences in two layers: the pointwise
`QuasiFiniteAt` predicate and the global finite-type quasi-finite predicate.
Both layers retain the closed-point equation explicitly because it selects the
henselian localization being discussed.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `HenselianLocalRing.QuasiFiniteAt.localizationAtPrime_henselian` | Henselianity of the prime localization at a quasi-finite point over the closed point, with the pointwise hypothesis kept explicit. | `:= sorry` |
| `HenselianLocalRing.QuasiFiniteAt.localizationAtPrime_moduleFinite` | Module-finite companion for the same pointwise situation; separate from the henselian proposition for direct finiteness use. | `:= sorry` |
| `HenselianLocalRing.QuasiFinite.localizationAtPrime_henselian` | Global quasi-finite specialization, avoiding duplication of the pointwise API at call sites that already have the full predicate. | `:= sorry` |
| `HenselianLocalRing.QuasiFinite.localizationAtPrime_moduleFinite` | Global module-finite companion, matching the pointwise namespace and preserving the same prime/closed-point inputs. | `:= sorry` |

No chosen localization data is introduced: `Localization.AtPrime q` is the
canonical Mathlib carrier.  The hypotheses are ordinary propositions rather
than local instances because they describe a selected prime and map.

## Proof-unit manifest

1. `HenselianLocalRing.QuasiFiniteAt.localizationAtPrime_henselian` --
   `ReasLib/RingTheory/Henselian/QuasiFinite.lean`.
2. `HenselianLocalRing.QuasiFiniteAt.localizationAtPrime_moduleFinite` -- same file.
3. `HenselianLocalRing.QuasiFinite.localizationAtPrime_henselian` -- same file.
4. `HenselianLocalRing.QuasiFinite.localizationAtPrime_moduleFinite` -- same file.
