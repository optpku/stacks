# Local criteria for regular maps: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.Regular.AtPrimes` | Names regularity of the canonical localized map at every target prime, keeping the localization maps visible in the public type. |
| `RingHom.Regular.AtMaximals` | Names the corresponding maximal-ideal test over every target maximal ideal, with the contracted prime passed to the canonical localization map. |
| `RingHom.Regular.localizeAtPrime` | Provides the forward localization theorem without a Noetherian target assumption. |
| `RingHom.Regular.iff_atPrimes` | Isolates the Noetherian local-to-global theorem at target primes. |
| `RingHom.Regular.iff_atMaximals` | Isolates the target-maximal test available for a Noetherian target. |
| `RingHom.Regular.local_tfae` | Packages the three source-facing conditions without replacing the atomic iff APIs. |

`AtPrimes` and `AtMaximals` are ordinary Prop-valued definitions, not classes:
they quantify over many localized maps and are criteria chosen by a proof, not
canonical structures for typeclass search. `AtMaximals` tests every target
maximal ideal, while its contraction is automatically prime. The target is
Noetherian only for
the reverse local-to-global directions. No local localization algebra instances
are exported.

The two definitions have explicit bodies and no proof placeholders.

## Exact proof-unit manifest

The following four declarations in `ReasLib/RingTheory/Regular/Localization.lean`
have bodies exactly `:= sorry`:

1. `RingHom.Regular.localizeAtPrime`
2. `RingHom.Regular.iff_atPrimes`
3. `RingHom.Regular.iff_atMaximals`
4. `RingHom.Regular.local_tfae`
