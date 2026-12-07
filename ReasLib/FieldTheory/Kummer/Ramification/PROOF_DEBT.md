# Proof Debt: Kummer--Artin--Schreier Ramification

This manifest covers the reusable ramification classification owner for tag `09F3`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `KummerArtinSchreier.Ramification.hasInseparableResidue_iff` | Unfold the named residue alternative and preserve its proof-local DVR and normalization-extension witnesses. | `:= sorry` proposition |
| `KummerArtinSchreier.Ramification.isGalois` | Translate the generator to a Kummer radical, prove normality by the primitive-root factorization, and combine it with characteristic-zero separability. | `:= sorry` proposition-valued class |
| `KummerArtinSchreier.Ramification.classification` | Use the prime degree bound and the DVR fundamental ramification identity to split into the trivial, unramified, totally ramified, and inseparable-residue branches. | `:= sorry` proposition |
| `KummerArtinSchreier.Ramification.trivialOrUnramified` | Use integrality of the right-hand side to obtain a finite-etale normalization and combine it with the prime degree bound. | `:= sorry` proposition |
| `KummerArtinSchreier.Ramification.totallyRamified` | Compare valuations in the translated radical equation; `p ∤ n` forces ramification index and degree `p`. | `:= sorry` proposition |
| `KummerArtinSchreier.Ramification.inseparableResidue` | Scale by the `p`-divisible denominator, reduce to an irreducible purely inseparable residue equation, and package the weakly-unramified normalization branch. | `:= sorry` proposition |

## Data audit

`HasInseparableResidue` is a proposition expressing the source's genuine existential normalization
branch.  The DVR witness activates only proposition-valued typeclass facts inside the existential;
the declaration does not choose a field, normalization, residue element, or map as public data.
The bottom-of-file `#print axioms` command reports inherited `sorryAx` from the proposition-valued
canonical normalization-extension instance; no non-Prop carrier or map depends on that debt.
