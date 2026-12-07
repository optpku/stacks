# Torsion-free modules and associated primes: API design and proof debt

## API design reason

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Module.IsTorsionFree.tfae_associatedPrimes_support_serreS1` | 5/5 | The namespace records the leading canonical predicate, while the TFAE keeps the five textbook views in one rewrite surface.  Each clause uses an existing owner: finite free embedding, `associatedPrimes`, module support, `Module.SerreConditionS`, and `embeddedAssociatedPrimes`. | `:= sorry` |

The module universe is independent of the ring universe; the chapter's same-universe restriction
was not mathematically relevant.  `[Nontrivial M]` is essential: the zero module is torsion-free
but has no associated prime, so its associated-prime set is not `{bottom}`.  Module finiteness and
Noetherianity are retained exactly where the associated-prime and Serre equivalences require
them.  No field, local-ring, or finite-free hypothesis is added.

The embedding remains existential because neither its rank nor its map is canonical.  The generic
point is represented by `(bottom : PrimeSpectrum R)`, keeping the support clauses on the same
carrier as the canonical support API.  Torsion-freeness and nontriviality are instances because
they describe the module; associated-prime equalities and support membership remain proposition
clauses rather than typeclass data.

This dedicated leaf avoids importing the substantially larger prime-filtration API.  Its public
imports expose only the predicates appearing in the statement.  The finite-embedding theorem is
a proof-only dependency and should be added as a private import when this proof debt is discharged.

## Exact proof-unit manifest

`Module.IsTorsionFree.tfae_associatedPrimes_support_serreS1` is declared in
`ReasLib/RingTheory/Ideal/AssociatedPrime/TorsionFree.lean` with body exactly `:= sorry`.
Combine `Module.IsTorsionFree.iff_exists_injective_fin_fun`, the singleton result for associated
primes over a domain, support membership of the generic point, and
`Module.embeddedAssociatedPrimes_eq_empty_iff_serreConditionS_one`.  The theorem is
proposition-valued and introduces no concrete data declaration.
