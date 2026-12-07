# Lemma 15.22.8 API rationale

This file is a tagged recall of the five-way torsion-free characterization and has no independent
proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.IsTorsionFree.tfae_associatedPrimes_support_serreS1` | Collects the embedding, associated-prime, support, Serre-S1, and embedded-prime criteria in one `List.TFAE` built from canonical predicates. |

`Nontrivial M` remains necessary for the singleton-associated-prime clause. The API generalizes
the source's same-universe presentation and selects neither an embedding nor an associated prime.
