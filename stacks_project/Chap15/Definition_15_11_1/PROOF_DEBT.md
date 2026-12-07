# Definition 15.11.1 API rationale

This chapter file is a tagged recall of the canonical Henselian-pair interface in
`ReasLib/RingTheory/Henselian/Factorization.lean`; it introduces no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `HenselianRing` | Uses the standard pair predicate as the single typeclass-facing notion of Henselianity, so all later lifting and closure theorems share one instance rather than chapter-local structures. |
| `Ideal.le_ring_jacobson_of_henselianRing` | Exposes the Jacobson containment separately because most local arguments need only this consequence and should not unpack the factorization criterion. |
| `Ideal.exists_monic_coprime_factorization_lift` | States the defining factorization behavior with all monicity, coprimality, and reduction equations explicit; returning existential factors avoids choosing noncanonical polynomial data. |

The source keeps `I` explicit because Henselianity is a property of a particular ring-ideal pair.
It adds no aliases, notation, or local instances.
