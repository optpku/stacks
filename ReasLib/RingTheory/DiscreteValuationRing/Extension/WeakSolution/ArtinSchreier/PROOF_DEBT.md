# Proof Debt: Degree-`p` Artin--Schreier Weak Solutions

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `IsWeakSolutionFor.exists_of_degree_p_galois` | Choose an Artin--Schreier generator, run the minimal pole-order reduction using the power-intersection residue sections, and combine the terminal ramification branch with the totally ramified base-change/composition API. | `:= sorry` existence proposition |
| `IsWeakSolutionFor.exists_of_degree_p_galois_of_intersection` | Rewrite the literal intersection via `PerfectClosure.powerIntersection_eq` and apply the canonical theorem. | `:= sorry` existence proposition |
| `IsWeakSolutionFor.exists_of_degree_p_galois_of_extension` | Apply the canonical theorem and identify the supplied composite extension instance with the tower-derived one by proof irrelevance. | `:= sorry` existence proposition |

## Data audit

All three declarations state genuine source existence results.  The field `K1`, its algebra
structures, and its Galois, total-ramification, and weak-solution proofs are bound inside the
existential; this leaf does not define a preferred extension or select any public map by
`Classical.choice`.  `PerfectClosure.powerIntersection` is imported canonical data, and the
literal intersection theorem is only a proposition-level presentation bridge.
