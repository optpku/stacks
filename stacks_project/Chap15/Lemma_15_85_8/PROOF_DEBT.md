# API Rationale: Lemma 15.85.8

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.TwoTerm.smul_id_eq_zero_of_homology` | Transfers scalar-action vanishing using the exact `H^0` isomorphism and `H^-1` epimorphism hypotheses. |
| `CategoryTheory.DerivedCategory.TwoTerm.endomorphism_eq_zero_of_comp_eq_zero` | Fine-grained cancellation lemma for two-term endomorphisms underlying the scalar specialization. |

The generic endomorphism result remains public because it applies beyond scalar maps; the tagged
theorem is its ergonomic algebraic specialization.
