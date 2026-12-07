# API Rationale: Lemma 15.129.1

| Recalled API | Design reason |
|---|---|
| `Module.Free.prod_equiv_self_of_prod_equiv` | If a module is a product summand of a sufficiently large free module, Eilenberg absorption gives an equivalence after adjoining that summand. |
| `Module.Free.prod_equiv_self_of_retract` | The retract formulation is the weaker reusable input and avoids requiring callers to package a complementary product equivalence. |

The absorption equivalence is returned propositionally because complements and basis reindexings
are noncanonical.  Product-equivalence and retract entry points serve the two common presentations
without exposing the underlying swindle machinery.
