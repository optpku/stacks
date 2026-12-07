# API Rationale: Lemma 15.125.9

| Recalled API | Design reason |
|---|---|
| `Module.exists_equiv_free_prod_directSum_principalQuotients` | A finitely presented module over an elementary divisor domain admits a free-plus-torsion invariant-factor decomposition with an explicit equivalence. |
| `Module.equiv_free_prod_directSum` | The general free/direct-sum equivalence packages the assembly of separately obtained free and torsion components. |

The classification theorem returns decomposition data existentially, since bases and invariant
factor representatives are not canonical.  The assembly equivalence is reusable independently of
the elementary-divisor proof.
