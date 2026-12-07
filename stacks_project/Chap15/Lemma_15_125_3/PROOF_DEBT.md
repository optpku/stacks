# API Rationale: Lemma 15.125.3

| Recalled API | Design reason |
|---|---|
| `Module.FinitePresentation.exists_linearEquiv_directSum_principalQuotients_of_preValuationRing` | A finitely presented module over a pre-valuation ring admits a finite direct-sum decomposition into principal quotients, returning the actual finite family and linear equivalence as existential data. |

The decomposition is not canonical, so the owner exposes existence rather than choosing invariant
factors globally.  The conclusion retains a concrete linear equivalence because downstream module
arguments need more than an isomorphism-class statement.
