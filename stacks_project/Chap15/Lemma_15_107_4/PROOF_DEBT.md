# API Rationale: Lemma 15.107.4

| Recalled API | Design reason |
|---|---|
| `Unibranch.StrictHenselization.residueField_isAlgebraic` | Algebraicity of normalization residue fields is the prerequisite for classifying geometric fiber points. |
| `Unibranch.StrictHenselization.fiberPoint` | A residue-field embedding constructs the corresponding maximal point in the strict-Henselization fiber. |
| `Unibranch.StrictHenselization.fiberEquiv` | The equivalence packages the full classification without choosing an enumeration of embeddings or points. |
| `Unibranch.StrictHenselization.minimalPrimes_bijOn` | The right structural map is recorded as bijective on minimal primes. |
| `Unibranch.StrictHenselization.minimalPrime_existsUnique_maximalIdeal` | Each minimal prime receives its unique containing maximal ideal after strict Henselization. |
| `Unibranch.StrictHenselization.maximalIdeal_existsUnique_minimalPrime` | The reverse incidence theorem supports counting maximal points by minimal primes. |

The classifier function and equivalence are separate so its explicit action is available even when
bijectivity is not unfolded.  Prime-map and incidence properties remain choice-free propositions.
