# API Rationale: Lemma 15.109.1

| Recalled API | Design reason |
|---|---|
| `IsHenselizationOf.Completion.Comparison.minimalPrimeMap_surjective` | Surjectivity is stated on the canonical contraction map and does not choose preimages of completion minimal primes. |
| `BranchNumber.le_completion` | The ordinary branch inequality is the invariant cardinal consequence for chosen Henselizations. |
| `GeometricBranchNumber.le_completion` | The strict-Henselization companion records the geometric branch inequality independently. |

The minimal-prime map is concrete owner data; surjectivity and branch inequalities are properties.
Ordinary and geometric counts remain separate because their Henselization and residue-field inputs
differ.  No local comparison algebra or selected prime lift is exposed by the facade.
