# Proof Debt: Kummer Finite-Level Ramification Elimination

This manifest covers the reusable alternatives for tags `09F4` and `09F5`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `KummerArtinSchreier.FiniteLevel.BaseChange.exists_totallyRamified` | Put the degree-`p` Galois extension in Kummer form, normalize its denominator, construct a matching totally ramified Galois base extension, and split into weak-solution or finite-level tensor-base-change branches. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.BaseChange.exists_totallyRamified_of_extension` | Apply the primary theorem and align the tower-derived composite DVR instance with the supplied one by proof irrelevance. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.Descent.exists_totallyRamified` | Use the stable residue power intersection to choose a lifted approximation, construct a separable totally ramified Kummer extension, and apply the power-lattice calculations to obtain a weak solution or the stated lower exact level. | `:= sorry` existence proposition |
| `KummerArtinSchreier.FiniteLevel.Descent.exists_totallyRamified_of_extension` | Apply the primary descent theorem and align the composite DVR-extension instance by proof irrelevance. | `:= sorry` existence proposition |

## Instance audit

The primary statements install `IsExtensionOfDiscreteValuationRings A C := of_tower A B C` only
while interpreting `IsWeakSolutionFor`.  The `_of_extension` companions are necessary source views
for callers that already carry a canonical composite instance; their proof obligation is exactly the
proof-irrelevant alignment, not a second mathematical construction.

## Data audit

This leaf defines no field, ring, algebra map, tensor branch, or normalization.  All four
declarations are genuine source existence propositions: the resulting field `K1` and its algebra,
tower, finite-dimensional, Galois, total-ramification, separability, weak-solution, and exact-level
witnesses remain bound inside the result rather than being selected as public data.

