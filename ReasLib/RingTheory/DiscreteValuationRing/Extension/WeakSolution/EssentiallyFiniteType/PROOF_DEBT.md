# Proof Debt: Solutions for Essentially Finite-Type DVR Extensions

This manifest covers solution existence `09II` and the separable refinements `0BRP`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `IsSolutionFor.exists_of_essFiniteType` | Split by residue characteristic; upgrade Epp's weak solution directly in characteristic zero, and in positive characteristic construct the perfected p-basis root tower and descend a perfected-base solution to a finite stage using the three finite-type base-change conclusions. | `:= sorry` existence proposition |
| `IsSolutionFor.exists_separable_of_essFiniteType` | Derive `NagataRing B` from either disjunct, obtain a finite solution, and apply the purely inseparable-step induction to replace it by a separable solution. | `:= sorry` existence proposition |
| `IsSolutionFor.exists_separable_of_essFiniteType_of_target` | Specialize the preceding theorem using the ambient target Nagata instance. | `:= sorry` existence proposition |

All three declarations retain the source's existential output field and associated typeclass
witnesses.  No solution field is selected as canonical non-Prop data.
