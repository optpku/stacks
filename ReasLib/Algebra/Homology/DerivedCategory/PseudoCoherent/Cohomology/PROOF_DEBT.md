# Proof Debt: Homology finiteness from pseudo-coherence

## API design reasons

| Owner API | Design reason |
|---|---|
| `DerivedCategory.IsMPseudoCoherent.topHomology_finite` | Extracts finiteness at the cutoff when a standard `IsLE` bound kills higher cohomology. |
| `DerivedCategory.IsMPseudoCoherent.nextHomology_finitePresentation` | Records the stronger finite-presentation conclusion one degree above the cutoff. |
| `CochainComplex.IsMPseudoCoherent.topHomology_finite` | Provides the complex-level bridge with explicit homology vanishing hypotheses. |
| `CochainComplex.IsMPseudoCoherent.nextHomology_finitePresentation` | Gives the corresponding next-degree finite-presentation bridge before quotienting to the derived category. |

The object/complex, cutoff, and vanishing evidence are explicit because they are theorem-specific;
finiteness conclusions remain canonical typeclasses. All four declarations have body exactly
`:= sorry` and proposition-valued targets.
