# Proof Debt: Homology-vanishing criteria for pseudo-coherence

## API design reasons

| Owner API | Design reason |
|---|---|
| `isMPseudoCoherent_of_homology_isZero_ge` | Covers the pure vanishing base case at and above the cutoff. |
| `isMPseudoCoherent_of_homology_isZero_gt_and_finite` | Adds exactly one finite top homology object. |
| `isMPseudoCoherent_of_homology_isZero_gt_add_one_and_finite` | Adds finite top and next homology, the two-step induction input used downstream. |

Keeping the three clauses atomic avoids a source-specific TFAE and lets callers provide only the
vanishing/finiteness data they possess. All theorem bodies are exactly `:= sorry`; all hypotheses
and conclusions are propositions.
