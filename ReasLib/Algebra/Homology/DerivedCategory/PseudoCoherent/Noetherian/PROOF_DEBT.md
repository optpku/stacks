# Proof Debt: Noetherian Pseudo-Coherence Criteria

The owner leaf contains only proposition-valued characterizations. It introduces no chosen
complex, resolution, or comparison morphism. All three theorem bodies remain exactly
`:= sorry` during the statement stage.

The `m`-criterion, all-cutoff criterion, and degree-zero module criterion are separate APIs because
they have different natural consumers. Bounded-above membership and degreewise finiteness stay
visible in the statements; the Noetherian class is confined to this leaf rather than strengthening
the absolute pseudo-coherence owner.

| Declaration | Proof strategy |
|---|---|
| `CategoryTheory.DerivedCategory.IsMPseudoCoherent.iff_boundedAbove_and_homology_finite_ge` | Compare with a bounded finite-free approximation in one direction; in the other, apply the bounded-above homology criterion and the Noetherian finite-module bridge. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.iff_boundedAbove_and_homology_finite` | Apply the `m`-pseudo-coherent criterion in every degree and use the all-degree characterization. |
| `Module.isPseudoCoherent_iff_finite` | Use a finite free resolution for finite modules and degree-zero homology of a pseudo-coherent representative for the converse. |
