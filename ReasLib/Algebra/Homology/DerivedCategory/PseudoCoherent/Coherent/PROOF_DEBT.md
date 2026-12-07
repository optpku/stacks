# Proof Debt: Coherent-Ring Pseudo-Coherence Criteria

The two owner leaves contain only proposition-valued criteria. They introduce no chosen
resolution, complex, or comparison morphism. Every theorem below has body exactly `:= sorry` in
the statement stage.

The coherent-tail and finite-presentation-tail forms are both public because coherent modules and
finitely presented modules are used by different downstream arguments. The pseudo-coherent
all-degree criterion and degree-zero module bridge are separate companions. Coherence of the base
ring is confined to these leaves and does not enter the absolute predicate definitions.

| Owner leaf | Declaration | Proof strategy |
|---|---|---|
| `Coherent` | `CategoryTheory.DerivedCategory.IsMPseudoCoherent.iff_finite_coherent_tail` | Extract the homology tail from a bounded finite-free approximation and use the bounded-above homology criterion in the converse direction. |
| `Coherent` | `CategoryTheory.DerivedCategory.IsMPseudoCoherent.iff_finitePresentation_tail` | Combine the coherent-tail criterion with the coherent/finite-presentation equivalence degreewise. |
| `Coherent` | `CategoryTheory.DerivedCategory.IsPseudoCoherent.iff_homology_coherent` | Apply the `m`-pseudo-coherent criterion at every cutoff and use the all-degree characterization. |
| `Coherent/Module` | `Module.isPseudoCoherent_iff_coherent` | Compare degree `-1` pseudo-coherence with finite presentation and recursively resolve coherent kernels by finite free modules. |
