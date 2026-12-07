# Proof Debt: Product Criteria for Pseudo-Coherence

`comparison` is the canonical `piComparison` morphism and `IsIsoAboveAndEpiAt` is an explicit
proposition. Neither contains a local placeholder or selects a carrier map by `sorry`.
`#print axioms comparison` currently reports inherited `sorryAx` from the proposition-valued
derived-category product-existence and comparison-law fields in
`ReasLib.CategoryTheory.DerivedCategory.Limit.Products`; once those canonical instances are fixed,
the morphism itself is the explicit `piComparison`. Only the two proposition-valued `List.TFAE`
statements owned by this leaf remain deferred below.

## API design

| API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.ProductCriterion.comparison` | Re-exports the canonical derived `piComparison` in the mathematical namespace used by the criterion, without constructing a second morphism. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.ProductCriterion.IsIsoAboveAndEpiAt` | Names the exact cutoff behavior needed for `m`-pseudo-coherence and keeps it as a transparent proposition. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.ProductCriterion.pseudoCoherent_tfae` | Packages arbitrary, constant, and regular families in one theorem so downstream users can select the cheapest criterion. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.ProductCriterion.mPseudoCoherent_tfae` | Retains the degree-sensitive version instead of forcing consumers to quantify over every cutoff. |

| Declaration | Proof strategy |
|---|---|
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.ProductCriterion.pseudoCoherent_tfae` | Compute derived tensor products using a bounded-above finite-free model, apply the module tensor/product comparison degreewise, specialize the family conditions, and recover pseudo-coherence from all cutoff criteria. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.ProductCriterion.mPseudoCoherent_tfae` | Prove the forward comparison on a finite-free approximation; for the converse, use the regular-family boundary epimorphism to make the top homology finite and induct after killing it with a finite-free cover. |

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/PseudoCoherent/ProductCriterion.lean`
have body exactly `:= sorry`:

- `CategoryTheory.DerivedCategory.IsPseudoCoherent.ProductCriterion.pseudoCoherent_tfae`
- `CategoryTheory.DerivedCategory.IsPseudoCoherent.ProductCriterion.mPseudoCoherent_tfae`
