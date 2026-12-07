# Proof Debt: Finite-free models of pseudo-coherent complexes

## API design reasons

| Owner API | Design reason |
|---|---|
| `CochainComplex.IsPseudoCoherent.exists_finiteFree_model` | Returns a bounded-above termwise finite-free model and quasi-isomorphism together under existential quantifiers, ensuring coherent witness data. |
| `CochainComplex.IsPseudoCoherent.of_boundedAbove_of_termwise` | Gives the converse from bounded-above termwise pseudo-coherence without exposing the truncation induction. |

Both theorem bodies are exactly `:= sorry`; all model complexes and comparison maps occur only
inside proposition-valued existential conclusions.

| Declaration | Required mathematical content |
|---|---|
| `DerivedCategory.IsPseudoCoherent.exists_finiteFree_model` | Extract the bounded-above termwise finite-free representative and package its quasi-isomorphism as an isomorphism after `DerivedCategory.Q`. |
| `CochainComplex.IsPseudoCoherent.of_boundedAbove_of_termwise` | Filter a bounded-above complex by truncations and use triangulated closure of pseudo-coherence, with each graded term supplying the successive cone. |
