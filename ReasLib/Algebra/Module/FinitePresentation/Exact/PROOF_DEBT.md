# Proof Debt: Finiteness and finite presentation in exact sequences

## API design reasons

| Owner API | Design reason |
|---|---|
| `Module.finitePresentation_of_exact` | Gives the two-ends-to-middle finite-presentation closure theorem with injectivity, surjectivity, and exactness explicit. |
| `Module.finitePresentation_of_surjective_of_exact` | Isolates the right-exact quotient form, where finite generation of the kernel source is the weakest needed input. |
| `Module.Finite.iff_exists_surjective_free` | Uses a standard finite free module `Fin n -> R` as the canonical witness shape for finite generation. |
| `Module.Finite.of_exact_of_finitePresentation` | Exposes finiteness of a kernel source in a short exact sequence as the companion needed for recursive resolutions. |
| `Module.FinitePresentation.iff_exists_exact_free_sequence` | Uses one exact finite free presentation as the canonical existential characterization, without selecting presentation data globally. |

Maps and exactness proofs are explicit theorem inputs because they vary per sequence. Finiteness
and finite-presentation assumptions remain canonical typeclasses. All five declarations have body
exactly `:= sorry`; every target is a proposition, including all existential presentation data.
