# Proof Debt: Relative Exact Sequences

| API | Proof route |
|---|---|
| `Module.finitePresentationRelativeTo_of_shortExact` | Restrict to every polynomial presentation and apply `Module.finitePresentation_of_exact`. |
| `Module.finitePresentationRelativeTo_quotient_of_shortExact` | Restrict the exact sequence and apply `Module.finitePresentation_of_surjective_of_exact`. |

Both theorem targets are propositions; all maps, exactness, injectivity, and surjectivity evidence
remain explicit inputs.
