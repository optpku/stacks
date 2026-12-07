# Proof Debt: Bounded homology criteria for pseudo-coherence

## API design reasons

| Owner API | Design reason |
|---|---|
| `DerivedCategory.IsMPseudoCoherent.of_boundedAbove_homology` | Converts a bounded-above object and degreewise cutoff bounds on its homology into the corresponding object-level bound. |
| `DerivedCategory.IsPseudoCoherent.of_boundedAbove_homology` | Uses pseudo-coherence of every homology module to obtain the all-cutoff object property. |

The bounded derived object and degreewise proof family are explicit; no homology finiteness facts
are installed as instances. Both theorem bodies are exactly `:= sorry` and proposition-valued.
