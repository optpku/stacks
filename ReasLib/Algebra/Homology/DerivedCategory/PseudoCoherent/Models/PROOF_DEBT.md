# Proof Debt: Models of pseudo-coherent complexes

## API design reasons

| Owner API | Design reason |
|---|---|
| `CochainComplex.finiteFreeTerms` | Names the termwise finite-free object property once for TFAE and model statements. |
| `CochainComplex.finiteProjectiveTerms` | Keeps the weaker finite-projective model property separate from the finite-free refinement. |
| `CochainComplex.IsPseudoCoherent.tfae` | Packages the source's equivalent definitions while keeping all model complexes and quasi-isomorphisms existential. |
| `CochainComplex.IsPseudoCoherent.exists_boundedAbove_finiteFree` | Gives the finite-free refinement with an explicit cohomology cutoff, without selecting a model outside `Prop`. |

The two term properties are transparent abbreviations. The two theorem bodies are exactly
`:= sorry`; their TFAE and existential targets are propositions and introduce no public complex
or comparison map.
