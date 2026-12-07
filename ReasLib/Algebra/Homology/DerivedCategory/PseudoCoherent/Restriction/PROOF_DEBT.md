# Proof Debt: Pseudo-coherence under restriction of scalars

## API design reasons

| Owner API | Design reason |
|---|---|
| `ModuleCat.RestrictScalars.homologyIso` | Gives the concrete canonical comparison between restricting derived homology and homology after derived restriction. |
| `ModuleCat.RestrictScalars.isZero_of_obj` | Records reflection of zero objects as the small proof bridge used in converse arguments. |
| `DerivedCategory.IsMPseudoCoherent.iff_restrictScalars` | Keeps pseudo-coherence of the restricted regular module as explicit evidence and states preservation/reflection together. |
| `DerivedCategory.IsMPseudoCoherent.iff_restrictScalars_polynomialEvalZero` | Specializes the generic criterion to the canonical evaluation-at-zero map used later. |
| `DerivedCategory.IsPseudoCoherent.iff_restrictScalars` | Supplies the all-cutoff companion without requiring callers to quantify over integers. |

The ring homomorphism, derived object, cutoff, and regular-module hypothesis are explicit because
they determine the comparison. `homologyIso` and `isZero_of_obj` are complete explicit
constructions. The three `iff_restrictScalars` theorem bodies are exactly `:= sorry`; their targets
are propositions.
