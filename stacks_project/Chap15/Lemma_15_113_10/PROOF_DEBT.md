# API Rationale: Lemma 15.113.10

| Recalled API | Design reason |
|---|---|
| `integralClosure.Tower.decompositionHom_surjective` | Surjectivity of the decomposition-group map records that automorphisms at the lower stage lift through the field tower. |
| `integralClosure.Tower.inertiaHom_surjective` | The inertia restriction is exposed separately because its proof and consumers require preservation of residue-trivial actions. |
| `integralClosure.Tower.wildInertiaHom_surjective` | Wild inertia surjectivity isolates the pro-residue-characteristic part of the tower map. |
| `integralClosure.Tower.decompositionHom_residueMap` | Compatibility with residue actions is the commuting-square theorem that makes the decomposition map useful beyond bare surjectivity. |
| `integralClosure.Tower.ramificationIdxIn_dvd` | Divisibility of ramification indices is the arithmetic consequence that remains valid without choosing numerical quotient witnesses. |
| `integralClosure.Tower.tameInertiaCard_dvd` | Tame-inertia cardinality divisibility states the corresponding prime-to-characteristic tower constraint. |
| `integralClosure.Tower.Tame.ramificationPower` | The ramification power records the exponent relating characters through the tower and is kept as named data for later formulas. |
| `integralClosure.Tower.Tame.character_naturality` | Naturality is stated as equality of homomorphisms so it composes with the tower maps and supports extensional rewriting. |
| `integralClosure.Tower.Tame.character_naturality_apply` | The pointwise companion avoids repeated coercion and function-extensionality steps in calculations. |

The tower interface deliberately separates data from laws.  Bundled group and residue maps support
composition; surjectivity and divisibility are reusable properties; and homomorphism-level plus
pointwise naturality serve different rewriting contexts.  No theorem requires consumers to rebuild
subgroup restrictions, quotient lifts, or residue transports.
