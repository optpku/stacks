# API Rationale: Lemma 15.3.5

| Recalled API | Design reason |
|---|---|
| `bijective_of_bijective_mod_jacobson_of_finite_projective` | Bijectivity modulo a Jacobson ideal reflects to a map between finite projective modules. |
| `exists_lift_of_quotient_equiv_of_finite_projective` | A quotient equivalence lifts to a map upstairs, with the lift existential because it is not canonical. |
| `bijective_of_bijective_mod_jacobson_of_finite_projective_target` | The target-projective variant matches the asymmetric hypotheses produced by applications. |

Lifting and reflection of bijectivity are separate steps.  The two projectivity orientations avoid
forcing callers to manufacture an unnecessary source or target instance.
