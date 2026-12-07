# API Rationale: Lemma 15.123.2

| Recalled API | Design reason |
|---|---|
| `CochainComplex.Determinant.equiv_eq_of_perturbation` | Determinant equivalences are invariant under the permitted perturbation, giving a strong map-level independence result. |
| `CochainComplex.Determinant.IsAdmissible.ofPerturbation` | Admissibility transports across perturbations as the structural prerequisite for defining the comparison. |
| `CochainComplex.Determinant.equiv` | The canonical equivalence is the object whose perturbation invariance is being asserted. |
| `CochainComplex.Determinant.map_eq_of_perturbation` | The underlying map equality is supplied directly for consumers not working through equivalence coercions. |
| `CochainComplex.Determinant.map` | The named determinant map is the stable comparison datum shared by perturbation and composition laws. |

Admissibility transport and equality of the induced maps are distinct facts.  Equivalence-level and
map-level statements coexist to avoid repeated coercion extensionality in downstream proofs.
