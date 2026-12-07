# Proof Debt: Perfect Polynomial Presentations

| API | Proof route |
|---|---|
| `RingHom.isPerfectRingMap_iff_hasPerfectPolynomialPresentation` | Compare pseudo-coherence plus finite Tor dimension with perfectness of the restricted target over a finite polynomial presentation. |
| `RingHom.IsPerfectRingMap.exists_perfectPolynomialPresentation` | Project and unfold the forward direction of the presentation criterion. |
| `Algebra.isPerfectRingMap_iff_hasPerfectPolynomialPresentation` | Specialize the intrinsic criterion to `algebraMap` and normalize the induced algebra structure. |
| `Algebra.isPerfectRingMap_of_hasPerfectPolynomialPresentation` | Package the supplied presentation and apply the reverse implication of the criterion. |

`RingHom.HasPerfectPolynomialPresentation` is an explicit existence predicate whose presentation,
surjectivity evidence, and perfect-module condition are visible. No public datum chooses one of its
witnesses.
