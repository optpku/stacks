# API Rationale: Lemma 15.84.10

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.isPerfectOver_iff_boundedBelow_and_primeResidueFields_boundedBelow` | Fiberwise recognition theorem combining global boundedness below with every prime-residue-field fiber. |
| `CategoryTheory.DerivedCategory.IsPerfectOver` | Intrinsic relative-perfect predicate recognized by the criterion. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.isPseudoCoherent` | Fine-grained pseudo-coherence projection used independently of Tor bounds. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.hasFiniteTorDimensionOver` | Fine-grained finite-Tor-dimension projection over the base. |
| `CategoryTheory.ModuleCat.derivedExtensionOfScalars` | Canonical derived extension functor forming every residue-field fiber. |

The theorem quantifies over canonical fibers instead of selecting residue-field models.  Projection
APIs remain visible so callers can use either component of relative perfectness separately.
