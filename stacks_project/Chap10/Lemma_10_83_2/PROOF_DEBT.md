# API rationale: Lemma 10.83.2

The chapter entry is a recall surface.  Its three clauses are owned at the predicates they
preserve under faithfully flat base change:

| Clause | Canonical owner | Design reason |
|---|---|---|
| finite generation | `Module.Finite.of_finite_tensorProduct_of_faithfullyFlat` | Mathlib already owns the exact statement; a chapter alias would add no API. |
| finite presentation | `Module.FinitePresentation.of_tensorProduct_of_faithfullyFlat` | The reusable theorem belongs to the module property, not to Chapter 10.  The shorter name avoids repeating the namespace. |
| flatness | `Module.Flat.of_flat_tensorProduct` | Mathlib already owns the exact statement. |

The deprecated long finite-presentation name remains in ReasLib for existing imports.  The
`RingHom.FaithfullyFlat.moduleFinitePresentation_of_tensorProduct` companion accepts an explicit
faithfully flat algebra-map proof, so downstream code does not need a temporary `letI` merely to
enter the class-based API.
