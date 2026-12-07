# Lemma 15.59.6 integration

This facade recalls all three short-exact K-flat transfer directions and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ShortComplex.ShortExact.isKFlat_X₃` | The third-term theorem keeps termwise flatness as explicit evidence ensuring tensor exactness and serves the source direction where the first two complexes are K-flat. |
| `CategoryTheory.ShortComplex.ShortExact.isKFlat_X₂` | The middle-term theorem is independently named because its proof and hypotheses combine the outer terms rather than following by definitional symmetry. |
| `CategoryTheory.ShortComplex.ShortExact.isKFlat_X₁` | The first-term theorem exposes the remaining source direction directly, avoiding repeated conversion of a short exact complex into rotated triangles. |
