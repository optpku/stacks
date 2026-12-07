# Lemma 15.59.12 integration

The chapter file recalls the module-specialized right-variable tensor invariance theorem and its
generic categorical core.

## API design reasons

| Recalled API | Design reason |
|---|---|
| `ModuleCat.KFlat.quasiIso_tensorHom_right` | Discharges the ambient resolution condition once for module complexes, matching the source theorem's direct use. |
| `CochainComplex.IsKFlat.quasiIso_tensorHom_right` | Preserves the reusable coefficient-category theorem and makes the additional resolution hypothesis visible outside ModuleCat. |

K-flatness of both endpoint complexes and the quasi-isomorphism remain explicit mathematical
evidence. The source facade has no theorem body; owner proof debt is in the K-flat debt document.
