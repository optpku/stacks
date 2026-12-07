# API Rationale: Lemma 15.119.5

| Recalled API | Design reason |
|---|---|
| `Module.Determinant.Split.commutes` | For a split exact sequence, the determinant comparison agrees with the direct-sum splitting diagram. |
| `Module.Determinant.Split.splitIso` | The chosen splitting induces a named determinant isomorphism, keeping all dependence on that noncanonical split explicit. |
| `Module.Determinant.Split.splitIso_spec` | The specification theorem fixes the isomorphism on exterior generators. |
| `Module.Determinant.Split.switchSign` | The sign arising from switching determinant factors is named arithmetic data rather than hidden in tensor symmetry. |
| `Module.Determinant.Split.switchMap` | The corresponding signed symmetry is bundled as the actual comparison map. |
| `Module.Determinant.Split.commutes_apply` | Pointwise commutativity is the calculation-ready form of the split determinant diagram. |

Splittings are noncanonical inputs, while the induced maps and their sign correction are canonical
relative to that input.  Naming the sign and switch map prevents silent convention changes.
