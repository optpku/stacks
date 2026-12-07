# API Rationale: Lemma 15.87.7

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.HomotopyColimit.IsOf.homShortExact` | Contravariant represented-Hom Milnor sequence for a supplied homotopy-colimit witness. |
| `CategoryTheory.HomotopyColimit.RepresentedHom.tower` | Explicit inverse tower `Hom(K_n, L)` associated to the colimit diagram. |
| `CategoryTheory.HomotopyColimit.RepresentedHom.shiftedTower` | Shifted inverse tower contributing the `R1` term. |

This is the colimit-side dual of the derived-limit API, but it retains its own variance-correct
tower data instead of relying on chapter notation.
