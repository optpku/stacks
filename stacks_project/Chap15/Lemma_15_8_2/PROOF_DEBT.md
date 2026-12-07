# Lemma 15.8.2 API

| Checked API | Design reason |
|---|---|
| `presentationFittingIdeal` | Retains an explicit finite free presentation as computational input, so determinants can be evaluated without choosing hidden module data. |
| `presentationFittingIdeal_eq_of_surjective` | Is the exact invariance theorem needed to show the resulting ideal depends only on the presented module. |

The matrix-minor layer remains below this file and the intrinsic `fittingIdeal` remains above it;
mixing either into the statement would blur the presentation-independence boundary.  The source is
a direct owner recall with no local instances, notation, declarations, proof units, or concrete
data.
