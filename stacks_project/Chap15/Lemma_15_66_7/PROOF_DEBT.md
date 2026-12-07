# Lemma 15.66.7 integration

This facade is a single tagged recall; all proof debt belongs to the IdealPower owner leaf.

| Recalled API | Design reason |
|---|---|
| `IsPseudoCoherent.exists_finite_single_nonzero_of_mod_maximalIdeal_nontrivial` | The maximal ideal remains explicit with canonical `[IsMaximal]` evidence, while the finite module and detecting map stay existential in `Prop`; finiteness and ideal-power annihilation are both returned because later consumers use them independently. |
