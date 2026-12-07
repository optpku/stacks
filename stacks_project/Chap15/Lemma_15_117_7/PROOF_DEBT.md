# API Rationale: Lemma 15.117.7

| Recalled API | Design reason |
|---|---|
| `DVR.BaseChange.targetNormalization_noetherian` | Noetherianity of the target normalization is the finiteness input needed to control its spectrum and residue extensions. |
| `DVR.BaseChange.spectrum_comap_surjective` | Surjectivity on spectra guarantees a target branch over each source prime without selecting one globally. |
| `DVR.BaseChange.residueField_finiteType` | The residue-field extension at a branch is finitely generated, stated directly on canonical residue fields. |

Ring finiteness, branch existence, and residue finiteness are independent reusable facts.  Branch
existence remains proposition-valued, preserving symmetry among primes above the source.
