# Adic-completion evaluation proof debt

This leaf records coherence of finite-stage evaluation with the transition
maps in the ideal-power quotient system.  Both declarations are
proposition-valued and introduce no new completion or quotient data.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `AdicCompletion.factorPow_comp_evalₐ` | 5/5 | The ring-hom equality is the diagrammatic form: evaluating at stage `n` and descending to stage `m` is evaluation at `m`.  It composes directly with other ring maps. |
| `AdicCompletion.factorPow_evalₐ` | 5/5 | The pointwise simp companion supports routine rewriting on elements without requiring an explicit congruence application. |

The only assumptions are a commutative ring, an ideal, and the stage inequality
`m <= n`.  Locality, completeness, Noetherianity, and presentations are
irrelevant to quotient-system coherence and are intentionally absent.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/Evaluation.lean` | `AdicCompletion.factorPow_comp_evalₐ` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/Evaluation.lean` | `AdicCompletion.factorPow_evalₐ` | `:= sorry` | pending |
