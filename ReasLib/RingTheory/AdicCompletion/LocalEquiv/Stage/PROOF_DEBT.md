# Finite-stage completion-equivalence proof debt

This leaf records how a local-ring equivalence and its inverse act on every
quotient-power stage of maximal-ideal completion.  It adds no new data owner;
all four declarations are proposition-valued naturality interfaces.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `AdicCompletion.LocalEquiv.evalₐ_comp_mapLocalEquiv` | 5/5 | The ring-hom equality is the compositional form needed when completion maps occur inside larger diagrams.  It exposes the canonical `RingEquiv.MaximalIdeal.quotientPowEquiv` rather than an opaque cast. |
| `AdicCompletion.LocalEquiv.evalₐ_mapLocalEquiv` | 5/5 | The pointwise companion supports direct rewriting on completed elements without requiring consumers to apply `RingHom.congr_fun` themselves. |
| `AdicCompletion.LocalEquiv.evalₐ_comp_mapLocalEquiv_symm` | 5/5 | Naturality for the inverse is not left to repeated symmetry arguments; its orientation matches evaluation from the target completion back to the source. |
| `AdicCompletion.LocalEquiv.evalₐ_mapLocalEquiv_symm` | 5/5 | The pointwise inverse formula completes the rewrite API and keeps inverse quotient equivalences explicit at finite stages. |

The assumptions are exactly two commutative local rings and a ring
equivalence.  No completeness or Noetherian class is added because the adic
completion and quotient-stage maps exist without them.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/LocalEquiv/Stage.lean` | `AdicCompletion.LocalEquiv.evalₐ_comp_mapLocalEquiv` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/LocalEquiv/Stage.lean` | `AdicCompletion.LocalEquiv.evalₐ_mapLocalEquiv` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/LocalEquiv/Stage.lean` | `AdicCompletion.LocalEquiv.evalₐ_comp_mapLocalEquiv_symm` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/LocalEquiv/Stage.lean` | `AdicCompletion.LocalEquiv.evalₐ_mapLocalEquiv_symm` | `:= sorry` | pending |
