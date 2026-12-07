# Finite adic-completion API proof debt

The owner leaves under `AdicCompletion` contain the reusable 031B/031D interfaces, including
the module-finiteness criterion used by Lemma 10.96.12.  The
statements are proposition-valued and intentionally use `:= sorry` at the
statement stage; no computational data is hidden behind a placeholder.

## API rationale

| Owner declaration | Reuse | Design reason |
| --- | --- | --- |
| `IsAdicComplete.of_finite_of_isHausdorff` | 5/5 | Canonical minimal interface: under ring-side `IsPrecomplete I R`, finite generation of `M` and an `IsHausdorff I M` instance are exactly the reusable hypotheses. Ring Hausdorffness is not needed for the finite tensor surjection, while target Hausdorffness supplies the injectivity needed for completeness. |
| `IsAdicComplete.of_finite_of_iInf_pow_smul_eq_bot` | 4/5 | Source-form convenience bridge for Stacks 031B. Under ring-side `IsPrecomplete I R`, the intersection equality is packaged as the `IsHausdorff` premise for the generic criterion; Mathlib's `IsHausdorff.iInf_pow_smul` only proves the opposite direction, so the converse remains an explicit proof unit. The Chap10 bridge intentionally retains the stronger source assumption `[IsAdicComplete I R]`. |
| `IsAdicComplete.of_finite_of_ringComplete_of_iInf_pow_smul_eq_bot` | 3/5 | Source-faithful 031B specialization retaining `[IsAdicComplete I R]`. It remains separate from the weaker owner so existing chapter consumers keep their historical assumptions while new callers can use the precomplete/Hausdorff API. |
| `Module.Finite.of_quotient_of_isHausdorff` | 5/5 | Module-layer owner for Lemma 10.96.12: finite reduction modulo `I` plus target Hausdorffness forces finite generation over `R`. The ring assumption is weakened to `IsPrecomplete I R`; the quotient and Hausdorff facts remain canonical instance inputs. |
| `Module.Finite.of_quotient_of_iInf_pow_smul_eq_bot` | 4/5 | Source-friendly companion that exposes the same finite-generation criterion through the intersection equality. It is kept beside the Hausdorff owner so callers can choose the mathematically natural hypothesis without rebuilding a local instance. |
| `Module.Finite.of_quotient_of_ringComplete_of_iInf_pow_smul_eq_bot` | 3/5 | Source-faithful 031D specialization retaining `[IsAdicComplete I R]` for existing 97.x callers. The canonical owner is the weaker precomplete/Hausdorff form; this declaration is only the staged compatibility view. |

The `Module.Finite`, `IsPrecomplete`, and `IsHausdorff` inputs are bracketed
instances because they are canonical propositions and should be inferred.  No
`letI`, local notation, quotient witness, or chapter namespace is exposed.
The owner imports `Mathlib.RingTheory.AdicCompletion.Basic` and the narrow
`Mathlib.Algebra.Module.Torsion.Basic` layer needed for the canonical quotient
module instance.  Tensor surjectivity is a future proof route, not a
statement-stage dependency, so `AdicCompletion.Functoriality` and
`AsTensorProduct` remain out of the public import closure.

The planned proof of `Module.Finite.of_quotient_of_isHausdorff` lifts a finite
generating family of the reduction to a finite submodule `N`, applies
`IsHausdorff.submodule` and `IsAdicComplete.of_finite_of_isHausdorff` to `N`,
then uses `surjective_of_mkQ_comp_surjective` and
`Module.Finite.of_surjective`.  These are proof dependencies, not public
statement dependencies; no chosen lifts or temporary instances become part of
the API.

In Chap15/Lemma_15_27_1, the remaining `let M`/`let K` are dependent type
aliases for the direct-sum submodule and are retained only to stabilize the
subtype expressions.  The former `letI : Module.Finite R K := inferInstance`
was removed because the Noetherian finite-submodule instances infer it
directly; no local instance is part of the public API.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
| --- | --- | --- | --- |
| `ReasLib/RingTheory/AdicCompletion/Finite.lean` | `IsAdicComplete.of_finite_of_isHausdorff` | `:= sorry` | `pending` |
| `ReasLib/RingTheory/AdicCompletion/Finite.lean` | `IsAdicComplete.of_finite_of_iInf_pow_smul_eq_bot` | `:= sorry` | `pending` |
| `ReasLib/RingTheory/AdicCompletion/Finite.lean` | `IsAdicComplete.of_finite_of_ringComplete_of_iInf_pow_smul_eq_bot` | `:= sorry` | `source-faithful specialization` |
| `ReasLib/RingTheory/AdicCompletion/Finite.lean` | `Module.Finite.of_quotient_of_isHausdorff` | `:= sorry` | `pending` |
| `ReasLib/RingTheory/AdicCompletion/Finite.lean` | `Module.Finite.of_quotient_of_iInf_pow_smul_eq_bot` | `:= sorry` | `pending` |
| `ReasLib/RingTheory/AdicCompletion/Finite.lean` | `Module.Finite.of_quotient_of_ringComplete_of_iInf_pow_smul_eq_bot` | `:= sorry` | `source-faithful specialization` |
| `stacks_project/Chap10/Lemma_10_96_11.lean` | `isAdicComplete_of_finite_of_iInf_pow_smul_eq_bot` | `:= sorry` | `source compatibility` |
| `stacks_project/Chap10/Lemma_10_96_12.lean` | `moduleFinite_of_finite_quotient_of_iInf_pow_smul_eq_bot` | `:= sorry` | `source compatibility` |
| `stacks_project/Chap10/Lemma_10_96_12.lean` | `moduleFinite_of_finite_quotient_of_isHausdorff` | `:= sorry` | `source compatibility` |

The Chap10 10.96.12 declarations retain their historical names and stronger
`[IsAdicComplete I R]` assumptions for dirty 97.x consumers; they are already
thin statement-stage bridges to the two canonical `Module.Finite` owners above;
the ring-complete specialization is recorded beside them only for source
compatibility.  The
owner statements are independent of any chapter import and weaken only the
ring-side hypothesis to the mathematically sufficient `IsPrecomplete I R`.

The source bridge preserves label `031B` for textbook navigation while the
owner remains independent of Chap10.  The generic Hausdorff theorem is an
owner-level companion rather than a duplicate quotient-length statement.
