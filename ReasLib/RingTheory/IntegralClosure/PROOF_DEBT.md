# Proof debt: integral-closure owners

The leaves in this directory keep Mathlib's canonical integral-closure
subalgebras as the data owners.  Every deferred declaration below is
proposition-valued; no element, subalgebra, inverse, or representative is
chosen from an existence proof.

## API design rationale

`completeIntegralClosure` and `integralClosure` are the canonical subalgebra
owners, so the bridges state equality criteria and fraction-ring consequences
instead of defining parallel “completely normal” or subring-closure objects.
The `CompleteIntegralClosure` namespace groups the bottom criterion with its
integrally-closed consequence, while `Subring` provides the concrete-subring
view.  The fraction-ring theorem keeps `[IsFractionRing R K]` explicit because
that is the semantic specialization needed for integrally closedness; no
stronger domain or field assumptions are hidden in the owner API.

## `IntegralClosure/Complete`

| Proof unit | Required mathematical content |
|---|---|
| `CompleteIntegralClosure.eq_bot_iff` | Rewrite membership in `completeIntegralClosure` with `mem_completeIntegralClosure`, then identify membership in `⊥` with the range of `algebraMap`. |
| `CompleteIntegralClosure.isIntegrallyClosed_of_eq_bot` | Combine `integralClosure_le_completeIntegralClosure` with `IsIntegrallyClosed.integralClosure_eq_bot_iff` in a fraction ring. |

## `IntegralClosure/Subring`

| Proof unit | Required mathematical content |
|---|---|
| `Subring.isIntegrallyClosedIn_iff_eq_integralClosure` | Apply `IsIntegrallyClosedIn.integralClosure_eq_bot_iff` to the canonical subring algebra and identify its bottom subalgebra with `R`. |
