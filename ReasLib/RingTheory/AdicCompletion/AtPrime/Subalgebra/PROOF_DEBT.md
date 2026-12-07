# Completed subalgebra comparison proof debt

This leaf owns the completed comparison attached to a subalgebra, a prime of
the ambient algebra, and a basic-open element whose localization map is
bijective.  The equivalence is explicit data; its dense-image and finite-stage
formulas are proposition-valued statement-stage proof units.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `Subalgebra.completionEquivOfAwayMapBijective` | 5/5 | The equivalence is the canonical completion of `localRingEquivOfAwayMapBijective`.  Keeping `A`, `r`, `hrq`, and the bijectivity proof explicit records the genuinely chosen basic-open comparison without installing a noncanonical instance. |
| `Subalgebra.completionEquivOfAwayMapBijective_apply_algebraMap` | 5/5 | This is the dense-subring specification of the equivalence.  It lets consumers rewrite completed elements coming from the local ring without unfolding either completion or the transported ring equivalence. |
| `Subalgebra.completionEquivOfAwayMapBijective_apply_of` | 4/5 | This specializes the dense formula to an element of the original subalgebra, eliminating the repeated two-step algebra-map calculation used by source-facing localization arguments. |
| `Subalgebra.completionEquivOfAwayMapBijective_evalₐ` | 5/5 | Completion is an inverse-limit construction, so compatibility with every finite quotient stage is the reusable extensional specification.  The quotient-power equivalence is kept visible rather than hidden behind a raw equality cast. |

The prime proof remains a bracketed instance because it canonically supplies
`Localization.AtPrime`; the prime, subalgebra, and basic-open element remain
explicit mathematical inputs.  No Noetherian, finite-type, or module-finite
assumption is added.  The data owner is defined from
`AdicCompletion.mapLocalEquiv`, so no carrier or map is supplied by `sorry`.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/AtPrime/Subalgebra.lean` | `Subalgebra.completionEquivOfAwayMapBijective_apply_algebraMap` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/Subalgebra.lean` | `Subalgebra.completionEquivOfAwayMapBijective_apply_of` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/Subalgebra.lean` | `Subalgebra.completionEquivOfAwayMapBijective_evalₐ` | `:= sorry` | pending |

`#print axioms Subalgebra.completionEquivOfAwayMapBijective` audits the only
public datum.  Any inherited proof axiom belongs to proposition-valued laws in
the canonical completion equivalence, not to a placeholder for its map.
