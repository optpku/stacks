# Graded Grothendieck-class debt

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `CategoryTheory.ModuleCat.K0.gradedPieceClass` | `promote` | It is the canonical degree-wise class data owner for Hilbert and graded-module consumers. |
| `CategoryTheory.ModuleCat.K0.gradedPieceClass_apply` | `promote` | A stable evaluation bridge avoids unfolding the quotient-defined class carrier downstream. |
| `CategoryTheory.ModuleCat.K0.gradedPieceClass_of_isNoetherian` | `promote` | It supports periodic/Veronese statements whose source assumptions are Noetherianity rather than degree-one generation. |
| `CategoryTheory.ModuleCat.K0.gradedPieceClass_isNumericalPolynomial` | `promote` | The finite-type entry records the degree-one span hypothesis without hiding an additional instance derivation. |
| `CategoryTheory.ModuleCat.K0.gradedPieceClass_of_isNoetherian_isNumericalPolynomial` | `promote` | The Noetherian entry derives finite type internally and exposes the source-facing numerical-polynomial conclusion. |
| Long `gradedPieceFiniteGrothendieckGroupClass...` names | `remove` | No such aliases remain in the source facade; consumers migrate to the short names above rather than importing a dead wrapper. |

## API design reasons

- Graded pieces are `Submodule R M`, while classes live over `𝒜 0`; the shared degree-zero action and
  canonical finite-piece infrastructure provide the model without incorrectly making pieces
  `S`-submodules.  The public finite-piece result remains an explicit theorem rather than a broad
  global instance.
- There are two deliberate entry layers: callers with an independent finite-type instance use
  `gradedPieceClass` and `gradedPieceClass_isNumericalPolynomial`, while callers with only
  Noetherianity use `gradedPieceClass_of_isNoetherian` and its companion theorem.  This avoids a
  redundant forced instance in either source-facing theorem.
- The Noetherian-derived owner is separate from the degree-one-derived owner because the former
  works for arbitrary positive generator degrees and is the right input to periodic-polynomial APIs.
- The derived definition contains one canonical `letI` because `Algebra.FiniteType` is a proposition
  obtained from the explicit span hypothesis; exposing it as a parameter at every downstream call
  would make the API noisier without adding mathematical information.
- No wrapper structure or hidden witness is introduced; the data is just a function into the existing
  `finite` Grothendieck carrier.

## Deferred obligations

The class function and its pointwise carrier are concrete.  Only the numerical-polynomial theorem is
deferred as a proposition-valued statement.
