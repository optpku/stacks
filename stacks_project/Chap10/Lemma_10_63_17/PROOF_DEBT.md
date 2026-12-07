# API rationale: Lemma 10.63.17

The tagged recall uses `associatedPrimesOfModule.Localization.eq_of_isSMulRegular`, the exact
source-semantic owner statement.  Its hypothesis is quantified over the submonoid subtype, which
retains denominator membership and needs no auxiliary local instance.

The pointwise iff is checked for fixed-prime arguments, while the Noetherian Mathlib-owner bridge
is checked for downstream files using `associatedPrimes`.  The previous chapter proof and
local notation have been removed; the chapter now carries no proof debt.
