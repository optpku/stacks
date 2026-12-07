# Proof Debt: Local Quotient-Power Criteria

The `Module.Flat.QuotientPowers` predicate is defined in the sibling owner
`ReasLib.RingTheory.Flatness.QuotientPowers`.  This leaf owns the two source-independent
consequences needed by local and prime-local arguments.

The namespace follows the hypothesis predicate: callers can discover both the prime-local and
local-ring forms without choosing between a ring-level and module-level wrapper.  `I`, `q`, and
the containment hypotheses stay explicit because they are mathematical inputs, while Noetherian,
module, scalar-tower, and finite-module facts remain ordinary canonical typeclass parameters.
No local instance is exposed; in particular, the localized module action is the canonical one
already supplied by `LocalizedModule.AtPrime`.

| Proof unit | File | Body | API design reason |
|---|---|---|---|
| `Module.Flat.QuotientPowers.atPrime` | `ReasLib/RingTheory/Flatness/QuotientPowers/LocalCriterion.lean` | `:= sorry` | Prime-local form preserves the source's `q` and `I.map ... ≤ q` side condition and returns the canonical localized module. |
| `Module.Flat.QuotientPowers.of_isLocalRing` | `ReasLib/RingTheory/Flatness/QuotientPowers/LocalCriterion.lean` | `:= sorry` | Local specialization packages the maximal-ideal containment without forcing callers to construct a prime or a temporary localization model. |
