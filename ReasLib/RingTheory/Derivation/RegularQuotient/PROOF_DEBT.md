# Proof debt: regular principal quotients from derivations

## API design

| Declaration | API reason |
|---|---|
| `Derivation.isRegularRing_quotient_principalIdeal_of_isUnit` | Keeps the derivation explicit as the primitive reusable criterion.  It uses the shared `principalIdeal f` owner and tests the image of `D f` in the canonical ideal quotient. |
| `Derivation.isRegularRing_quotient_principalIdeal_of_exists` | Adds the exact source-facing existential view, so callers that only know some detecting derivation need not unpack it themselves. |

`IsRegularRing R` is the ambient regularity hypothesis and `IsUnit` in the quotient is the precise
Jacobian condition.  Both the explicit and existential forms are propositions; no derivation or
quotient representative is selected as public data.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `Derivation.isRegularRing_quotient_principalIdeal_of_isUnit` | `ReasLib/RingTheory/Derivation/RegularQuotient.lean` | Localize at each prime over `(f)`, use the unit derivative to show `f` is part of a regular system of parameters, and conclude quotient regularity. |
| `Derivation.isRegularRing_quotient_principalIdeal_of_exists` | `ReasLib/RingTheory/Derivation/RegularQuotient.lean` | Eliminate the existential derivation and apply the primitive criterion. |

