# Proof debt: associated primes of integral parts

## `FractionalIdeal.IntegralPart.Quotient.noEmbedded_of_isPrincipal`

- **Statement:** The quotient by the integral part of a principal fractional ideal over a
  Noetherian normal domain has no embedded associated primes.
- **Current body:** `sorry`.
- **Intended proof layer:** Show that the integral part is a rank-one reflexive ideal, then use the
  general `(S₂)` reflexive-ideal quotient theorem.
- **Safety:** Proposition-valued; no concrete data or instance is constructed from it.

## `FractionalIdeal.IntegralPart.Quotient.associatedPrime_height_of_isPrincipal`

- **Statement:** For a nonzero principal fractional ideal, every associated prime of the quotient
  by its integral part has height one.
- **Current body:** `sorry`.
- **Intended proof layer:** Combine the no-embedded theorem with purity of a nonzero rank-one
  reflexive ideal in a normal domain.
- **Safety:** Proposition-valued; the `spanSingleton` companion derives only propositions.
