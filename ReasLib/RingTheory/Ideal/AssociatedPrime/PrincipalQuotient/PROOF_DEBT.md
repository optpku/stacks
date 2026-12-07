# Proof debt: principal quotients

## `embeddedAssociatedPrimes.quotient_eq_empty_of_isPrincipal`

- **Statement:** A principal quotient of an `(S₂)` domain has no embedded associated primes.
- **Current body:** `sorry`.
- **Why it remains:** The reusable missing step is the regular-quotient theorem taking `(S₂)` to
  `(S₁)`. The former chapter proof expands localization, depth, and quotient-module transports
  directly; that proof should be replaced by the general regular-quotient API rather than copied
  into this leaf.
- **Safety:** The declaration is proposition-valued. No definition, instance, equivalence, or other
  concrete data is constructed from it.
- **Downstream:** `associatedPrimes.Quotient.height_eq_one_of_isPrincipal` uses it only to prove a
  proposition, after which the height argument is complete and reuses the minimal-prime API.
