# Proof debt: projective module characterizations

## `Module.Projective.iff_exact_hom`

- **Statement:** `Module.Projective R P` is equivalent to exactness of
  `preadditiveCoyonedaObj (ModuleCat.of R P)`.
- **Role:** a ModuleCat-facing bridge over the generic categorical projectivity theorem; it is the
  public replacement for chapter-local instance plumbing.
- **Suggested proof:** use
  `CategoryTheory.projective_iff_exact_preadditiveCoyonedaObj (ModuleCat.of R P)` and
  `IsProjective.iff_projective P`.
- **Current debt:** statement-stage placeholder (`:= sorry`).
