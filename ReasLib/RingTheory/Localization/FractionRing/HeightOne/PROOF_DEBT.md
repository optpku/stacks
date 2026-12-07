# Proof debt: height-one localization intersection

## `PrimeSpectrum.HeightOne.iInf_localization_eq_bot`

- **Statement:** An `(S₂)` domain is the intersection of its height-one localizations inside any
  chosen fraction-field model.
- **Current body:** `sorry`.
- **Why it remains:** The former chapter proof expands associated-prime localization tests for a
  chosen fraction presentation. The reusable proof should instead factor through the general
  torsion-free `(S₂)` module intersection theorem and then specialize to the regular module.
- **Safety:** The declaration is proposition-valued. `localizationSubalgebra` itself is fully
  defined from Mathlib's `Localization.subalgebra.ofField` and does not depend on this theorem.
