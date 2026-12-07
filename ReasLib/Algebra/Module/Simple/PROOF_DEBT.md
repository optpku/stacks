# Proof debt: simple modules

## `isSimpleModule_iff_nontrivial_and_submodule_eq_bot_or_eq_top`

- **Statement:** `IsSimpleModule R M ↔ Nontrivial M ∧ ∀ N : Submodule R M, N = ⊥ ∨ N = ⊤`.
- **Role:** source-facing lattice bridge over Mathlib's `IsSimpleModule`; no new carrier or class is
  introduced.
- **Suggested proof:** rewrite `isSimpleModule_iff`, `isSimpleOrder_iff`, and
  `Submodule.nontrivial_iff`.
- **Current debt:** statement-stage placeholder (`:= sorry`).
