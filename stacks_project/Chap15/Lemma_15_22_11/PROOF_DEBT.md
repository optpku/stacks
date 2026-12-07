# Lemma 15.22.11 API rationale

This chapter file recalls the Dedekind/PID torsion-free structure API and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Module.Flat.iff_isTorsionFree_of_isDedekindDomain` | Gives the property equivalence for arbitrary modules over a Dedekind domain, separate from finite-module conclusions. |
| `Module.FiniteLocallyFree.of_finite_of_isTorsionFree_of_isDedekindDomain` | Constructs finite local freeness explicitly; it is a theorem rather than an instance to avoid a search cycle through the finiteness already implied by `FiniteLocallyFree`. |
| `inferInstance : Module.Free A M` | Checks the canonical PID finite-torsion-free free-module instance in the source's ergonomic form. |
| `Module.free_of_finite_type_torsion_free'` | Records Mathlib's named owner underlying that instance for direct proof use and dependency clarity. |

The three mathematical levels remain distinct: flatness over Dedekind domains, finite local
freeness, and the stronger PID freeness specialization.
