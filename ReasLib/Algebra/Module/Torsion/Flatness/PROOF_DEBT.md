# Torsion-free flatness: API design and proof debt

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Module.Flat.iff_isTorsionFree_of_isBezout` | 5/5 | The Bezout-domain owner is strictly more reusable than the source's valuation-ring specialization and exposes the canonical `Module.IsTorsionFree` predicate instead of a torsion-submodule equation. | `:= sorry` |
| `Module.Flat.iff_isTorsionFree_of_isDedekindDomain` | 5/5 | The Dedekind companion gives callers the expected property-level iff directly, without requiring them to rewrite Mathlib's internal torsion-submodule criterion. | `:= sorry` |
| `Module.FiniteLocallyFree.of_finite_of_isTorsionFree_of_isDedekindDomain` | 5/5 | This theorem packages the recurring finite + torsion-free consequence under the canonical `FiniteLocallyFree` predicate.  It is deliberately not an instance because that predicate already supplies module finiteness in the reverse direction. | `:= sorry` |

The first two criteria require no module finiteness.  The third adds exactly `[Module.Finite R M]`;
Dedekind Noetherianity supplies finite presentation internally.  Torsion-freeness and module
finiteness are canonical typeclass properties.  No local ring, principal ideal, or chosen basis is
added to these APIs; the PID freeness specialization remains Mathlib's separate canonical
instance.

## Exact proof-unit manifest

All three declarations are in `ReasLib/Algebra/Module/Torsion/Flatness.lean` and have bodies
exactly `:= sorry`.

1. Rewrite the Bezout flatness criterion using
   `Submodule.isTorsionFree_iff_torsion_eq_bot`.
2. Apply the corresponding Dedekind torsion-submodule criterion and the same rewrite.
3. Obtain flatness from item 2, derive finite presentation from Dedekind Noetherianity, and apply
   `Module.FiniteLocallyFree.of_finitePresentation_of_flat`.
