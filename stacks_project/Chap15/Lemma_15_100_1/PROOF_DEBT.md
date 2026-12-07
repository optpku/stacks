# API Rationale: Lemma 15.100.1

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.Restriction.comparisonIso` | The objectwise equivalence is the direct interface for a fixed pair of derived objects and makes the restriction-of-scalars target explicit. |
| `CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.Restriction.comparisonNatIso` | The natural isomorphism owns coherence in the varying target object and prevents downstream code from rebuilding naturality from objectwise isomorphisms. |

Both forms are retained because an `Iso` is convenient for local rewriting while a `NatIso` is the
correct categorical datum for composition and transport.  The API is mixed base change rather than
plain scalar extension: both sides live over the source ring, so restriction remains visible instead
of being hidden behind an inferred change-of-scalars instance.
