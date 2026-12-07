# Noetherian intersection finiteness API memory

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `Submodule.Intersection.moduleFinite` | `promote` | A Noetherian parent makes its intersection finite even when the intersection subtype is owned by the other parent; the generic theorem replaces quotient-specific copies. |
| `Submodule.Intersection.moduleFinite_of_isNoetherianRing` | `promote` | The explicit-evidence companion accepts `[IsNoetherianRing R]` and a term `hfinite : Module.Finite R p`, so callers with ordinary theorem hypotheses need no temporary `letI`. |
| `Module.IsNoetherian.finite` / `isNoetherian_submodule'` | `reuse_existing` | Mathlib owns the actual Noetherian-to-finite argument once the intersection is presented inside the Noetherian parent. |
| `Submodule.Intersection.swapEquiv` | `reuse_existing` | The explicit equivalence is the only transport needed to return to the caller's native subtype presentation. |
| `Module.Finite.equiv_iff` | `reuse_existing` | Mathlib already owns generic finiteness transport along a linear equivalence, so this leaf adds only the Noetherian intersection specialization. |

## API design reasons

- The canonical assumption is `[IsNoetherian R p]`, not `[IsNoetherianRing R]` plus a separate
  `Module.Finite R p` proof.  This is strictly more local and matches the object whose submodules
  are being controlled.
- The ring-level companion is intentionally retained alongside the local version.  Existing
  graded rank arguments commonly carry `hfinite` as an explicit function value; forcing that term
  into typeclass search would create the local `letI` pattern this leaf is designed to avoid.
- The explicit-evidence companion is stated at Mathlib's honest `[Ring R] [AddCommGroup M]`
  boundary, because `isNoetherian_of_isNoetherianRing_of_finite` has exactly those assumptions.
  The sharper `[Semiring R] [AddCommMonoid M]` theorem remains available when a local
  `IsNoetherian R p` instance is already present.
- The theorem returns a `Module.Finite` term instead of declaring a global instance.  Callers can
  pass it directly, and typeclass search is not polluted by an arbitrary choice of the second
  submodule `q`.
- Both `p` and `q` are explicit because they determine different subtype carriers; scalar and
  ambient module parameters are inferable.
- The theorem stays in `Submodule`, not in a graded-quotient namespace: no quotient or grading is
  used in its statement.
- The Noetherian theorem has its own `Finite.Noetherian` leaf.  The basic
  `Submodule.Finite` import remains a lightweight canonical recall for `Module.Finite.iff_fg`.
- The namespace `Submodule.Intersection` owns the carrier construction, so the declarations can be
  the short `moduleFinite` and `moduleFinite_of_isNoetherianRing`.  The first takes the sharper
  object-local class; the suffix on the second records its stronger ring-level input.
- No generic “finite along an equivalence” wrapper is introduced: `Module.Finite.equiv_iff` already
  serves that role, and this theorem is valuable only because it selects the correct Noetherian
  parent and carrier swap.
- The Stacks cross-reference attribute is a plain implementation import.  The public dependency
  graph exports only Noetherian theory and the intersection carrier API.

## Deferred proof units

| Proof unit | Obligation |
| --- | --- |
| `Submodule.Intersection.moduleFinite` | Infer finiteness for `q.comap p.subtype` and transport it back along `Submodule.Intersection.swapEquiv`. |
| `Submodule.Intersection.moduleFinite_of_isNoetherianRing` | Derive the local Noetherian submodule fact from ring Noetherianity and the explicit finite term, then apply the same carrier transport. |
