# Proof debt: directed prime-field Kähler kernels

## API design

| Declaration | API reason |
|---|---|
| `KaehlerDifferential.CharP.SubfieldMap.iInf_ker_eq_bot` | Packages the reusable observable conclusion about the already-canonical maps: their kernels have zero infimum.  It deliberately does not export a selected p-basis, coordinate family, or coefficient witness, because those objects are proof infrastructure and would introduce noncanonical data into the public API. |

`Nonempty A` is explicit because the empty-family infimum has different semantics.  Directedness
and the equality with the Frobenius subfield are ordinary hypotheses rather than instances: they
describe this particular family and must not participate in global typeclass search.  No finite
index assumption is added; the proof only reduces each element to finitely many coordinates.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `KaehlerDifferential.CharP.SubfieldMap.iInf_ker_eq_bot` | `ReasLib/RingTheory/Kaehler/CharP/Subfield/DirectedIntersection.lean` | Reuse the p-basis differential criterion and finite-coordinate rational-point descent; the only public conclusion is the zero infimum of the canonical kernels. |

The theorem is proposition-valued.  The map owner, scalar tower, and subfield carriers remain
explicit deterministic data in the sibling leaf; no local instance or hidden coefficient witness
is exported.  The p-basis differential and finite-coordinate rational-point owners are imported
from ReasLib directly; only the remaining coefficient-relation reduction is deferred, rather than
importing Chapter 15 proof machinery.
