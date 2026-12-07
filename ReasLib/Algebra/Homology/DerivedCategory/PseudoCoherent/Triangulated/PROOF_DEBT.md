# Proof Debt: Triangulated closure of pseudo-coherence

## API design reasons

| Owner API | Design reason |
|---|---|
| `IsMPseudoCoherent.shift`, `shift_iff` | Make the cutoff translation under cohomological shift explicit and provide both transport and equivalence views. |
| `IsMPseudoCoherent.obj3`, `obj2`, `obj1` | Separate the three two-out-of-three triangle directions because their cutoff arithmetic is not symmetric. |
| `IsMPseudoCoherent.isTriangulatedClosed2` | Packages fixed-cutoff closure as the canonical object-property instance used by generic triangulated APIs. |
| `IsPseudoCoherent.iff_forall_isMPseudoCoherent` | Makes all-cutoff detection the bridge from bounded to unbounded pseudo-coherence statements. |
| `IsPseudoCoherent.isTriangulated` | Installs the canonical proposition-valued triangulated object property. |
| `IsPseudoCoherent.obj3`, `obj2`, `obj1` | Give direct source-facing two-out-of-three projections without requiring callers to quantify over all cutoffs. |

Triangles, shifts, cutoffs, and predicate proofs are explicit theorem inputs; only coherent
object-property structure is installed as instances. All eleven declarations in this leaf have
body exactly `:= sorry`, and all targets are propositions or proposition-valued instances.
