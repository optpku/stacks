# Lemma 15.65.6 integration

This facade recalls all-cutoff detection and the three pseudo-coherent triangle directions; it has
no local proof debt or alternate triangulated instance.

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.IsPseudoCoherent.iff_forall_isMPseudoCoherent` | The equivalence is the single owner for detecting pseudo-coherence at every integer cutoff, avoiding repeated universal quantifier glue. |
| `DerivedCategory.IsPseudoCoherent.obj₃` | The third-vertex projection gives direct two-out-of-three closure without reducing manually to all fixed cutoffs. |
| `DerivedCategory.IsPseudoCoherent.obj₂` | The middle-vertex direction is separately named to avoid triangle rotation and isomorphism transports at call sites. |
| `DerivedCategory.IsPseudoCoherent.obj₁` | The first-vertex direction completes the triangle interface in the orientation used by the source. |
