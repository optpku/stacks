# Lemma 15.65.2 integration

This facade recalls fixed-cutoff triangle closure, shift arithmetic, and isomorphism transport; all
statements are proposition-valued and there is no local proof debt.

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.IsMPseudoCoherent.obj₃` | The third-vertex theorem directly consumes fixed-cutoff bounds for the first two vertices without asking clients to rotate the triangle. |
| `DerivedCategory.IsMPseudoCoherent.obj₂` | The middle-vertex direction is separate because its cutoff arithmetic and hypotheses differ from the outer-vertex cases. |
| `DerivedCategory.IsMPseudoCoherent.obj₁` | The first-vertex direction completes the source's two-out-of-three interface and owns the required shifted cutoff. |
| `DerivedCategory.IsMPseudoCoherent.shift_iff` | The equivalence centralizes integer shift arithmetic used by triangle rotation and prevents off-by-one rewrites in consumers. |
| `DerivedCategory.IsMPseudoCoherent.isTriangulatedClosed₂` | The generic object-property packaging makes fixed-cutoff closure available to categorical infrastructure, not only pointwise theorem calls. |
| `DerivedCategory.IsMPseudoCoherent.ofIso` | Canonical isomorphism transport is a focused theorem so consumers never unfold the derived-category property definition. |
