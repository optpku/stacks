# Lemma 15.65.3 integration

This facade recalls the top two homology consequences at complex and derived-category levels and
has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `CochainComplex.IsMPseudoCoherent.topHomology_finite` | The complex-level theorem exactly owns finite generation of the top allowed homology before quotienting by quasi-isomorphisms. |
| `CochainComplex.IsMPseudoCoherent.nextHomology_finitePresentation` | The next-degree finite-presentation result is independent and records the sharper one-step-lower conclusion. |
| `DerivedCategory.IsMPseudoCoherent.topHomology_finite` | The derived companion makes the first result available on quotient objects without choosing a representative complex. |
| `DerivedCategory.IsMPseudoCoherent.nextHomology_finitePresentation` | The matching derived theorem preserves the finite-presentation conclusion under representative independence. |
