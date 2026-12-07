# API Rationale: Lemma 15.95.4

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.DerivedCompletion.Cohomology.comparison` | This is the canonical map from completion of cohomology to cohomology of derived completion. |
| `DerivedCategory.DerivedCompletion.Cohomology.comparison_isIso` | Under the source hypotheses, invertibility is attached to that explicit map rather than represented by an unrelated existence theorem. |
| `DerivedCategory.DerivedCompletion.Cohomology.iso` | The promoted isomorphism is an ergonomic view for transport once the `IsIso` instance is available. |
| `DerivedCategory.DerivedCompletion.Cohomology.of_comp_comparison` | The compatibility equation with the original completion unit records the comparison's defining naturality. |

The map is the primitive data, `IsIso` is the theorem, and `iso` is only the standard promotion.
Keeping the unit equation public lets callers rewrite through the comparison without unfolding its
construction.
