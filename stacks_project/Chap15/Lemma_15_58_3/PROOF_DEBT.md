# Lemma 15.58.3 integration

This facade recalls the canonical Koszul monoidal localization and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.HomotopyCategory.Koszul.symmetricCategory` | The namespace fixes the Koszul sign convention on the localized category and avoids an ambiguous second global symmetric structure. |
| `CategoryTheory.HomotopyCategory.Koszul.monoidalCategory` | The monoidal structure is exposed below symmetry so consumers needing only tensor and associativity do not depend on the stronger law. |
| `CategoryTheory.HomotopyCategory.Koszul.quotientMonoidal` | The quotient functor's monoidal data is separate from the target category instance because downstream compatibility maps use the functor structure directly. |
