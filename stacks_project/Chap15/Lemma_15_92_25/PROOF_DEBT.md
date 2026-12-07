# API Rationale: Lemma 15.92.25

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.DerivedComplete.Restriction.functor` | Restriction of scalars is concrete functor data between the two full derived-complete subcategories. |
| `DerivedCategory.DerivedComplete.Restriction.isEquivalence_of_flat_of_quotientMap_bijective` | Flatness and quotient bijectivity are exactly the map-specific hypotheses that make the canonical restriction functor an equivalence. |

The functor is defined independently of the proof that it is an equivalence, preserving the
concrete-data boundary. Flatness and the quotient comparison remain explicit evidence because they
belong to the selected ring map rather than being globally canonical instances.
