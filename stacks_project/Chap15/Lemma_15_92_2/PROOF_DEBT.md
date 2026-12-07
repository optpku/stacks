# API Rationale: Lemma 15.92.2

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.localizationAwayDerivedHomVanishingIdeal` | The set of elements satisfying derived-Hom vanishing is packaged as an `Ideal`, giving closure operations and a stable algebraic carrier. |
| `DerivedCategory.mem_localizationAwayDerivedHomVanishingIdeal_iff` | This simp-facing membership theorem reconnects the packaged ideal with the semantic vanishing predicate. |
| `DerivedCategory.localizationAwayDerivedHomVanishingIdeal_isRadical` | Radicality captures power invariance and is the reusable conclusion of the source lemma. |
| `CategoryTheory.DerivedCategory.localizationAwayDerivedHomVanishingIdeal` | This exported path preserves historical lookup while referring to the same root owner data. |
| `CategoryTheory.DerivedCategory.mem_localizationAwayDerivedHomVanishingIdeal_iff` | The namespaced export is a compatibility view of the same membership theorem, not a second proof. |
| `CategoryTheory.DerivedCategory.localizationAwayDerivedHomVanishingIdeal_isRadical` | The namespaced export keeps downstream source imports working while canonical ownership stays at the root namespace. |

The ideal is concrete data built from already proved closure laws; radicality is a separate
Prop-valued theorem. The duplicate paths are intentional exports for source compatibility and do
not create duplicate declarations or proof debt.
