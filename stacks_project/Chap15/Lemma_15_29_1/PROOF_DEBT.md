# Lemma 15.29.1 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `LocalizedModule.Away.Cech.Alternating.extended` | This is the source-facing extended alternating Cech complex, built from the canonical family-map conerve and augmentation. |
| `LocalizedModule.Away.Cech.Alternating.complex` | Separates the ordinary positive-degree alternating complex from its extension. |
| `LocalizedModule.Away.Cech.Alternating.augmentationMap` | Exposes the actual degree-zero map without requiring clients to unfold the augmented conerve. |
| `LocalizedModule.Away.Cech.Alternating.augmentation` | Bundles that map as the morphism from the degree-zero single complex used by `extended`. |

The chapter file imports the owner directly; it introduces no duplicate Cech
complex, notation, instance, or source-named alias.

