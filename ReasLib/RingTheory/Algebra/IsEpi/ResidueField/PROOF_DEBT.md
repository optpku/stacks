# Proof Debt: Algebra Epimorphisms and Residue Fields

This leaf records the spectrum and residue-field consequences of an algebra
epimorphism. It imports the canonical fiber and residue-field map owners and
has no dependency on textbook chapter files.

## API design

| Declaration | Role and design reason | Assumption boundary |
| --- | --- | --- |
| `Algebra.IsEpi.specComap_injective` | Owns the global prime-spectrum consequence at the property namespace. Returning injectivity of the canonical `PrimeSpectrum.comap` avoids introducing a duplicate spectrum map. | `CommRing R`, `CommRing S`, `Algebra R S`, and the canonical `[Algebra.IsEpi R S]`; no finite-type or flatness assumption is needed. |
| `Algebra.IsEpi.ResidueField.mapsBijective` | Packages the pointwise residue-field conclusion through `RingHom.ResidueField.MapsBijective`, the reusable predicate already shared by fiber APIs. | Uses the same epimorphism assumptions and does not choose residue-field equivalences. |
| `Algebra.IsEpi.ResidueField.map_bijective` | Exposes the source-shaped theorem for one target prime, so callers can apply bijectivity directly to `Ideal.ResidueField.map`. | The prime `q` is explicit mathematical data; its contraction and proof of lying over it are canonical and remain inside the displayed map. |

The aggregate predicate and the pointwise theorem are both retained: the first
composes well with generic residue-field infrastructure, while the second
removes repeated projection and contraction boilerplate at call sites.

## Proof-unit manifest

All theorem bodies below are statement-stage proof debt and are exactly
`:= sorry` in `ReasLib/RingTheory/Algebra/IsEpi/ResidueField.lean`.

1. `Algebra.IsEpi.specComap_injective`
2. `Algebra.IsEpi.ResidueField.mapsBijective`
3. `Algebra.IsEpi.ResidueField.map_bijective`
