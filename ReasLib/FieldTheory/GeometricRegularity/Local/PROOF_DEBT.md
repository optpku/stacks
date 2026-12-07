# Local geometric regularity: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Algebra.geometricallyRegularLocalRing_tfae_of_charP` | Packages the four positive-characteristic local criteria in `List.TFAE`, preserving their symmetry instead of privileging one implication chain. |

The theorem assumes a Noetherian local algebra over a field of prime positive
characteristic. Its finite purely inseparable test quantifies over every finite
subextension of the one-pth-root extension; no algebraic closure subfield is
selected as data.

The statement's four local instances are intentional definitional-equality
pins. `CharP A p` is canonically induced through the injective field algebra
map; the two `ZMod p` algebra structures and scalar tower align the prime-field
action used by the differential criterion. Requiring these as public
typeclass arguments would expose instance diamonds to every consumer, while
the `letI` form keeps them local to the fourth TFAE clause.

`Algebra.H1Cotangent.ResidueField.toCotangent_injective_iff` remains the owner
of the equivalent maximal-ideal cotangent formulation, and
`KaehlerDifferential.residueFieldComparison` remains the explicit degree-zero
map. This leaf does not duplicate either API.

## Exact proof-unit manifest

The declaration `Algebra.geometricallyRegularLocalRing_tfae_of_charP` in
`ReasLib/FieldTheory/GeometricRegularity/Local.lean` has body exactly `:= sorry`.
