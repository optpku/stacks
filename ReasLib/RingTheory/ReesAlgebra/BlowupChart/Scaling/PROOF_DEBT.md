# Proof Debt: Scaling Maps of Affine Blowup Charts

This leaf transports principal Rees scaling through homogeneous localization.
It keeps the chart, numerator, ring map, and algebra map as explicit data and
states kernel and fraction formulas separately.

## API design

| Declaration | Role and design reason | Proof/data status |
| --- | --- | --- |
| `AffineBlowupChart.Scaling.chart` | Names the affine chart of the explicitly scaled ideal at its distinguished scaled element. An `abbrev` preserves definitional access to the existing chart owner and introduces no parallel chart structure. | Transparent data view; inherited `sorryAx` is confined to the subtype membership proof in `ReesAlgebra.Scaling.element`. |
| `AffineBlowupChart.Scaling.powerElement` | Supplies the actual numerator `f ^ n * r` in the appropriate scaled ideal power. The subtype value is explicit rather than existentially selected. | Explicit data; inherited `sorryAx` is confined to its ideal-membership proof. |
| `AffineBlowupChart.Scaling.coe_powerElement` | Exposes the underlying numerator formula as a `[simp]` theorem. | `:= sorry`. |
| `AffineBlowupChart.Scaling.toRingHom` | Applies the canonical homogeneous-localization map induced by `ReesAlgebra.Scaling.gradedHom`. The final `Eq.mp` only transports along the explicit degree-one image equality. | Explicit noncomputable map data; inherited `sorryAx` is confined to equality transport and lower proof-valued fields. |
| `AffineBlowupChart.Scaling.toRingHom_algebraMap` | Records preservation of the degree-zero scalar copy. The statement uses `AffineBlowupChart.algebraMap` explicitly, avoiding ambiguity between the direct chart algebra instance and its low-priority tower instance. | `:= sorry`. |
| `AffineBlowupChart.Scaling.map` | Bundles `toRingHom` as the canonical `R`-algebra map so algebraic consumers do not rebuild scalar compatibility. | Explicit data with `commutes'` supplied by the preceding proposition-valued theorem. |
| `AffineBlowupChart.Scaling.surjective` | States the quotient-like behavior of the scaled chart map at the map level. | `:= sorry`. |
| `AffineBlowupChart.Scaling.mem_ker_iff` | Gives the elementwise kernel criterion as power torsion by the canonical chart image of `f`. It is the usable primitive for later localization arguments. | `:= sorry`; the exponent is genuine existential mathematical content. |
| `AffineBlowupChart.Scaling.ker_eq_primaryComponent` | Packages the elementwise criterion as an ideal equality with the primary component of the principal ideal. | `:= sorry`. |
| `AffineBlowupChart.Scaling.map_powerFraction` | Specifies the map on normalized power fractions using the explicit scaled numerator. This is the computational interface for chart calculations. | `:= sorry`. |

Both `toRingHom` and `map` are public because kernel APIs use the underlying
ring homomorphism while algebra and base-change APIs use the scalar-compatible
map. The two are one datum at different bundling levels, not independently
chosen maps.

## Concrete-data audit

The file prints axioms for `chart`, `powerElement`, `toRingHom`, and `map`.
Their `sorryAx` dependencies arise only from subtype membership, equality
transport, or the bundled scalar-compatibility proof. The scaled ideal,
numerator formula, homogeneous-localization map, and underlying ring
homomorphism are explicit.

## Proof-unit manifest

The following theorem bodies are exactly `:= sorry` in
`ReasLib/RingTheory/ReesAlgebra/BlowupChart/Scaling.lean`.

1. `AffineBlowupChart.Scaling.coe_powerElement`
2. `AffineBlowupChart.Scaling.toRingHom_algebraMap`
3. `AffineBlowupChart.Scaling.surjective`
4. `AffineBlowupChart.Scaling.mem_ker_iff`
5. `AffineBlowupChart.Scaling.ker_eq_primaryComponent`
6. `AffineBlowupChart.Scaling.map_powerFraction`

`chart`, `powerElement`, `toRingHom`, and `map` are concrete data owners and
are not theorem-level placeholders.
