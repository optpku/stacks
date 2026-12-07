# Localized polynomial approximations: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Algebra.IsGeometricallyRegular.localizedPolynomial_map_flat` | States flatness directly for the canonical localization of a supplied polynomial map at the contracted closed point. |
| `Algebra.IsGeometricallyRegular.localizedPolynomial_closedFiber_regular` | States regularity for that same map's canonical closed fiber, keeping the geometric consequence independent of flatness consumers. |

The presentation map `phi`, finitely generated residue subextension `F`, and
coordinate family `y` are genuine mathematical inputs and therefore remain
explicit. The differential-basis condition is split into linear independence
and span-equals-top Props rather than packaged as a selected `Basis`; this
avoids introducing computational choice and matches source proofs that use the
two halves separately. `hF` is an explicit field-generation property, not an
instance.

Both conclusions use `RingHom.LocalTarget.mapAtClosedPoint` and its canonical
`RingHom.Fiber`; the owner creates no alternative localization map, residue
field, maximal ideal, or local-ring instance.

## Exact proof-unit manifest

The following two declarations in
`ReasLib/FieldTheory/GeometricRegularity/LocalizedPolynomial.lean` have bodies
exactly `:= sorry`:

1. `Algebra.IsGeometricallyRegular.localizedPolynomial_map_flat`
2. `Algebra.IsGeometricallyRegular.localizedPolynomial_closedFiber_regular`
