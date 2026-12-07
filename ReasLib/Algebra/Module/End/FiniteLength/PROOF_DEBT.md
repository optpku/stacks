# Finite-length endomorphism proof debt

These leaves own the reusable APIs behind Stacks tags `0GSY`, `0GSZ`, and `0GT0`.

## API design

| API | Design reason |
| --- | --- |
| `Module.End.toPolynomialModule` | Encodes a chosen endomorphism as the action of `X`; this makes invariant submodules ordinary `R[X]`-submodules and avoids a parallel bespoke stability predicate. |
| `Module.End.StableCompositionSeries` | Keeps the endpoints together with the composition series because every canonical-value theorem needs both; the subtype is explicit input data, not a selected series. |
| `StableCompositionSeries.factorIsScalarTower` | Records the canonical restriction of the factor action along `R → R[X]`. It is an instance because that scalar tower is unique for this explicitly restricted module structure. |
| `StableCompositionSeries.factorMap` | Defines the factor endomorphism by the literal action of `X`; its non-`Prop` map is explicit, while the scalar-tower obligation is proof debt. |
| `StableCompositionSeries.factorFiniteDimensional` | Supplies the proposition-valued finite-dimensionality needed by determinant, trace, and characteristic-polynomial APIs for a simple factor over the residue field. |
| `StableCompositionSeries.factorResidueFieldMap` | Uses canonical base change of `factorMap`; it introduces no second endomorphism choice. |
| `StableCompositionSeries.factorDet` / `factorTrace` / `factorCharpoly` | Name the three standard linear-algebra invariants of one residue-field factor so the series-level formulas share exactly the same factor map. |
| `StableCompositionSeries.det` / `trace` / `charpoly` | Use product, sum, and product respectively, matching multiplicativity/additivity across a filtration. The chosen stable series remains an explicit argument. |
| `existsUnique_stableDet` / `existsUnique_stableTrace` / `existsUnique_stableCharpoly` | Isolate Jordan--Hölder independence as `Prop`; the uniqueness clause is what makes subsequent canonical values independent of an implementation choice. |
| `finiteLengthDeterminant` / `finiteLengthTrace` / `finiteLengthCharpoly` | Select the unique value rather than a composition series. Each selection is encapsulated by an arbitrary-series computation theorem, so clients never inspect the witness chosen by `Classical.choose`. |
| `finiteLengthDeterminant_eq_det` / `finiteLengthTrace_eq_trace` / `finiteLengthCharpoly_eq_charpoly` | These are the public specifications for the selected values and the only intended way to reduce them to concrete factors. |
| `finiteLengthDeterminant_eq_mul_of_shortExact` | Determinants multiply across a compatible short exact sequence; it is atomic rather than bundled with trace and characteristic polynomial. |
| `finiteLengthTrace_eq_add_of_shortExact` | Trace is additive, so it is separated from the multiplicative invariants and can be consumed independently. |
| `finiteLengthCharpoly_eq_mul_of_shortExact` | Characteristic polynomials multiply across the same compatible short exact sequence without forcing users to request determinant or trace facts. |
| `IsLocalRing.isFiniteLength_restrictScalars` | Owns the reusable finite-length descent condition separately from the norm formula; only finiteness of the residue-field extension is required. |
| `finiteLengthDeterminant_algebraLsmul_eq_norm_pow_length` | Places residue-field norm dependencies in the `Norm` leaf, keeping the core invariant owner light. |
| `finiteLengthDeterminant_baseChange_pow_closedFiberLength` | Uses the closed fiber as the canonical local-base-change invariant and keeps its finite-length proof explicit, avoiding a stronger global finiteness assumption on the target ring. |

## Concrete data audit

`factorMap` is the explicit `X` action and does not select a map from an existential theorem.
The `sorryAx` visible in its whole-declaration audit is confined to the proposition-valued
`factorIsScalarTower` instance.  Likewise, the factor determinant, trace, and characteristic
polynomial use the standard Mathlib operations; any inherited debt comes from the
proposition-valued `factorFiniteDimensional` instance.

The three finite-length values are necessarily selected from a unique-existence theorem.  They
are therefore accompanied by `*_eq_*` specifications for every stable composition series and by
the public `existsUnique_*` statements.  This is the witness-encapsulation case allowed by the
STATEMENT-stage concrete-data discipline: the selected semantic value is unique, and no selected
composition series is exposed as canonical data.

The local `letI` declarations in the data definitions are definitional-equality pins for the
polynomial action, its coefficient restriction, or the two propositions extracted from
`IsFiniteLength`; none installs a noncanonical global instance.

## Proof unit manifest

Every row below names one declaration whose body is exactly `:= sorry`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `Module.End.StableCompositionSeries.factorIsScalarTower` | Unfold the polynomial and coefficient-restricted actions and prove their scalar associativity. | Prop-valued instance law |
| `Module.End.StableCompositionSeries.factorFiniteDimensional` | Use simplicity of the composition factor over the local ring and transport its residue-field finite-dimensionality through tensor base change. | Prop-valued instance law |
| `Module.End.existsUnique_stableDet` | Match stable factors by Jordan--Hölder, use determinant invariance under the induced conjugacies, and compare the reindexed products. | Existence-and-uniqueness proposition |
| `Module.End.existsUnique_stableTrace` | Match stable factors by Jordan--Hölder, use trace invariance under conjugacy, and compare finite sums. | Existence-and-uniqueness proposition |
| `Module.End.existsUnique_stableCharpoly` | Match stable factors by Jordan--Hölder, use characteristic-polynomial invariance under conjugacy, and compare products. | Existence-and-uniqueness proposition |
| `Module.End.finiteLengthDeterminant_eq_det` | Project the arbitrary-series equation from the selected unique determinant value. | Specification proposition |
| `Module.End.finiteLengthTrace_eq_trace` | Project the arbitrary-series equation from the selected unique trace value. | Specification proposition |
| `Module.End.finiteLengthCharpoly_eq_charpoly` | Project the arbitrary-series equation from the selected unique characteristic-polynomial value. | Specification proposition |
| `Module.End.finiteLengthDeterminant_eq_mul_of_shortExact` | Splice compatible stable composition series across the short exact row and split the factor determinant product. | `:= sorry` proposition |
| `Module.End.finiteLengthTrace_eq_add_of_shortExact` | Use the same spliced series and split the finite sum of factor traces. | `:= sorry` proposition |
| `Module.End.finiteLengthCharpoly_eq_mul_of_shortExact` | Use the spliced series and split the product of factor characteristic polynomials. | `:= sorry` proposition |
| `IsLocalRing.isFiniteLength_restrictScalars` | Specialize semilocal finite-length restriction to the unique target maximal ideal and the finite residue extension. | `:= sorry` proposition |
| `Module.End.finiteLengthDeterminant_algebraLsmul_eq_norm_pow_length` | Compute on an `R'`-composition series; every simple factor contributes the residue-field norm, and the number of factors is the module length. | `:= sorry` proposition |
| `Module.End.finiteLengthDeterminant_baseChange_pow_closedFiberLength` | Base-change a stable series, compute each factor over the closed fiber, and multiply the determinant powers. | `:= sorry` proposition |
