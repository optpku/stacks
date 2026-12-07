# FieldTheory Shared Library — Architecture

## Overview

This directory (`ReasLib/FieldTheory/`) is the **shared reusable library** for field-extension
theory. It provides API that extends mathlib's `Mathlib.FieldTheory.*` with constructions and
theorems needed by the Stacks formalization but sufficiently general for broader mathematical reuse.

## Design Principles

1. **Mathematical ownership**: Modules are organized by the mathematical concept they own, never
   by chapter number or textbook section.
2. **Minimal imports**: Each module imports only what it needs from mathlib and from earlier
   FieldTheory modules. Never import from `Chap*` directories.
3. **Namespace**: Reuse the established mathlib namespace for canonical extension predicates
   (for example `Algebra.IsSeparablyGenerated`); project-owned tower constructions live in
   `FieldExtension.*`, and polynomial-level declarations stay in `Polynomial.*`.
4. **Reusability**: Every public declaration must have genuine reuse value beyond a single Stacks
   item. One-time helpers stay `private` or in the source-facing chapter file.
5. **Cross-chapter consumption**: This library is imported by Chap09, Chap10, Chap15, and
   potentially future chapters. Breaking changes require verification across all consumers.

## Module Map

### Core Extension Properties
- `Extension/Factorization.lean` — separable-inseparable decomposition, degree formulas, composition API
- `Separable/Generated.lean` — `Algebra.IsSeparablyGenerated` and `Algebra.IsSeparableOver`
- `Separable/Generated/Properties.lean` — equivalence transport, intermediate-field restriction,
  separability/generation bridges (`isSeparablyGenerated`, `of_isSeparableOver`), perfect-field
  instances, and algebraic specializations
- `Separable/Generated/Frobenius.lean` — the finite-type Frobenius linear-independence criterion
  as `Algebra.IsSeparablyGenerated.of_linearIndepOn_pow` and its
  `IntermediateField.linearIndepOn_pow_of_ambient` restriction bridge
- `Separable/Generated/OnePthRoot.lean` — separability, Frobenius linear independence, and
  reducedness criteria using `IntermediateField.onePthRootExtension`
- `Separable/Generated/GeometricallyReduced.lean` — explicit geometric-reducedness and
  field-level consequences of `Algebra.IsSeparableOver`
- `Separable/Generated/TensorProduct.lean` — reduced tensor-product consequences of separability,
  with `Algebra.IsSeparableOver` as the Stacks-predicate owner; use the generic
  `Algebra.TensorProduct.isReduced_comm_iff` from the tensor-product support layer for the
  opposite orientation
- `Separable/Generated/CharZero.lean` — the characteristic-zero separability bridge for field
  extensions (`Algebra.IsSeparableOver.of_charZero`)
- `Separable/Generated/GeometricallyNormal.lean` — geometric normality of Stacks-separable
  field extensions and invariance under separable algebraic base-field changes
- `Separable/DiagonalLocalization.lean` — diagonal localizations of separable field extensions,
  including their scalar-base-change form
- `Separable/Generated/Primitive.lean` — finite transcendence-basis normalization and separable
  primitive-element presentations of essentially finite type separably generated extensions
- `GeometricRegularity.lean` — `Algebra.IsGeometricallyRegular` and finite purely inseparable
  tensor-base-change regularity
- `GeometricRegularity/FaithfullyFlat.lean` — faithfully flat descent as
  `Algebra.IsGeometricallyRegular.of_faithfullyFlat`

### Polynomial Structure
- `Polynomial/SeparableDegree.lean` — root counting, separable degree over algebraically closed fields
- `Frobenius/Polynomial.lean` — Frobenius endomorphism on polynomial rings
- `Frobenius/SeparableRoots.lean` — pth-root existence from separable Frobenius-image polynomials

### Intermediate Fields & Towers
- `IntermediateField/Algebraic.lean` — algebraic intermediate fields
- `IntermediateField/GeneratorEmbedding.lean` — embedding counting for generator towers
- `IntermediateField/GeneratorTower.lean` — `finiteGeneratorStage` construction (used by Chap10, Chap15)
- `IntermediateField/SeparableTower.lean` — separability propagation in finite generator towers
- `IntermediateField/SimpleExtension.lean` — simple extension properties

### Galois Theory
- `Galois/Counting.lean` — `galToEmb` injection, |Gal| ≤ finSepDegree, normality criterion
- `Galois/KrullTopology.lean` — continuous Galois action, continuity of maps into Gal
- `Galois/KrullTopology/Tower.lean` — Krull topology compatibility in towers
- `Galois/Tower.lean` — Galois tower lifting theorems

### Normal Extensions
- `Normal/Adjoin.lean` — normality of adjunctions
- `Normal/Closure.lean` — normal closure of separable extension is Galois
- `Normal/Embeddings.lean` — embedding characterization of normality
- `Normal/Finite.lean` — finite normal extensions
- `Normal/TensorProduct.lean` — tensor product splitting for normal extensions

### Purely Inseparable Extensions
- `PurelyInseparable/FinitePthRoots.lean` — finite pth roots
- `PurelyInseparable/FiniteTower.lean` — purely inseparable towers
- `PurelyInseparable/Lift.lean` — finite purely inseparable squares and lifts to separably
  generated extensions
- `PurelyInseparable/Lift/Realization.lean` — a single lift witness with its compositum and
  reduced tensor-product realization
- `PurelyInseparable/OnePthRoot.lean` — the concrete first Frobenius-root intermediate field in an
  algebraic closure and its comparison with the relative perfect closure
- `PurelyInseparable/PerfectClosure.lean` — perfect closure constructions, the unique algebra
  equivalence from the canonical relative perfect closure to a perfect purely inseparable field
  extension, and the normal-algebraic fixed-field/Galois decomposition API

### Separable Degree
- `SeparableDegree/Embeddings.lean` — separable degree via embeddings

### Transcendence
- `Transcendence/FiniteType.lean` — finitely generated extensions have finite transcendence bases
- `Transcendence/OneVariable.lean` — one-variable transcendence (rational function fields)
- `Transcendence/PurelyTranscendental.lean` — purely transcendental extensions

### Special Extensions
- `ArtinSchreier.lean` — Artin-Schreier generator theorem (char p cyclic extensions)
- `Cyclotomic/Prime.lean` — prime cyclotomic extensions
- `Kummer/Subextension.lean` — Kummer subextension theory

### Invariants
- `Discriminant.lean` — field extension discriminant (square class)
- `Discriminant/Quadratic.lean` — quadratic extension discriminant trichotomy
- `Minpoly/Charpoly.lean` — minimal polynomial vs characteristic polynomial
- `Minpoly/Norm.lean` — norm via minimal polynomial
- `RatFunc/FiniteGeneration.lean` — rational function field generation

### Tensor Products
- `TensorProduct/CommonOverfield.lean` — common overfield for tensor products
- `TensorProduct/Separable.lean` — separable tensor products

## Dependency Layers

```
Layer 0 (mathlib only): Polynomial/SeparableDegree, Frobenius/Polynomial, Separable/Generated,
GeometricRegularity, GeometricRegularity/FaithfullyFlat
Layer 1: Frobenius/SeparableRoots, IntermediateField/GeneratorTower, Separable/Generated/Properties
Layer 2: IntermediateField/SeparableTower, Galois/Counting, Normal/*
Layer 3: Galois/Tower, Extension/Factorization, ArtinSchreier
Layer 4: Discriminant/Quadratic, Transcendence/*, Kummer/*
```

## Cross-Chapter Consumers

| Module | Consumers |
|--------|-----------|
| `IntermediateField/GeneratorTower` | Chap09, Chap10, Chap15 |
| `IntermediateField/SeparableTower` | Chap09, Chap15 |
| `Separable/Generated` | Chap10, Chap15, Chap16, Chap33 |
| `Separable/Generated/TensorProduct` | Chap10, Chap15, and ordinary separable base-change consumers |
| `Separable/Generated/GeometricallyReduced` | Chap10, Chap15 |
| `Separable/Generated/GeometricallyNormal` | Chap10, Chap15 |
| `Separable/Generated/Primitive` | Chap10 |
| `PurelyInseparable/Lift` | Chap10 |
| `GeometricRegularity` and `GeometricRegularity/FaithfullyFlat` | Chap10, Chap15, Chap16 |
| `Transcendence/FiniteType` | Chap09, Chap10 |
| `Normal/Closure` | Chap09, Chap15 |
| All others | Chap09 (primary consumer) |

## Adding New Modules

1. Place new files by mathematical concept ownership
2. Use `module` header + `@[expose] public section`
3. Reuse an established mathlib namespace when the concept has one; otherwise use
   `FieldExtension` for project-owned extension-level API and `Polynomial` for polynomial-level API
4. Never import `Chap*` or source-facing files
5. Keep `sorry` only in `Prop`-valued proof obligations; never in data fields
6. Add the module to the flat aggregator `FieldTheory.lean` if it should be transitively available
