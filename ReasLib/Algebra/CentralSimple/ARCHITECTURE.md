# Algebra/CentralSimple — Shared Library Architecture

## Overview

This directory provides the reusable API for **central simple algebras** and the **Brauer group**.
It extends mathlib's `Mathlib.Algebra.BrauerGroup`, `Mathlib.Algebra.Central`, and
`Mathlib.RingTheory.SimpleModule` with the full structural theory needed by the Stacks
formalization and suitable for general mathematical reuse.

## Design Principles

1. **Mathematical ownership**: Modules are organized by mathematical concept, never by chapter.
2. **Minimal imports**: Each file imports only what it needs. Never import from `Chap*`.
3. **Unbundled where possible**: Most theorems use typeclass assumptions
   `[Ring A] [Algebra k A] [IsSimpleRing A] [Algebra.IsCentral k A] [FiniteDimensional k A]`.
   The `CSA k` bundle is reserved for Brauer group quotient operations.
4. **Namespace-first naming**: Declarations live under their mathematical owner
   (`IsSimpleModule.nonempty_linearEquiv`, `CSA.skolemNoether`, `Subalgebra.finrank_centralizer`).
5. **Instance over theorem**: When a result establishes a typeclass, provide it as an `instance`.
6. **Private helpers**: Internal lemmas are `private`; only genuinely reusable API is public.

## Module Map

### Core CSA Theory
- `Basic.lean` — centrality transfer (through AlgEquiv, matrix, tensor factors)
- `TensorProduct.lean` — tensor of CSAs is CSA; `CSA.tensorProduct`
- `BaseChange.lean` — scalar extension `CSA.baseChange`
- `Opposite.lean` — `CSA.opposite`, `A ⊗ Aᵒᵖ ≃ₐ Mₙ(k)`
- `Azumaya.lean` — every CSA is Azumaya
- `TwoSidedSubmodule.lean` — bimodule descent for K ⊗ V (technical workhorse)

### Simple Module Theory (`SimpleModule/`)
- `Existence.lean` — finite-dim algebras have simple submodules
- `Uniqueness.lean` — unique simple module up to linear equiv
- `DirectSum.lean` — finite module ≅ Mⁿ, dimension criterion
- `Endomorphism.lean` — End(M) is a division ring, finite-dimensional, center computation
- `DoubleCentralizer.lean` — bicommutant theorem: A ≃ₐ End(End_A M) M

### Brauer Group (`BrauerGroup/`)
- `Group.lean` — `CommGroup (BrauerGroup k)` instance
- `Degree.lean` — `CSA.degree`, `finrank = degree²`
- `Trivial.lean` — `BrauerGroup.subsingleton` for algebraically closed fields
- `DivisionRepresentative.lean` — every Brauer class has a division algebra representative

### Skolem-Noether
- `SkolemNoether.lean` — `CSA.skolemNoether`, `CSA.autInner`

### Centralizer Theory (`Centralizer/`)
- `Simplicity.lean` — centralizer of simple subalgebra is simple
- `Dimension.lean` — dimension formula [A:k] = [B:k]·[C_A(B):k]
- `DoubleCentralizer.lean` — C_A(C_A(B)) = B
- `TensorProduct.lean` — B ⊗ C_A(B) ≃ₐ A
- `MaximalCommutative.lean` — `IsMaximalCommutative`, TFAE, `IsMaximalSubfield`

### Splitting Fields (`Splitting/`)
- `Basic.lean` — `CSA.IsSplitBy` definition
- `Criterion.lean` — IsSplitBy ↔ ∃ Brauer-equiv with embedded subfield
- `MaximalSubfield.lean` — maximal subfields split their ambient CSA
- `Degree.lean` — `CSA.degree ∣ [K:k]` for any splitting field K
- `Separable.lean` — separable splitting fields exist
- `TFAE.lean` — 6-way characterization of finite central simple algebras

## Dependency Graph (simplified)

```
TwoSidedSubmodule
    ↓
TensorProduct ← Basic
    ↓
BaseChange   Opposite
    ↓           ↓
Azumaya    BrauerGroup/Group
               ↓
SimpleModule/* → Centralizer/* → Splitting/*
                      ↓
               SkolemNoether
```

## Consumers

- `Chap11` (source-facing bridges with stacks tags)
- Future: any chapter needing Brauer group theory (Galois cohomology, étale cohomology)
