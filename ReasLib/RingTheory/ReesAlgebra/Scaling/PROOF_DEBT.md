# Proof Debt: Principal Scaling of Rees Algebras

This leaf owns the algebraic substitution `t ↦ f * t` before any homogeneous
localization or affine blowup chart is introduced. Concrete ideals, elements,
ring homomorphisms, and graded homomorphisms are explicit; only membership and
compatibility proofs remain deferred.

## API design

| Declaration | Role and design reason | Proof/data status |
| --- | --- | --- |
| `ReesAlgebra.Scaling.ideal` | Defines the scaled ideal as `Ideal.span {f} * I`, preserving the actual source formula rather than wrapping it in an existential divisibility condition. | Explicit reducible ideal data; no `sorryAx`. |
| `ReesAlgebra.Scaling.element_mem` | Isolates the membership proof that `f * a` lies in the scaled ideal. This keeps the following subtype datum explicit. | `:= sorry`. |
| `ReesAlgebra.Scaling.element` | Packages the distinguished scaled degree-one element with literal value `f * a`. | Explicit subtype data; inherited `sorryAx` is confined to its membership proof. |
| `ReesAlgebra.Scaling.mem_ideal_pow_iff` | Gives the reusable power-membership/divisibility characterization, including an explicit quotient in `I ^ n`. | `:= sorry`; the existential is the mathematical content of the criterion, not hidden chosen data. |
| `ReesAlgebra.Scaling.ringHom_mem` | Separates the codomain-membership obligation for polynomial substitution from the ring-homomorphism datum. | `:= sorry`. |
| `ReesAlgebra.Scaling.ringHom` | Defines the Rees-algebra map by the concrete substitution `Polynomial.eval₂RingHom C (C f * X)` and codomain restriction. | Explicit map data; inherited `sorryAx` is confined to `ringHom_mem`. |
| `ReesAlgebra.Scaling.ringHom_apply` | Exposes the underlying polynomial formula as a simplification rule so callers need not unfold `RingHom.codRestrict`. | `:= sorry`. |
| `ReesAlgebra.Scaling.ringHom_monomial` | Records the degreewise formula `y * X ^ n ↦ f ^ n * y * X ^ n`, the main computational interface for homogeneous elements. | `:= sorry`. |
| `ReesAlgebra.Scaling.ringHom_mem_grade` | Proves that the substitution preserves every Rees homogeneous component. It is split from the graded map because it is the latter's proof-valued structure field. | `:= sorry`. |
| `ReesAlgebra.Scaling.gradedHom` | Bundles `ringHom` as the canonical graded ring homomorphism, enabling downstream homogeneous-localization APIs. | Explicit data; inherited `sorryAx` is confined to the `map_mem` proof field. |
| `ReesAlgebra.Scaling.gradedHom_degreeOne` | Gives the image of the distinguished degree-one element and connects the graded map to `Scaling.element`. | `:= sorry`. |
| `ReesAlgebra.Scaling.gradedHom_zeroAlgebraMap` | States that principal scaling fixes the degree-zero scalar copy, which is the scalar-compatibility input needed by chart-level algebra maps. | `:= sorry`. |

The ring and graded maps are both public because homogeneous localization
consumes the graded layer, while kernel and ordinary ring-map arguments consume
the unbundled layer. Neither map is reconstructed from an existence theorem.

## Concrete-data audit

The file prints axioms for `ideal`, `element`, `ringHom`, and `gradedHom`.
`ideal` has no `sorryAx`. The remaining three may inherit `sorryAx` only
through proof-valued subtype membership, codomain membership, or grading
compatibility fields; their carriers, values, and underlying homomorphisms are
the explicit formulas above.

## Proof-unit manifest

The following theorem bodies are exactly `:= sorry` in
`ReasLib/RingTheory/ReesAlgebra/Scaling.lean`.

1. `ReesAlgebra.Scaling.element_mem`
2. `ReesAlgebra.Scaling.mem_ideal_pow_iff`
3. `ReesAlgebra.Scaling.ringHom_mem`
4. `ReesAlgebra.Scaling.ringHom_apply`
5. `ReesAlgebra.Scaling.ringHom_monomial`
6. `ReesAlgebra.Scaling.ringHom_mem_grade`
7. `ReesAlgebra.Scaling.gradedHom_degreeOne`
8. `ReesAlgebra.Scaling.gradedHom_zeroAlgebraMap`

`element`, `ringHom`, and `gradedHom` are explicit data owners and are not
theorem-level placeholders.
