# General linear schemes

| File | Scope | Main API |
| --- | --- | --- |
| `LinearAlgebra/Matrix/GeneralLinearGroup.lean` | Symmetric unimodularity API for arbitrary invertible matrices | `Matrix.GeneralLinearGroup.{rowIdeal, rowIdeal_eq_top, columnIdeal, columnIdeal_eq_top}` |
| `CoordinateRing.lean` | Determinant localization and its functor of points | `GeneralLinear.{coordinateRing, universalMatrix, matrixEval}` and `GeneralLinear.CoordinateRing.{homOfMatrix, matrixOfHom, homEquiv, algHomOfMatrix, matrixOfAlgHom, algHomEquiv}` |
| `Scheme.lean` | The affine general linear scheme and scheme-valued points | `GeneralLinear.{scheme, toMatrixSpace, toBase, schemeOver}` and `GeneralLinear.HomOver.{matrixOfHom, ofMatrix, equiv, matrixOfHom_comp}` |
| `Row.lean` | Arbitrary rows of the universal matrix | `GeneralLinear.Row.{coordinateComap, toAffineSpace, IsPuncturedLift, toPuncturedAffineSpace, toProjectiveSpace}` and their factorization/base/surjectivity API |
| `FirstRow.lean` | First-row specialization in rank `n + 1` | `GeneralLinear.FirstRow.{coordinateComap, toAffineSpace, toPuncturedAffineSpace, toProjectiveSpace}` |
| `Two.lean` | Matrix-position coordinates and first-row geometry for `GL₂` | `GLTwo.{localizedDeterminant_eq_ad_sub_bc, localizedDeterminant_isUnit, scheme, toAffinePlaneComap_x, toAffinePlaneComap_y, toAffinePlane, toPuncturedAffinePlane, toProjectiveLine}` and their canonical surjectivity instances. |

The coordinate ring is indexed by matrix positions `ι × ι`; rank-specific files use `Fin n` for
source-facing coordinate labels and the universe-lifted `ULift (Fin n)` index in scheme-valued
models. Both directions of the functor-of-points interface are concrete: evaluation uses
the explicit universal matrix, while `CoordinateRing.homOfMatrix` uses the canonical localization
lift with the explicit determinant unit of the supplied invertible matrix. The equivalences package
these two maps; `Function.Bijective` and `∃!` remain convenient proposition-valued views rather
than replacements for composable data.

`HomOver.matrixOfHom_comp` is the naturality interface needed by downstream representability and
group-object constructions: precomposition on scheme-valued points is entrywise pullback of the
represented invertible matrix. Downstream chapters should use this interface instead of rebuilding
the objectwise affine functor-of-points equivalence.

The coordinate-ring layer deliberately permits independent universes for the coefficient ring,
matrix indices, and test ring. The scheme layer currently keeps the coefficient ring and index type
in one universe because its `AffineSpace`, structure morphism, and `OverSpec` interfaces must live
in one scheme category. This restriction should only be lifted by a single coherent base-change and
`ULift` comparison API spanning `PuncturedAffineSpace`, `CoordinateCover`, `QuasiCompact`,
`GeneralLinear.Scheme`, and `GeneralLinear.Row`; widening just `scheme` or `matrixSpace` would leave
the structure-map and functor-of-points API artificially split.

Rows first define an explicit morphism to affine space. `Row.IsPuncturedLift` characterizes its
factorization through the canonical punctured open, while `Row.toPuncturedAffineSpace` is the
explicit canonical lift. Projectivization uses
`PuncturedAffineSpace.IsProjectivization`, which is determined by the explicit ratio map on every
coordinate open, and `PuncturedAffineSpace.toProjectiveSpace` is constructed by
`Proj.fromOfGlobalSections`. Thus the canonical row-to-projective-space map is composable data,
while quantified variants remain constrained by the same chart specification.

The rank-two leaf does not introduce another model of the general linear scheme. It specializes
the generic coordinate-ring and row owners, naming the four localized matrix entries and the
localized determinant formula. Its affine-plane comap readouts expose precisely `x ↦ a` and
`y ↦ b`. Affineness is obtained directly from Mathlib's canonical `IsAffine (Spec R)` instance;
the rank-two leaf does not add a proposition-valued wrapper for an inferable instance. The
noncontainment of the first-row image in an affine open is the direct specialization of
`Surjective.not_range_subset_affineOpen`, not a second theorem owned by `GLTwo`.

Rank specializations keep their morphisms and comorphisms as transparent data. Coordinate
readouts and compatibility with open inclusions or structure morphisms are theorem companions,
so downstream code receives stable simp lemmas and generated reassociation lemmas without relying
on reducibility of the specialized definitions.
