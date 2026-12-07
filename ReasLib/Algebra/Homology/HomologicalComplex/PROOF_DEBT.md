# Homological-complex proof debt

- `HomologicalComplex.instHasBinaryBiproducts` is the canonical pointwise construction already
  supplied objectwise by Mathlib's `HomologicalComplex.instHasBinaryBiproduct`; only the
  Prop-valued typeclass assembly remains deferred.
- `HomologicalComplex.piHomologyComparison_isIso` states that exact products commute with
  homology.  Its comparison morphism is transparent `Pi.lift` data and its projection formula is
  separate; only invertibility and that formula remain Prop-valued proof debt.
- `HomologicalComplex.homologyFunctor_preservesColimitsOfShape_of_exact` now uses actual
  short-complex comparison and colimit descent. `shortComplexFunctor` preserves colimits via
  the three native evaluation universal properties; the short-complex homology cocone has
  descent given by the explicit reverse comparison followed by `colimit.desc`. Its factorization
  and uniqueness laws, the two homology-colimit leg formulas, and
  `quasiIso_colimitDesc_of_mapCocone_isColimit` remain proposition-valued proof debt.
  `homologyColimitIso` continues to use the canonical `preservesColimitIso` API with this
  implemented preservation data.
- `HomologicalComplex.HomologySequence.quasiIso_τ₂` is the shape-independent five-lemma
  step for a morphism of short exact rows: quasi-isomorphisms on the two outer components imply
  one on the middle component.
- `HomologicalComplex.imageToCycles` and `imageCyclesHomology` are explicit morphism and
  short-complex data.  Their defining computations, monomorphism, and short exactness, together
  with the direct cochain-complex specializations, remain proposition-valued proof debt.
- `HomologicalComplex.imageMap` and `imageFunctor` are explicit differential-image map and
  fixed-degree functor data for an arbitrary complex shape.  The two factorization computations,
  identity and composition laws, functor computation rules, and their direct cochain-complex
  specializations remain proposition-valued proof debt.
- `HomologicalComplex.IsTermwiseFlat.isFlat_opcycles` is the shape-independent exactness bridge
  from a termwise-flat complex to flat opcycles; only its exactness-to-flatness argument remains
  proposition-valued proof debt.

- `HomologicalComplex.rowCyclesIso`, `rowImageIso`, `rowHomologyIso` and the corresponding
  `rowCyclesMap`, `rowImageMap`, `rowHomologyMap` are explicit comparison and induced-map data for
  a row of an arbitrary double complex.  Their inclusion/factorization computations, uniqueness
  principles, and precomposition naturality remain proposition-valued proof debt.

## Flat Opcycles

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `HomologicalComplex/Flat/Cokernel` | `IsTermwiseFlat.isFlat_opcycles` | Apply the exactness criterion after tensoring the three-term segment to deduce flatness of the opcycles object. |

## Module-valued termwise flatness

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `HomologicalComplex/Flat/ModuleCat` | `isTermwiseFlat_iff_module_flat`, `IsTermwiseFlat.moduleFlat`, `isTermwiseFlat_of_forall_moduleFlat` | Identify categorical termwise flatness with degreewise `Module.Flat`, in both projection and construction directions, at the universe level carrying Mathlib's canonical monoidal structure on `ModuleCat`. |
