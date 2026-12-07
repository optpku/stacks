# Proof Debt: Lower-Truncation Resolution Towers

The lower-truncation tower is split by layer.  `LowerResolution.lean` owns the
ordinary inverse-system data, `Derived.lean` owns its image under the chosen
derived-category localization, and the `Injective` leaves add the hypotheses
which make its limit K-injective.  Every item below is proposition-valued,
including registered instances.  The concrete maps and diagrams are assembled
directly from their inputs and do not depend on `sorryAx`.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Truncation/LowerResolution` | `index_succ_le`, `π_comp_step`, stage/comparison/step class facts, `comparison_naturality`, `fromSource_naturality`, cone computations, limit uniqueness, and `exists_resolution` | Relate consecutive lower truncations, construct compatible termwise-monomorphic replacements, expose their canonical class facts to typeclass search, and use the ordinary limit universal property. |
| `Truncation/LowerResolution/Functoriality` | diagram-map laws, source-cone formulas, arbitrary-transition equations, and resolution-cone factorization | Package lower truncation functorially in the source complex and extend successor compatibility to every inverse-system transition. |
| `Truncation/LowerResolution/Derived` | derived-tower functor computations, derived source-cone naturality, `derivedToStage_comp_transition`, and `Comparison.Exists.isIso_iff` | Transport the functorial tower and its source cone through derived localization, then compare two compatible derived-limit presentations. |
| `Truncation/LowerResolution/Injective` | `hasLimit_eval`, `hasLimit`, `stage_isKInjective`, `limit_isKInjective` | Form the countable lower-resolution limit degreewise and prove K-injectivity from termwise split epimorphisms. |
| `Truncation/LowerResolution/Injective/Derived` | `Comparison.isIso`, `Comparison.intoLimit`, `Comparison.limit`, `Comparison.quasiIso_iff` | Identify the localized ordinary limit with the derived limit and characterize its quasi-isomorphism. |

`Resolution.cone`, `Resolution.intoLimit`, `derivedTower`, `derivedTowerFunctor`,
`derivedSourceCone`, and the comparison bundles contain only concrete data
supplied by canonical categorical constructions or their explicit arguments.
The cone-map owners use named proposition-valued naturality facts for their law
fields; until those facts are proved, their data-side `#print axioms` output may
therefore report `sorryAx` only through those proof fields.

The two `letI` bindings in `Truncation/Transition.lean` are deliberately local:
each installs a strict bound derived from the explicit cutoff inequality used by
that one transition map.  Such an inequality-dependent witness has no canonical
global instance owner.  By contrast, K-injectivity of an injective resolution
stage and of its inverse limit is canonical and is registered by the named
`stage_isKInjective` and `limit_isKInjective` instances.
