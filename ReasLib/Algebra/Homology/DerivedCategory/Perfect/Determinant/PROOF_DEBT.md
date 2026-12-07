# Perfect determinant proof debt

This leaf owns the reusable content of Stacks tag `0FJM`.

## API design

| API | Design reason |
| --- | --- |
| `PerfectDerived.TorNegOneZero` | Names the intrinsic full subcategory once; callers should not repeat the conjunction of perfectness and Tor-amplitude. |
| `Determinant` | Names the coherent determinant construction itself; its fields bundle the line, functoriality, rank-zero predicate, canonical element, and representative comparisons because these choices must agree. |
| `Determinant.det` | Keeps the groupoid-valued functor as explicit data; its target encodes invertibility and its functor laws encode identity/composition coherence. |
| `isRankZero` / `rankZero_of_iso` | Separates the intrinsic predicate from its transport law and avoids installing proof-specific instances. |
| `canonicalElement` / `map_canonicalElement` | Makes the element and its functoriality use the same selected determinant line. |
| `representativeIso` | Exposes the bridge to concrete two-term finite-projective complexes without exporting the chosen representative used in the existence proof. |
| `rankZero_iff` | States that any representative computes the intrinsic predicate; no representative becomes canonical. |
| `representativeIso_hom_canonicalElement` | Gives the exact computational specification required by the source statement. |
| `line` | Exposes the underlying module of `det.obj K` as a projection, not as a second selected datum. |
| `nonemptyDeterminant` | Keeps all unresolved representative-independence work in `Prop`; no global concrete datum depends directly on `sorry`. The name describes the mathematical construction rather than its Lean packaging. |

## Proof unit manifest

- `CategoryTheory.PerfectDerived.TorNegOneZero.nonemptyDeterminant`
  - file: `ReasLib/Algebra/Homology/DerivedCategory/Perfect/Determinant.lean`
  - body: `:= sorry`
  - route: choose two-term finite-projective representatives, compare them through admissible
    common refinements, prove identity/composition coherence, and transport the complex-level
    canonical determinant element.

All other declarations in the leaf are types, explicit structure fields, or projections from a
supplied `Determinant`.  In particular, no concrete determinant functor is constructed by
eliminating a proof carrying `sorryAx`.
