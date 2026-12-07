# Fixed-interval projective complexes

This owner bundles exactly the representative data needed by projective-amplitude arguments.
Support and termwise projectivity become canonical instances only after the representative has
been bundled; the raw predicate keeps those witnesses explicit.

## API design

| API | Reuse | Design reason |
| --- | --- | --- |
| `CochainComplex.projectiveIn` | 5/5 | Intersects the two standard support properties with the standard termwise-projective property, preserving generic `ObjectProperty` operations. |
| `CochainComplex.mem_projectiveIn_iff` | 5/5 | Gives the elementwise support/projectivity formula used to construct and unpack representatives. |
| `CochainComplex.ProjectiveIn` | 5/5 | Uses the full subcategory owner so morphisms remain ordinary cochain maps and generic inclusion functors apply. |
| `ProjectiveIn.of` | 5/5 | Explicitly bundles a supplied complex and supplied proofs; it does not choose a representative from an existence theorem. |
| `ProjectiveIn.of_obj` | 5/5 | Stabilizes simplification of the explicit constructor's underlying object. |
| `ProjectiveIn.ι` | 5/5 | Reuses the canonical full-subcategory inclusion instead of defining a parallel forgetful functor. |
| `ProjectiveIn.isStrictlyGE` | 5/5 | Makes the bundled lower support proof available canonically. |
| `ProjectiveIn.isStrictlyLE` | 5/5 | Makes the bundled upper support proof available canonically. |
| `ProjectiveIn.projective` | 5/5 | Makes each bundled term projective without downstream `letI` reconstruction. |
| `ProjectiveIn.isClosedUnderIsomorphisms` | 4/5 | Enables generic transport of bounded-projective complexes across complex isomorphisms. |
| `ProjectiveIn.isKProjective` | 5/5 | Converts bounded-above termwise projectivity into the canonical homotopy-theoretic instance in a separate dependency leaf. |
| `ProjectiveIn.le_strictlyLE_termsIn` | 4/5 | Records the property inclusion used to forget the lower cutoff. |
| `ProjectiveIn.toProjectiveMinus` | 5/5 | Reuses the fixed-bound forgetful functors to obtain the standard bounded-above projective category; no second object mapping is invented. |
| `ProjectiveIn.toProjectiveMinus_obj` | 5/5 | States that forgetting the lower bound preserves the underlying complex. |
| `ProjectiveIn.toProjectiveMinus_map` | 5/5 | States that forgetting the lower bound preserves the underlying cochain map. |

## Concrete-data audit

`ProjectiveIn.of`, `ProjectiveIn.ι`, and `ProjectiveIn.toProjectiveMinus` are explicit data.
`of` uses the caller-supplied complex and proof fields; `toProjectiveMinus` composes canonical
object-property inclusions.  Their axiom audit may inherit `sorryAx` only through proposition-valued
membership or property-inclusion proofs.  No object, map, or representative is chosen by `sorry`.

## Proof-unit manifest

The proof units are `mem_projectiveIn_iff`, `ProjectiveIn.of_obj`, the three bundled instances,
`ProjectiveIn.isClosedUnderIsomorphisms`, `ProjectiveIn.isKProjective`,
`ProjectiveIn.le_strictlyLE_termsIn`, `ProjectiveIn.toProjectiveMinus_obj`, and
`ProjectiveIn.toProjectiveMinus_map`.  They live respectively in:

- `ReasLib/Algebra/Homology/CochainComplex/Projective/Bounded.lean`
- `ReasLib/Algebra/Homology/CochainComplex/Projective/Bounded/KProjective.lean`
- `ReasLib/Algebra/Homology/CochainComplex/Projective/Bounded/Minus.lean`

Every unit is proposition-valued and currently has statement-stage proof debt.
