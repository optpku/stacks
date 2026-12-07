# Proof Debt: Free K-flat resolutions of filtered complexes

This leaf owns the filtered resolution existence theorem for tag `0H7X`.

## API design reasons

| Owner API | Design reason |
|---|---|
| `FilteredComplex.exists_freeKFlatResolution` | Returns one filtered complex and comparison map only under existential quantifiers, together with termwise-free, K-flat, and quasi-isomorphism properties for the underlying complex, every stage, and every graded piece. This is the full reusable contract; splitting it into unrelated existence theorems could choose incompatible resolutions. |

The input filtered complex is explicit. Freeness, K-flatness, and quasi-isomorphism remain
proposition-valued clauses, not global instances. The commutative-ring boundary matches the
canonical ModuleCat tensor/K-flat owner and adds no Noetherian or boundedness hypothesis.

## Proof-unit manifest

`CategoryTheory.FilteredComplex.exists_freeKFlatResolution` in
`ReasLib/Algebra/Homology/CochainComplex/Filtration/FreeResolution.lean` has body exactly
`:= sorry`. Its target is a proposition; no public filtered complex or comparison map is selected
as standalone data.
