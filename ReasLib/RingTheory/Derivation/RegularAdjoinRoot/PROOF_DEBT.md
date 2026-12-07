# Proof debt: regular derivation-controlled hypersurfaces

## API design

| Declaration | API reason |
|---|---|
| `Derivation.isRegularRing_adjoinRoot_sub_C_of_isUnit` | Keeps the detecting derivation explicit as the primitive theorem.  `AdjoinRoot (p.map (Int.castRingHom R) - C f)` is the canonical hypersurface carrier, and `p : Polynomial Z` ensures an absolute derivation kills its coefficients. |
| `Derivation.isRegularRing_adjoinRoot_sub_C_of_exists` | Provides the exact existential source view without selecting or installing a derivation. |

The explicit theorem is reusable when a concrete derivation has already been constructed; the
existential theorem avoids repetitive witness elimination.  Neither declaration constructs a
quotient equivalence or induced derivation as public data.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `Derivation.isRegularRing_adjoinRoot_sub_C_of_isUnit` | `ReasLib/RingTheory/Derivation/RegularAdjoinRoot.lean` | Extend the derivation coefficientwise to `R[X]`, compute its value on `p.map Int.castRingHom - C f`, and invoke the regular-principal-quotient criterion. |
| `Derivation.isRegularRing_adjoinRoot_sub_C_of_exists` | `ReasLib/RingTheory/Derivation/RegularAdjoinRoot.lean` | Eliminate the existential derivation and apply the explicit theorem. |

