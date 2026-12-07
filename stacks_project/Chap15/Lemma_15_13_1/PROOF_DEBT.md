# Lemma 15.13.1 API rationale

This chapter file is a tagged recall of
`ReasLib/RingTheory/Henselian/FiniteProjective.lean`; it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `finiteProjectiveReduction_isoClasses_bijective_of_henselianRing` | Records the exact source claim on isomorphism classes, where bijectivity expresses essential lifting and reflection without choosing representatives or inverse data. |
| `exists_finiteProjective_lift_of_henselianRing` | Gives the object-level existence form needed by constructive callers, while keeping the lifted module and isomorphism under `Exists`. |
| `finiteProjectiveReductionFunctor` | Exposes reduction as the canonical scalar-extension functor on finite-projective modules, so object and morphism actions are shared by every theorem. |
| `finiteProjective_iso_of_quotient_iso_of_henselianRing` | Isolates reflection of isomorphism from the full bijectivity theorem, avoiding manual manipulation of quotient isomorphism classes. |

The functor is concrete data owned independently of the Prop-valued lifting theorems. The chapter
therefore introduces no selected lift, inverse function, notation, or local instance.
