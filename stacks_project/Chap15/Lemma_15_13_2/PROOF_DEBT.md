# Lemma 15.13.2 API rationale

This file is a tagged recall of `ReasLib/RingTheory/Henselian/FiniteEtale.lean` and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `CommAlgCat.FiniteEtale` | Uses a property-defined full subcategory of commutative algebras, inheriting canonical morphisms instead of duplicating finite-etale objects in the chapter. |
| `CommAlgCat.FiniteEtale.reduction` | Names reduction modulo the Henselian ideal as a functor, making its action stable and definitionally tied to canonical base change. |
| `CommAlgCat.FiniteEtale.reduction_isEquivalence` | Exposes equivalence as a property of that fixed functor, so category-theoretic clients can infer it without selecting a quasi-inverse. |

The data functor is axiom-audited separately from the equivalence proposition. No local reduction
model or compatibility alias is retained.
