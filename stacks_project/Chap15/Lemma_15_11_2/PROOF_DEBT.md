# Lemma 15.11.2 API rationale

This chapter file is a tagged recall and has no independent proof units.

## API design reasons

| Owner declaration | Source role | Reason |
| --- | --- | --- |
| `CommAlgCat.Etale` | category of all etale algebras | Uses Mathlib's existing object property as a full subcategory instead of defining a chapter-local property. |
| `CommAlgCat.Etale.baseChange` | canonical functor data | Tensor product supplies explicit object and morphism action; its data audit is independent of the locally nilpotent theorem. |
| `CommAlgCat.Etale.reduction` | quotient specialization | An abbreviation preserves definitional equality with base change and gives the equivalence theorem a stable functor name. |
| `CommAlgCat.Etale.reduction_isEquivalence_of_isLocallyNilpotent` | first conclusion of 0ALI | Returns only the standard `Functor.IsEquivalence` property, so no noncanonical quasi-inverse is introduced. |
| `Ideal.IsLocallyNilpotent.henselianRing` | second conclusion of 0ALI | Separates the ring-theoretic consequence from the categorical equivalence and keeps the local-nilpotence proof explicit. |

The former `LocallyNilpotentReduction` surface duplicated `CommAlgCat.etale` and an ad hoc
base-change functor. It had no repository consumers, so it is replaced directly rather than kept
as global compatibility aliases. No local notation or local instances remain in the source file.
