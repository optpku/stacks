# Proof debt: free absolutely integrally closed extensions

The extension theorem is intentionally existential.  The source asks for a
ring extension with several properties, so no arbitrary chosen target is
published; callers consume the existence package and its explicit fields.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `IsAbsolutelyIntegrallyClosed.exists_freeExtension` | Packages injectivity, an `A`-free target, ind-finite-free map structure, and absolute integral closedness in one genuine existence statement (Lemma 15.14.6, tag `0DCR`).  The `Type (max u v)` target preserves universe-polymorphic reuse instead of forcing a hidden universe-zero choice. | `:= sorry` existential Prop |

The carrier and ring/algebra structures are existential because the theorem
constructs them; no public `Classical.choose` datum is introduced.  The proof
will use the root-adjoining directed system recorded in the source comments.

## Proof-unit manifest

1. `IsAbsolutelyIntegrallyClosed.exists_freeExtension` --
   `ReasLib/RingTheory/AbsolutelyIntegrallyClosed/FreeExtension.lean`.

The historical source assembled a complete proof of the final existence
theorem, relying on one already-deferred finite-free tower helper.  This row
tracks refactoring that construction behind the ind-finite-free owner without
publishing its stage indices or chosen roots.
