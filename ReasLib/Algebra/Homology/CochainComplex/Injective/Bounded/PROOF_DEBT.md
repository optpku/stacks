# Fixed-interval injective complexes

This owner bundles a cochain complex supported in `[a,b]` with injective terms.  Instances are
installed only on the bundled type, where the support and injectivity proofs are canonical.

## API design

| API | Reuse | Design reason |
| --- | --- | --- |
| `CochainComplex.injectiveIn` | 5/5 | Intersects the standard lower-bound, upper-bound, and termwise-injective object properties. |
| `CochainComplex.mem_injectiveIn_iff` | 5/5 | Provides the explicit conjunction used to construct and unpack bundled representatives. |
| `CochainComplex.InjectiveIn` | 5/5 | Uses the generic full subcategory, preserving ordinary cochain maps and canonical inclusion. |
| `InjectiveIn.ι` | 5/5 | Reuses the generic property inclusion rather than defining another forgetful functor. |
| `InjectiveIn.isStrictlyGE` | 5/5 | Makes the bundled lower support proof available to instance search. |
| `InjectiveIn.isStrictlyLE` | 5/5 | Makes the bundled upper support proof available to instance search. |
| `InjectiveIn.injective` | 5/5 | Supplies termwise injectivity without downstream `letI` reconstruction. |
| `InjectiveIn.isKInjective` | 5/5 | Converts bounded-below termwise injectivity to the canonical homotopy-theoretic instance. |

`injectiveIn`, `InjectiveIn`, and `InjectiveIn.ι` are explicit property/category data and do not
select a representative.  All other declarations are proposition-valued statement-stage proof
units in `ReasLib/Algebra/Homology/CochainComplex/Injective/Bounded.lean`.
