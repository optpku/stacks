# Proof Debt: Unramified Basics

This leaf owns the finite-presentation refinement of Mathlib's unramified
algebra API and its basic-open comparison with the canonical pointwise
predicate. All deferred declarations are Prop-valued; the file introduces no
chosen computational data.

| Proof unit | Required mathematical content |
|---|---|
| `Algebra.Unramified.iff_formallyUnramified_and_finiteType` | Unpack and rebuild Mathlib's `Algebra.Unramified` class. |
| `Algebra.GUnramified.iff_unramified_and_finitePresentation` | Unpack and rebuild the two parent classes of `Algebra.GUnramified`. |
| `Algebra.GUnramified.iff_formallyUnramified_and_finitePresentation` | Combine formal unramifiedness and finite presentation, using finite presentation to obtain finite type. |
| `Algebra.unramifiedAt_iff_isUnramifiedAt` | Compare the basic-open neighborhood definition with Mathlib's primewise unramified predicate under finite type. |
| `Algebra.gUnramifiedAt_iff_isUnramifiedAt` | Apply the same comparison under finite presentation and the G-unramified refinement. |
