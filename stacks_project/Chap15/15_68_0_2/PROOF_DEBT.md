# 15.68.0.2 integration

This item is a source-facing recall of the target stupid-filtration spectral sequence in
`ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Target`.  The former chapter-local
structure duplicated the filtered complex, association, page-one isomorphisms, abutment, and
convergence fields; the canonical owner now carries those responsibilities once.

## Recalled API and design reason

| API | Why 15.68.0.2 recalls it |
| --- | --- |
| `Target.Stupid.existsSpectralSequence` | It constructs the termwise target filtration for every cochain representative while leaving the lower-bound assumption for the later boundedness/convergence calls. |
| `Target.Stupid.IsSpectralSequence.pageOne` | The structure field is the direct formula `E_1^{p,q} = Ext^q_R(M,K^p)`; no auxiliary chapter abbreviation is needed. |
| `Target.Stupid.IsSpectralSequence.bounded` | It exposes the exact two proof inputs, boundedness above of `M[0]` and a concrete lower bound for `K`, without making either an ambient instance. |
| `Target.Stupid.IsSpectralSequence.converges` | It reuses the same hypotheses to produce convergence of the associated filtered complex to total Ext, so the abutment cannot drift from the realization owner. |

The facade contains no theorem body and therefore has no local proof unit or concrete-data debt.
