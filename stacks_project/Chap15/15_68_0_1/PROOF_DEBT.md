# 15.68.0.1 integration

This item is a source-facing recall of the canonical target cohomology spectral sequence in
`ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Target`.  It deliberately defines no
parallel chapter-local package: the owner already retains the filtered complex, the original
sequence, the renumbered `E_2` sequence, and their relation.

## Recalled API and design reason

| API | Why 15.68.0.1 recalls it |
| --- | --- |
| `Target.Cohomology.existsSpectralSequence` | It is the exact representation-independent existence statement specialized to `M[0]` and `K.obj`; keeping the result existential avoids selecting spectral-sequence data in a chapter facade. |
| `Target.Cohomology.IsSpectralSequence.pageTwo` | It supplies the displayed formula `Ext^i_R(M,H^j(K))` from the canonical renumbering rather than from a second chapter-owned page predicate. |
| `Target.Cohomology.IsSpectralSequence.bounded` | It isolates the `D^-`/`D^+` hypothesis used by the source statement and avoids installing boundedness as a local instance. |
| `Target.Cohomology.IsSpectralSequence.realizesViaRenumbering` | It records that the retained filtered complex realizes total Ext while preserving the original-to-renumbered index comparison. |
| `Target.Cohomology.IsSpectralSequence.convergesAfterRenumbering` | It is the final textbook convergence view when only the displayed `E_2` sequence matters. |

The explicit import of `DerivedCategory.Bounded.Homology` owns the `D^+` wrapper used by the
source-facing specialization.  The facade contains no theorem body and therefore has no local
proof unit or concrete-data debt.
