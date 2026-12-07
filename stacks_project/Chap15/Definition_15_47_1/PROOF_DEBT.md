# Definition 15.47.1 integration

This entry is a pure recall of the canonical J-ring owner in
`ReasLib.RingTheory.Regular.JRing`. It introduces no chapter-local alias or proof debt.

## API reasons

| Recalled API | Design reason |
|---|---|
| `IsJ0Ring` | A class is the right owner because J-0 is canonical ring structure: Noetherianity together with existence of a nonempty open subset of the regular locus. |
| `IsJ1Ring` | A separate class records the strictly stronger canonical property that the regular locus is open, so consumers can request J-1 directly without unpacking J-0 data. |
| `IsJ2Ring` | The universe-polymorphic class owns the universal finite-type J-1 condition and avoids duplicating that quantification in every consumer. |
| `PrimeSpectrum.regularLocus` | The canonical spectrum-level set is shared by all three definitions; recalling it prevents a chapter-local duplicate with competing simplification behavior. |
| `isJ0Ring_iff_exists_nonempty_open_subset_regularLocus` | This theorem deliberately unbundles the J-0 class into the source's existential-open criterion for theorem use without weakening the class owner. |
| `isJ1Ring_iff_regularLocus_isOpen` | This equivalence exposes the precise topological content of J-1 while keeping the reusable property bundled as a class. |
| `isJ2Ring_iff_forall_finiteType_isJ1` | This equivalence exposes the finite-type universal property used by the text and keeps universe bookkeeping inside the canonical owner. |

Field and transfer instances belong to later proposition facades, not to this definition's dependency
surface.
