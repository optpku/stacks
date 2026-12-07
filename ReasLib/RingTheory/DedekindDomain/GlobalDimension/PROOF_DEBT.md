# Dedekind-domain global dimension

## API design

| API | Reuse | Design reason |
| --- | --- | --- |
| `IsDedekindDomain.idealProjective` | 5/5 | Isolates the ring-theoretic input that every ideal is projective. |
| `IsDedekindDomain.globalDimensionLEOne` | 5/5 | Registers the uniform projective-dimension bound as the canonical ring-level instance. |
| `IsDedekindDomain.injectiveDimension_le_one` | 5/5 | Numerical module view derived from the uniform global bound. |
| `IsDedekindDomain.ext_subsingleton` | 5/5 | Degree-uniform Ext view for all degrees at least two, not merely degree two. |

All four declarations are proposition-valued statement-stage proof units in
`ReasLib/RingTheory/DedekindDomain/GlobalDimension.lean`.  The instances install canonical facts;
they choose no ideal, module, resolution, or extension representative.
