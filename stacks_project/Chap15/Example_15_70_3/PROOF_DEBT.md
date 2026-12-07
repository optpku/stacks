# Example 15.70.3 integration

| Recalled API | Design reason |
| --- | --- |
| `ShiftedCohomology.Split.ofDedekindDomain` | Exact source-facing finite biproduct decomposition; the isomorphism remains under `Nonempty`. |
| `IsDedekindDomain.globalDimensionLEOne` | Canonical ring-level owner of the uniform homological bound. |
| `instHasInjectiveDimensionLE` | Transfers the global bound to module injective dimension through typeclass search. |
| `IsDedekindDomain.injectiveDimension_le_one` | Numerical view used by dimension-style statements. |
| `IsDedekindDomain.ext_subsingleton` | Uniform higher-Ext view valid in every degree at least two. |

No decomposition, interval, module, or Ext representative is selected in this facade; it contains
only recalls.
