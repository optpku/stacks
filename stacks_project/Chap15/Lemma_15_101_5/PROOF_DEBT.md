# API Rationale: Lemma 15.101.5

| Recalled API | Design reason |
|---|---|
| `Ideal.PowerQuotient.Iso.nonempty_completionEquiv_of_stagewise` | The source-facing conclusion returns a nonempty equivalence: existence is sufficient and no arbitrary compatible family or completion isomorphism is chosen globally. |
| `Ideal.PowerQuotient.Iso.nonempty_limit_of_stagewise` | This intermediate theorem isolates the Mittag-Leffler step that turns merely stagewise equivalences into a compatible point of the inverse-limit system. |
| `Ideal.PowerQuotient.Iso.system_isMittagLeffler` | Stabilization is a reusable property of the isomorphism system, independent of the final completion comparison. |
| `Ideal.PowerQuotient.Iso.limitComparison` | The canonical map from compatible quotient-stage equivalences to completion equivalences is exposed as data for pointwise and naturality arguments. |
| `Ideal.PowerQuotient.Iso.limitComparison_bijective` | Bijectivity is separated from the map so callers can use injectivity or surjectivity without selecting an inverse. |
| `Ideal.PowerQuotient.Iso.stage` | The stage object records linear equivalences over the exact positive ideal-power quotient ring. |
| `Ideal.PowerQuotient.Iso.system` | The sequential system bundles reduction of stage equivalences and owns all transition coherence. |

The API deliberately separates stagewise existence, compatible-limit existence, and the final
completion equivalence.  This reflects the actual proof dependencies and prevents the high-level
theorem from hiding the Mittag-Leffler mechanism needed by other applications.
