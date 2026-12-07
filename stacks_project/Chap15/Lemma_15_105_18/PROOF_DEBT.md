# API Rationale: Lemma 15.105.18

| Recalled API | Design reason |
|---|---|
| `typed specialization of HasWeakDimensionLE.one_tfae` | The source check packages all five characterizations of weak dimension at most one. |
| `Ideal.flat_of_fg_flat` | Flatness of finitely generated ideals extends to arbitrary ideals through directed colimits. |
| `Ring.LocallyValuation` | The named predicate bundles the valuation property of every prime localization. |
| `Ring.LocallyValuation.iff_ideals_flat` | This equivalence connects the local valuation condition with flatness of all ideals. |
| `Ring.LocallyValuation.submodule_flat` | The local criterion directly yields flatness of submodules of flat modules. |
| `HasWeakDimensionLE.ideal_flat` | Weak dimension one projects to flatness of any ideal. |
| `HasWeakDimensionLE.submodule_flat` | The companion projection gives the more general submodule-of-flat conclusion. |
| `HasWeakDimensionLE.one_iff_fg_ideals_flat` | Checking finitely generated ideals is exposed as the smallest algebraic test. |
| `HasWeakDimensionLE.one_iff_locallyValuation` | The localization characterization is the canonical bridge to valuation-ring arguments. |

The TFAE theorem mirrors the source, while atomic equivalences and projections are better rewriting
and inference interfaces.  `LocallyValuation` is a proposition rather than selected valuation data,
and the product of local domain/valuation instances appears only inside its characterization.
