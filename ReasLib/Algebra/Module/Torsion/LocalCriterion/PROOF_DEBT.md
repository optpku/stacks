# Maximal-local torsion-freeness: API design and proof debt

## API design reason

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Module.IsTorsionFree.iff_atPrime_maximal` | 5/5 | The iff uses Mathlib's canonical `Localization.AtPrime` and `LocalizedModule.AtPrime` models, so callers do not supply localization rings or comparison maps.  Maximal ideals are quantified explicitly because they are the local test data. | `:= sorry` |

No module finiteness or ring Noetherianity is required.  The domain hypothesis is exactly what
allows localized torsion-freeness to use the ordinary nonzero-scalar formulation.  The local
`[m.IsMaximal]` binder is canonical evidence attached to each quantified ideal and does not install
a global maximal ideal.

## Exact proof-unit manifest

`Module.IsTorsionFree.iff_atPrime_maximal` is declared in
`ReasLib/Algebra/Module/Torsion/LocalCriterion.lean` with body exactly `:= sorry`.  Localize in the
forward direction; in the reverse direction use `eq_zero_of_localization_maximal` and
`Module.IsTorsionFree.of_smul_eq_zero`.
