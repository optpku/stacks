# Example 15.40.2 API rationale

This file is a tagged recall of two coherent formally-smooth examples and has no independent proof
units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `PurelyInseparableSmoothLocal.isLocalRing` | Installs locality of the fixed hypersurface localization independently of its smoothness and field properties. |
| `PurelyInseparableSmoothLocal.smooth` | Records smoothness of the chosen ground-field algebra as the algebraic core of the example. |
| `PurelyInseparableSmoothLocal.isGeometricallyRegular` | Exposes the geometric-regularity consequence separately for consumers that do not use formal smoothness. |
| `PurelyInseparableSmoothLocal.residueField_isPurelyInseparable` | States the contrasting residue-field property that makes the example mathematically informative. |
| `PurelyInseparableSmoothLocal.formallySmoothForAdic` | Records maximal-ideal-adic formal smoothness on the same fixed local algebra without rebuilding it from the smooth theorem downstream. |
| `RatFunc.PowerSeriesShift.map` | Exposes the concrete rational-function localization lift of the polynomial shift as data. |
| `RatFunc.PowerSeriesShift.map_X` | Gives the defining formula on the rational-function generator, characterizing the map without unfolding localization. |
| `RatFunc.PowerSeriesShift.formallySmoothForAdic` | States adic formal smoothness of the named shift under perfect-closure assumptions. |

The two examples share only their formal-smoothness conclusion, so their concrete maps and ring
structures remain in separate namespaces. No denominator proof or inverse map is exported.
