# Local flatness criteria: proof debt

The local-criterion API is split by mathematical input: ideal-tensor injectivity in the parent
leaf, `Tor₁` formulations in `Tor.lean`, and closed-fiber linear-map consequences in
`ClosedFiber/Injective.lean` and `ClosedFiber/Cokernel.lean`. The closed-fiber consequences are
proved; the remaining three unfinished units are proposition-valued theorems.

## Exact proof-unit manifest

The following declarations still have bodies exactly `:= sorry`:

| Owner file | Declaration | Remaining argument |
| --- | --- | --- |
| `LocalCriterion.lean` | `Module.Flat.of_quotient_flat_of_ideal_tensorMul_injective` | Apply the local flatness criterion using injectivity of the ideal multiplication map and flatness of the quotient module. |
| `Tor.lean` | `Module.Flat.of_isZero_tor_one_residueField` | Convert residue-field `Tor₁` vanishing into the injectivity input of the local criterion. |
| `Tor.lean` | `Module.Flat.of_quotient_flat_of_isZero_tor_one` | Identify quotient `Tor₁` vanishing with injectivity of ideal tensor multiplication, then use the quotient-flat criterion. |

The theorem signatures keep only canonical ring/module structures as instances. The ideal,
properness proof, `Tor₁` vanishing, quotient flatness, and closed-fiber injectivity remain explicit
arguments because they are selected hypotheses rather than globally canonical data.
