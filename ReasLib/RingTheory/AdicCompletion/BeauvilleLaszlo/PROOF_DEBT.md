# Explicit Beauville-Laszlo counterexamples

The quotient presentations and distinguished elements in `Counterexample.lean` are concrete data.
The five 0BNU conclusions are separate Prop statements with bodies exactly `:= sorry`:

- `firstBeauvilleLaszloCounterexample_fPowerTorsionToExtension_not_injective`
- `secondBeauvilleLaszloCounterexample_fPowerTorsionToExtension_not_surjective`
- `firstBeauvilleLaszloCounterexample_not_glueing_pair`
- `firstBeauvilleLaszloCounterexample_completion_not_flat`
- `secondBeauvilleLaszloCounterexample_completion_not_flat`

The relation families, generated ideals, quotient rings, and distinguished elements are not
proof placeholders and have been checked with `#print axioms`.
