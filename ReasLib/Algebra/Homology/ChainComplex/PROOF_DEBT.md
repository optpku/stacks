# Proof Debt: Chain-Complex Support Bounds

The support owner stores no computational data.  Its only deferred fact is the order-theoretic
transport of an upper support bound.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `ChainComplex/Bounded` | `ChainComplex.IsBoundedLE.of_le` | Unpack the strict-degree vanishing condition and compose `d ≤ e` with `e < n` to obtain `d < n`. |
