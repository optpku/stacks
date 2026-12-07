# Proof Debt: Open Covers by Two Opens

`Pair.lean` introduces one explicit datum and one proposition-valued proof unit. The family
`TopologicalSpace.OpenCover.pair U V` is defined by cases on `Bool` and contains no choice or
deferred proof.

The following theorem body is exactly `:= sorry`:

1. `TopologicalSpace.OpenCover.pair_isOpenCover`
