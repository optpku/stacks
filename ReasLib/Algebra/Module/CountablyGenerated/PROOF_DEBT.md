# Proof Debt: Countably Generated Modules

The public predicates contain only explicit propositions about spans, countability, independence,
and suprema. No theorem in this directory chooses a public module, submodule, decomposition, or
index set as non-`Prop` data. The `DecidableEq` parameters on the `DirectSum.Decomposition` and
`DirectSum.IsInternal` companion APIs are required by those Mathlib owners; the canonical
`iSupIndep` theorem does not expose them.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Basic` | span characterizations, `CountablyGenerated.isDirectSum_iff`, `isDirectSumOfCountablyGenerated_iff`, and `isDirectSumOfCountablyGenerated_iff_isDirectSum` | Unfold the predicates and replace `DirectSum.IsInternal` by Mathlib's `iSupIndep` and spanning characterization. |
| `Submodule` | `sup`, `iSup`, `iSup_subtype`, `countablyGenerated_iff_subtype` | Combine countable spanning sets and compare the subtype span with the ambient submodule. |
| `Operations` | finite, quotient-map, equivalence, and both canonical and compatibility one-summand closure APIs | Transport countable spanning families and independent decompositions along the corresponding linear maps and equivalences. |
| `BaseChange` | module base change and both canonical and compatibility decomposition base change | Map spanning families through pure tensors and transport independent sums through scalar extension. |
| `BaseChange/Submodule` | finite/countable tensor support, `baseChange`, `exists_le_baseChange` | Extract finite right supports of tensors, take a countable union, and use monotonicity of `Submodule.baseChange`. |
| `BaseChange/DirectSum` | countable subfamily support and enlargement | Use the constructive decomposition only in the compatibility layer; iterate countable enlargements and identify the resulting base change with a subfamily supremum. |
