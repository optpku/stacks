# Proof Debt: Quotients of Quasi-Regular Sequences

This leaf introduces no data, instances, or choices.  Its three deferred units are
Prop-valued stability statements for explicit quotient modules and mapped sequences.

| Proof unit | Required mathematical content |
|---|---|
| `RingTheory.Sequence.IsQuasiRegular.head_quotient` | Compare the associated-graded map after removing the first sequence element with the corresponding principal quotient. |
| `RingTheory.Sequence.IsQuasiRegular.head_quotient_ofList` | Keep the same head-quotient result in the explicit `Ideal.ofList [r]` carrier used by recursive quotient arguments; this is a bridge, not a second quotient owner. |
| `RingTheory.Sequence.IsQuasiRegular.quotient_of_append` | Iterate the head quotient construction along an arbitrary prefix and flatten the resulting quotient. |
| `RingTheory.Sequence.IsQuasiRegular.tail_quotient` | Rewrite a list as `rs.take i ++ rs.drop i` and apply `quotient_of_append`. |
