# Local adic lifting criteria: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.MaximalIdealAdic.HasSquareZeroLifts` | Packages the admissible local square-zero lifting tests into one reusable Prop without selecting lifts. |
| `RingHom.MaximalIdealAdic.HasSmallExtensionLifts` | Isolates the smaller test class used by the Noetherian criterion. |
| `RingHom.MaximalIdealAdic.HasSquareZeroLifts.hasSmallExtensionLifts` | Exposes the unconditional restriction from all admissible square-zero extensions to small extensions. |
| `RingHom.MaximalIdealAdic.hasSquareZeroLifts_of_hasSmallExtensionLifts` | Records that the converse uses precisely a local map and a Noetherian target. |
| `RingHom.MaximalIdealAdic.formallySmooth_iff_hasSquareZeroLifts` | Identifies the canonical maximal-ideal-adic predicate with the full local lifting criterion. |
| `RingHom.MaximalIdealAdic.formallySmooth_iff_hasSmallExtensionLifts` | Gives the Noetherian small-extension test used by source-facing arguments. |

The two lifting conditions are explicit predicates, not typeclasses: a caller
may compare several maps and several test universes at once, and none is a
canonical ambient instance. Each lift remains existential proof content inside
`Prop`; the API does not choose a lifting operation.

The predicates are universe-polymorphic in both test rings. The two equivalence
theorems specialize those universes to `0`, matching the `Type*` test object in
the underlying topological formal-smoothness class instead of pretending that
the present implementation proves universe-parametric equivalence.

The closed-point and residue-field compatibility data are derived from the
extension map and the lifting square. This keeps theorem-produced local-ring
instances and comparison maps out of the public parameters.

## Exact proof-unit manifest

The following four declarations in
`ReasLib/RingTheory/Smooth/Adic/LocalLifting.lean` have bodies exactly
`:= sorry`:

1. `RingHom.MaximalIdealAdic.HasSquareZeroLifts.hasSmallExtensionLifts`
2. `RingHom.MaximalIdealAdic.hasSquareZeroLifts_of_hasSmallExtensionLifts`
3. `RingHom.MaximalIdealAdic.formallySmooth_iff_hasSquareZeroLifts`
4. `RingHom.MaximalIdealAdic.formallySmooth_iff_hasSmallExtensionLifts`

The two lifting predicates are concrete Prop definitions and contain no direct
proof placeholder. Their `#print axioms` output currently includes `sorryAx`
transitively through the imported proofs that the induced target ideal is
maximal and that a small extension supplies its local/square-zero structures.
Those dependencies fill Prop-valued law and instance fields; neither predicate
uses a placeholder to manufacture a ring homomorphism or a lift.
