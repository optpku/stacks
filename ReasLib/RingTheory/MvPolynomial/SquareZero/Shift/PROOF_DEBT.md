# Square-zero shift: API design and proof debt

This leaf owns the explicit map and cokernel in Example 15.15.5 (`05GR`). It builds on the generic
square-zero quotient owner rather than retaining the former chapter-local polynomial and Finsupp
implementation.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `MvPolynomial.SquareZero.Shift.Ring` | 5/5 | The source uses the countable specialization `σ := ℕ`; a transparent abbrev keeps all quotient and augmentation APIs definitionally available. | concrete data, no proof debt |
| `MvPolynomial.SquareZero.Shift.Free` | 5/5 | `ℕ →₀ Ring k` is Mathlib's canonical countably generated free module. An abbrev avoids a wrapper basis or duplicate module instances. | concrete data, no proof debt |
| `MvPolynomial.SquareZero.Shift.generator` | 5/5 | This is the countable view of the generic square-zero generator, retained to make the displayed shift formula readable. | concrete data, no proof debt |
| `MvPolynomial.SquareZero.Shift.family` | 5/5 | The source explicitly specifies `e_i - x_i e_{i+1}`. Keeping the family as data makes both the map and later coordinate computations reuse one formula. | concrete data, no proof debt |
| `MvPolynomial.SquareZero.Shift.map` | 5/5 | `Finsupp.linearCombination` is the canonical linear extension of the displayed basis family; no hand-built support recursion or chosen basis equivalence is introduced. | concrete data, no proof debt |
| `MvPolynomial.SquareZero.Shift.Cokernel` | 5/5 | The ordinary quotient by `LinearMap.range` is the canonical cokernel carrier in the module category. The abbrev keeps quotient maps and instances directly usable. | concrete data, no proof debt |
| `MvPolynomial.SquareZero.Shift.map_single` | 5/5 | This is the stable computation rule for the map on a basis term and prevents consumers from unfolding `linearCombination`. | `:= sorry` |
| `MvPolynomial.SquareZero.Shift.ring_isAutoAssociated` | 5/5 | Auto-association is canonical for the fixed countable quotient, so it is registered as an instance for the universal-injectivity criterion. | `:= sorry` Prop-valued instance |
| `MvPolynomial.SquareZero.Shift.injective` | 5/5 | Injectivity is kept atomic because it is consumed independently of universal injectivity and non-splitting. | `:= sorry` |
| `MvPolynomial.SquareZero.Shift.universallyInjective` | 5/5 | This names the exact tensor-stable property of the explicit map, reusing the projective-map criterion over an auto-associated ring. | `:= sorry` |
| `MvPolynomial.SquareZero.Shift.quotientMapByMaximalIdeal_bijective` | 4/5 | The residue comparison is stated for the canonical quotient map of the named linear map; it avoids choosing coordinate equivalences or a residue-field inverse in the public surface. | `:= sorry` |
| `MvPolynomial.SquareZero.Shift.not_surjective` | 5/5 | Non-surjectivity is separated from non-splitting because the two negative conclusions are used by different module-theoretic consequences. | `:= sorry` |
| `MvPolynomial.SquareZero.Shift.not_split` | 5/5 | The statement quantifies over a possible retraction rather than defining a chosen obstruction functional. It is the exact source conclusion for the explicit injection. | `:= sorry` |
| `cokernel_flat` / `cokernel_countablyGenerated` | 5/5 | These positive cokernel properties are atomic class propositions and can be installed locally by downstream proofs without unpacking a conjunction. | `:= sorry` |
| `cokernel_not_projective` / `cokernel_not_mittagLeffler` | 5/5 | The two failures are stated separately because projectivity and Mittag-Lefflerness have distinct downstream APIs; the latter follows from the countably generated flat criterion. | `:= sorry` |

The six concrete declarations `Ring`, `Free`, `generator`, `family`, `map`, and `Cokernel` only
need `[CommRing k]`; the field hypothesis is introduced only for the source's ring and
module-theoretic properties. This keeps the displayed linear map reusable over arbitrary
commutative coefficient rings. The axiom audit of all six data declarations contains only
`propext`, `Classical.choice`, and `Quot.sound`, never `sorryAx`. No local notation or local
module-instance reconstruction is needed.

## Exact proof-unit manifest

All deferred declarations are in `ReasLib/RingTheory/MvPolynomial/SquareZero/Shift.lean` and have
bodies exactly `:= sorry`.

1. `MvPolynomial.SquareZero.Shift.map_single` -- evaluate `Finsupp.linearCombination` on a
   singleton basis term.
2. `MvPolynomial.SquareZero.Shift.ring_isAutoAssociated` -- use a generator torsion radical as
   the weak-association witness for the local square-zero quotient.
3. `MvPolynomial.SquareZero.Shift.injective` -- solve the lower-triangular coordinate recursion.
4. `MvPolynomial.SquareZero.Shift.universallyInjective` -- apply the projective-map criterion for
   auto-associated rings.
5. `MvPolynomial.SquareZero.Shift.quotientMapByMaximalIdeal_bijective` -- reduce the shift modulo
   the maximal ideal, where all generators vanish.
6. `MvPolynomial.SquareZero.Shift.not_surjective` -- use nonzero finite products of distinct
   generators to obstruct a preimage.
7. `MvPolynomial.SquareZero.Shift.not_split` -- derive the incompatible recurrence forced by a
   hypothetical retraction.
8. `MvPolynomial.SquareZero.Shift.cokernel_flat` -- use universal injectivity of the inclusion.
9. `MvPolynomial.SquareZero.Shift.cokernel_countablyGenerated` -- descend the countable basis
   through the quotient map.
10. `MvPolynomial.SquareZero.Shift.cokernel_not_projective` -- turn a projective cokernel into a
    splitting of the injection.
11. `MvPolynomial.SquareZero.Shift.cokernel_not_mittagLeffler` -- apply the countably generated
    flat Mittag-Leffler/projective criterion.

The former chapter implementation contained complete proofs of the displayed map computation,
auto-association, triangular injectivity, reduction modulo the maximal ideal, non-surjectivity, and
the non-splitting obstruction.  Those arguments should be migrated intact to the explicit data
owners above.  Universal injectivity and the four cokernel properties are short canonical
consequences of that core plus the projective-map and countably-generated-flat criteria; their
separate rows record API factorization rather than independent source-level gaps.
