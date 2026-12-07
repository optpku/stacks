# Integral base change for pair Henselization: API design and proof debt

This leaf owns the concrete tensor comparison and the `0DYE` assertion that it is bijective under
integral base change with the specified zero-locus condition.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `pairOfIdeal_henselizationRing_comp_algebra` | 5/5 | The target Henselization has the canonical composite `A -> B -> B^h` algebra structure. It is a global instance because every construction with this fixed tower must use that structure. | complete instance |
| `pairOfIdeal_henselizationRing_isScalarTower` | 5/5 | Records that the preceding composite algebra is definitionally the scalar tower expected by tensor-product APIs. The proof is the defeq pin `IsScalarTower.of_algebraMap_eq' rfl`. | complete instance |
| `henselizationRingMap_commutes` | 5/5 | Isolates the unit-naturality calculation needed to bundle the induced ring map as an `A`-algebra homomorphism. | `:= sorry` |
| `henselizationBaseChangeComparison` | 5/5 | The natural map `A^h tensor[A] B -> B^h` is the source's concrete datum. It is exposed as an `AlgHom`, with its two factors grouped by `Algebra.TensorProduct.productMap`, rather than hidden behind an isomorphism predicate. | complete forward map; deferred `commutes'` proof field |
| `henselizationBaseChangeComparison_bijective_of_isIntegral` | 5/5 | Bijectivity is the exact source claim and keeps the map independently usable before the inverse is chosen. `hIJ` and `hV` are explicit selected compatibility facts; integrality remains canonical algebra structure. | `:= sorry` |

The local left/right tensor algebra instances are documented definitional pins required by the
Mathlib tensor-product constructor; they do not enter the exported statements. The zero-locus
equality is retained verbatim rather than strengthened to ideal equality or weakened to an
unexplained radical condition.

No `AlgEquiv` is selected at statement stage. `AlgEquiv.ofBijective` would use the deferred
bijectivity theorem to choose a non-Prop inverse, causing concrete data to depend on `sorryAx`.
Once the bijectivity proof is filled, an equivalence is a mechanical derived API; until then the
canonical `AlgHom` plus `Function.Bijective` is both source-faithful and data-safe. Repository
search found no consumer of the former derived equivalence.

The `#print axioms` output for `henselizationBaseChangeComparison` may contain `sorryAx` only
through its proposition-valued `AlgHom.commutes'` field, supplied by
`henselizationRingMap_commutes`. Its non-Prop forward function is explicitly determined by the
two canonical Henselization maps.

## Exact proof-unit manifest

Both deferred declarations are in `ReasLib/RingTheory/Henselian/Pair/BaseChange.lean` and have
bodies exactly `:= sorry`.

1. `RingPairCat.henselizationRingMap_commutes` -- specialize naturality of the adjunction unit to
   the map of ideal pairs.
2. `RingPairCat.henselizationBaseChangeComparison_bijective_of_isIntegral` -- prove integral
   base-change invariance first for the mapped ideal and then transport across the equal target
   zero loci.
