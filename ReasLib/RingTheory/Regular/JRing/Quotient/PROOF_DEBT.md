# Proof debt: quotient criteria for J-rings

## API design

| Declaration | API reason |
|---|---|
| `IsJ1Ring.iff_regularPoint_zeroLocus` | Keeps the exact regular-point trace criterion as a reusable equivalence.  The ambient open set is quantified explicitly because it depends on the selected point; no neighborhood is chosen as public data. |
| `IsJ1Ring.of_primeQuotient_isJ0` | Exposes the frequently used prime-quotient consequence separately, so consumers do not reconstruct it from the pointwise trace criterion. |

`IsNoetherianRing R` is retained explicitly because both source clauses are criteria for a
Noetherian ring.  The family `forall p, IsJ0Ring (R / p)` is an ordinary hypothesis rather than a
typeclass input: it varies with `p` and must not pollute instance search.  This leaf owns only
proposition-valued theorems and introduces no quotient representatives or neighborhood data.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `IsJ1Ring.iff_regularPoint_zeroLocus` | `ReasLib/RingTheory/Regular/JRing/Quotient.lean` | Compare openness of the regular locus with open traces on the closure `zeroLocus p.asIdeal` of each regular point. |
| `IsJ1Ring.of_primeQuotient_isJ0` | `ReasLib/RingTheory/Regular/JRing/Quotient.lean` | Apply the trace criterion and transport the nonempty regular open supplied by each prime quotient through the quotient-spectrum homeomorphism. |

