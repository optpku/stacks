# Proof debt: extended fixed-point ideals with invertible group order

The extension ideal and canonical quotient map are explicit data owned by
`ReasLib.RingTheory.Invariant.FixedPoints.IdealQuotient`.  This leaf records the
extension-contraction formula and the three map properties; it introduces no chosen inverse map.

| Declaration | Proof body | Status |
| --- | --- | --- |
| `FixedPoints.Quotient.comap_ideal_eq_of_isUnit_card` | `:= sorry` | pending |
| `FixedPoints.Quotient.map_injective_of_isUnit_card` | `:= sorry` | pending |
| `FixedPoints.Quotient.map_surjective_of_isUnit_card` | `:= sorry` | pending |
| `FixedPoints.Quotient.map_bijective_of_isUnit_card` | `:= sorry` | pending |

The contraction proof uses the already-owned orbit-power identity and coefficient cancellation.  It
does not assume extension-contraction for arbitrary finite actions; invertibility of `Nat.card G` is
the essential extra hypothesis.
