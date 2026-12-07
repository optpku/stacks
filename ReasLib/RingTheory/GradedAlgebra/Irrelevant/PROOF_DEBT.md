# Proof Debt: The Irrelevant Ideal

The only concrete datum in this leaf is
`HomogeneousIdeal.irrelevantMaximalSpectrum`; its ideal is definitionally the
irrelevant ideal and its deferred dependency is only the Prop-valued proof of
maximality.  All other deferred declarations are Prop-valued views of Mathlib's
canonical grading, ideal, and spectrum objects.

| Proof unit | Required mathematical content |
|---|---|
| `Ideal.IsHomogeneous.minimalPrime` | Show that a minimal prime over a homogeneous ideal is homogeneous. |
| `Ideal.isHomogeneous_of_mem_minimalPrimes` | Specialize minimal-prime homogeneity to the zero ideal. |
| `GradedAlgebra.finiteType_of_degreeZeroEquiv` | Transport finite type from the degree-zero piece across the given algebra equivalence. |
| `HomogeneousIdeal.span_le_irrelevant` | Use positive-degree homogeneous membership and `Ideal.span_le` to place every generator in the irrelevant ideal. |
| `HomogeneousIdeal.adjoin_eq_top_iff_irrelevant_le_span` | Prove the graded induction criterion relating algebra generation to containment of the irrelevant ideal. |
| `HomogeneousIdeal.adjoin_eq_top_iff_span_eq_irrelevant` | Combine the containment criterion with `span_le_irrelevant`. |
| `HomogeneousIdeal.eq_zero_of_mem_of_irrelevant_eq_bot` | Reuse Mathlib's positive-degree membership in the irrelevant ideal; the theorem is promoted because every zero-irrelevant induction needs the same vanishing step. |
| `HomogeneousIdeal.irrelevant_isMaximal` | Identify the quotient by the irrelevant ideal with the field-valued degree-zero piece. |
| `HomogeneousIdeal.irrelevant_isMaximal_of_degreeZeroEquiv` | Transport maximality along the degree-zero algebra equivalence. |
| `Ideal.IsHomogeneous.le_irrelevant` | Show a proper homogeneous ideal has no nonzero degree-zero component over a field. |
| `Ideal.IsHomogeneous.le_irrelevant_of_degreeZeroEquiv` | Transport the preceding containment along the degree-zero algebra equivalence. |
| `HomogeneousIdeal.minimalPrime_le_irrelevant` | Apply homogeneity and properness to a minimal prime. |
| `HomogeneousIdeal.minimalPrime_le_irrelevant_of_degreeZeroEquiv` | Transport the minimal-prime containment along the degree-zero algebra equivalence. |

The vanishing theorem is deliberately generic in an `AddSubmonoidClass` grading and assumes only
`GradedRing 𝒜`.  It is not tied to a direct-sum module, a K0 class, or a chosen polynomial-ring
presentation, so downstream Hilbert arguments import this leaf instead of retaining an unnamespaced
chapter helper.
