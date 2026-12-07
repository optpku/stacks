# Packing foundation provenance

The Euclidean volume proof is adapted from Yuanhe Zhang, Jason D. Lee, Fanghui Liu,
`YuanheZ/lean-stat-learning-theory`, `SLT/CoveringNumber.lean`, fixed commit
`d0f506f0a695018265dccb33bcb05e2f5ca1c876` (Apache-2.0).

- Source: <https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean>
- Source SHA256: `af1c7ca87ea6d2ceb0b592c5ed594ba8799c9162c55307fa3d093f26c095d4ed`.
- License SHA256: `4de930b76b7b4c78953ea8e0783b7e54ee71d1275769896c6e4b124cff23ef70`.
- The original copyright and author notice are retained in the adapted modules.
- A full copy of the upstream Apache-2.0 license is in this directory as `LICENSE`.

The absorbed closure is the disjoint-half-ball/Euclidean-volume packing argument
(original lines 311–493). Statistical learning, probability mass functions,
variance, L1 covering, and Lipschitz-application code are not imported.

Changes from the source:

1. `Metric.IsSeparated`, `Metric.IsCover`, `Metric.coveringNumber`,
   `Metric.externalCoveringNumber`, and `Metric.maximalSeparatedSet` are canonical
   Mathlib data. No duplicate global SLT predicates or invariants are installed.
2. The source's **external** `coveringNumber` is not renamed to Mathlib's
   **internal** covering number. The final internal bound is proved directly
   using a maximal separated subset of the very set being covered.
3. Radii use `ℝ≥0` in the canonical API, with a real-radius wrapper. Separation
   stays strict; coverings remain by closed balls.
4. Positive-dimensional Euclidean counting is complemented by an independent
   subsingleton proof for an empty coordinate index.
5. An orthonormal-coordinate linear isometry transports the theorem to every
   finite-dimensional real inner-product space, including dimension zero and
   balls with arbitrary center.
6. Finite-cardinality views and the subgroup-ball consumers are new, fully proved
   adapters. They assume no height pairing or unproved rank comparison.

Mathlib is pinned to `d1ddae43a4db43e0acf2d9d9e18b54037dbe3ea0`, Lean
`v4.33.0-rc1`. Relevant Mathlib definitions retain their upstream ownership and
license; this delivery imports them rather than copying them.

Mathematical contract: the standard volumetric proof in Vershynin,
*High-Dimensional Probability*, Section 4.2. The intended arithmetic consumers
are the proof-plan U-22 (UML-04, Lemme 6.1) and DGH Proposition 8.1. Construction
of the canonical-height real inner-product space, torsion quotient, and rank
comparison remains separate work and is not claimed by these modules.

Coordinator compatibility refinement: replaced a renamed ENat helper by the canonical coe-toNat inequality and a cast proof; identical sources compiled on Lean 4.32 and 4.33rc1.
