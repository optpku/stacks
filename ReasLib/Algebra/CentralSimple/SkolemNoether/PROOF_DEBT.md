# Proof Debt: Skolem-Noether

The public API returns conjugating units existentially and never installs a
chosen unit or conjugation equivalence globally. Existing complete corollaries
consume the main existential theorem.

## Public API design

| Declaration | Role and design reason | Status |
| --- | --- | --- |
| `CSA.skolemNoether` | Uses map-level equality `f = conj(x) ∘ g`, the compositional form needed by algebra-homomorphism arguments. The conjugating unit is existential because it is not canonical. | Main `074Q` proof remains a hole. |
| `CSA.autInner` | Specializes map-level conjugacy to an algebra automorphism and returns equality with the bundled conjugation automorphism. | Proof present, derived from `skolemNoether`. |
| `CSA.autInner_apply` | Gives the concrete formula `x * a * x⁻¹` for the canonical conjugation action. | Proof complete; computational companion to `autInner`. |
| `CSA.algEquiv_isInner` | Presents the source-facing pointwise innerness statement tagged `074R`, avoiding coercion and composition manipulation at call sites. | Proof present, derived from `autInner` and `autInner_apply`. |
| `CSA.matrix_algEquiv_isInner` | Specializes innerness to full matrix algebras, including the zero-size subsingleton case. | Proof complete; no selected conjugating matrix is exported. |

The map-level, bundled-equivalence, and pointwise forms are all retained
because they serve different consumers. They share one existential unit and
do not define competing automorphism data.

## Remaining proof units

The following proof scripts in
`ReasLib/Algebra/CentralSimple/SkolemNoether.lean` still contain `sorry`.

1. `CSA.endomorphism_ring_isCentral_of_central` (private)
2. `CSA.moduleEnd_isCentral` (private)
3. `CSA.tensor_twist_isScalarTower` (private)
4. `CSA.tensor_twist_tmul_smul_apply` (private)
5. `CSA.tensor_twist_includeRight_apply` (private)
6. `CSA.intertwiner_to_conjugating_unit` (private)
7. `CSA.skolemNoether` (public, tag `074Q`)

All six private holes are proof infrastructure for the explicit tensor-twist
module model. No module action, linear equivalence, or unit is defined by
`sorry`; the only unit in the public conclusion is under a genuine existential.
