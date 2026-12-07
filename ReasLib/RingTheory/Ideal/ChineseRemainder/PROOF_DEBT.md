# Chinese remainder API proof debt

## Owner

`ReasLib.RingTheory.Ideal.ChineseRemainder` owns the finite-family interface
for Lemma 10.15.4 (Stacks tag `00DT`).  The namespace is deliberately
`Ideal.ChineseRemainder`: `prod_eq_iInf` and `quotientProdEquiv` are short at
the use site while remaining unambiguous, and no chapter namespace is needed.

## API choices

- `prod_eq_iInf` keeps the source's indexed finite family and is the smallest
  bridge over Mathlib's `Ideal.prod_eq_iInf_of_pairwise_isCoprime`.  It is
  stated over a `CommSemiring`, the weakest layer of the Mathlib primitive;
  only the quotient equivalences require a `CommRing`.  The family is a
  function rather than a bespoke structure, so existing
  `Pairwise (IsCoprime on I)` hypotheses pass directly.
- The intersection-form equivalence remains owned directly by Mathlib as
  `Ideal.quotientInfRingEquivPiQuotient`; ReasLib deliberately does not add a
  synonym for it.
- `quotientProdEquiv` packages the common product presentation used by the
  chapter.  Its non-Prop data is built from Mathlib's theorem directly; the
  deferred statements are only the equality/application laws.
- The source keeps its old root names as thin compatibility declarations so
  existing chapter consumers can migrate independently.  New code should
  import this leaf and use the namespace-qualified owner APIs.

## Deferred proofs

The definitions have explicit data and do not import any `stacks_project`
module.  Each statement-stage placeholder is a separate proof unit:

| Proof unit | File | Role |
|---|---|---|
| `Ideal.ChineseRemainder.prod_eq_iInf` | `ReasLib/RingTheory/Ideal/ChineseRemainder.lean` | Canonical product/intersection equality. |
| `Ideal.ChineseRemainder.quotientProdEquiv_apply_mk` | `ReasLib/RingTheory/Ideal/ChineseRemainder.lean` | Evaluation law for the concrete equivalence. |
| `chinese_remainder_prod_eq_iInf` | `stacks_project/Chap10/Lemma_10_15_4_Chinese_remainder.lean` | Source-facing `CommRing` specialization. |
| `chinese_remainder_quotient_pi_ring_equiv_apply_mk` | `stacks_project/Chap10/Lemma_10_15_4_Chinese_remainder.lean` | Evaluation law for the compatibility name. |

`Ideal.ChineseRemainder.quotientProdEquiv` and its source-facing compatibility
definition contain concrete equivalence data and therefore are not proof
units.  Their data side is audited with `#print axioms`.
