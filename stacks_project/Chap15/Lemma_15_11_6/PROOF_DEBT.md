# Lemma 15.11.6 API rationale

This file is a tagged recall of `ReasLib/RingTheory/Henselian/PairCriteria.lean` and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Ideal.HenselianPairCriteria.tfae` | Preserves the textbook five-way statement as one canonical TFAE package. |
| `henselian_iff_etaleLift` | Gives a direct two-way rewriting API for quotient-section arguments without indexing into a TFAE list. |
| `henselian_iff_finiteIdempotentLifting` | Keeps the finite-algebra criterion separate because it has weaker quantified targets than the integral criterion. |
| `henselian_iff_integralIdempotentLifting` | Supplies the criterion used by integral-closure arguments without conflating it with the finite case. |
| `henselian_iff_gabber` | Provides the named polynomial criterion for direct rewriting. |
| `Ideal.SatisfiesGabberRootCriterion.henselianRing` | One-way method form avoids unpacking an equivalence when only construction of the Henselian predicate is needed. |
| `idempotentMap_bijective` | Exposes the identity-algebra specialization used by quotient-idempotent arguments. |
| `Ideal.SatisfiesGabberRootCriterion.existsUnique` | Keeps the uniqueness consequence fine-grained rather than forcing callers through the full TFAE. |

The former chapter abbreviations were definitional aliases of these declarations. Only the TFAE
alias had repository consumers; those calls now import and use the owner directly. The other
three aliases had no consumers, so retaining them would add global names without a compatibility
need. No local notation or local instances are introduced by this recall block.
