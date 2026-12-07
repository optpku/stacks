# Etale-local polynomial factorization API

## API design reasons

| Declaration | Design reason |
|---|---|
| `Algebra.exists_etale_lift_factorization_of_monic_mod_ideal` | Owns the symmetric monic Hensel-style statement: the source polynomial and both reduced factors are monic, so the lifted factors can also be required monic. |
| `Algebra.exists_etale_factorization_lift_of_isUnit_leadingCoeff` | Separates the strictly weaker asymmetric hypothesis that only the first reduced factor has invertible leading coefficient.  Its conclusion deliberately omits lifted monicity, matching the actual assumption strength. |

Both theorems keep the ideal, polynomial, reduced factors, factorization equality, and coprimeness
proof explicit because these are the mathematical input data.  The etale target ring, its algebra
structure, quotient equivalence, and lifted factors occur under `Exists`: the lifting is
noncanonical, so returning a selected structure or equivalence as concrete data would introduce an
unjustified choice.

The quotient equivalence is an `AlgEquiv` over `A/I`, which records both the unchanged closed fiber
and scalar compatibility in one standard object.  The conclusion writes the two reduction
equalities separately so either lifted factor can be rewritten without unpacking a conjunction of
polynomial pairs.  No local instance or notation is introduced by the leaf; polynomial notation is
only opened for readable public types.

The two statements remain distinct because Example 15.9.7 proves the second theorem fails if its
unit-leading-coefficient hypothesis is removed.  Collapsing them into one over-strengthened API
would hide this sharp boundary.

## Proof-unit manifest

The following declarations in `ReasLib/RingTheory/Etale/PolynomialFactorization.lean` have body
exactly `:= sorry`:

- `Algebra.exists_etale_lift_factorization_of_monic_mod_ideal`;
- `Algebra.exists_etale_factorization_lift_of_isUnit_leadingCoeff`.

Both declarations are proposition-valued existential statements.  The leaf introduces no
concrete target ring, map, equivalence, polynomial, instance, or structure.
