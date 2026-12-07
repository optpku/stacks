# Lemma 15.21.1 API rationale

This chapter file is a tagged recall of canonical polynomial division results and has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Polynomial.Monic.exists_eq_X_sub_C_mul_of_isRoot` | Returns the complementary monic factor existentially and in the source's left-linear-factor orientation, since no factor should be globally selected. |
| `Polynomial.mul_divByMonic_eq_iff_isRoot` | Exposes the computational division criterion underlying the factorization, useful when a caller already works with `divByMonic`. |
| `Polynomial.Monic.of_mul_monic_left` | Isolates propagation of monicity to the complementary factor, avoiding repetition of degree and leading-coefficient arguments. |

Root and monicity proofs remain explicit inputs. The facade creates no alternative division
operation or selected factor.
