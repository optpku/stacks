# Finite-free residue-field realizations

| API | Role | Design reason |
| --- | --- | --- |
| `Ideal.ResidueField.exists_finiteFree_realization` | canonical existence theorem | The prime `p`, target field `L`, and finite-dimensional algebra structure are the mathematical inputs. The output retains the concrete finite-free algebra, the extended prime, its lying-over proof, and the residue-field `AlgEquiv`; none of these dependencies are replaced by a weaker anonymous package. Namespacing absorbs the residue-field context while keeping the source theorem's quantifiers intact. |

The source genuinely asserts existence, so the theorem remains Prop-valued and `:= sorry` does not
define a public chosen algebra.  Consumers destruct the witness locally and use the displayed
prime and equivalence specifications.

## Proof-unit manifest

| Declaration | File | Proof status |
| --- | --- | --- |
| `Ideal.ResidueField.exists_finiteFree_realization` | `ReasLib/RingTheory/LocalRing/ResidueField/FiniteFree.lean` | `:= sorry` |
| `exists_finiteFree_with_prime_extendedIdeal_and_residueField_equiv` | `stacks_project/Chap10/Lemma_10_159_3.lean` | source-facing bridge, `:= sorry` |
