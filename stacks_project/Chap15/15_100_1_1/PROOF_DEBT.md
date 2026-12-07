# API Rationale: Equation 15.100.1.1

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.comparisonApp` | The objectwise morphism is the computational interface used for rewriting a concrete pair `(K, M)` and for attaching `IsIso` instances under later finiteness hypotheses. |
| `CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.comparison` | The bifunctor transformation is the coherent owner datum: it records naturality in both derived arguments once instead of asking every component theorem to re-prove it. |

The natural transformation owns the construction, while `comparisonApp` is a deliberately exposed
component view.  This separation lets functorial arguments use the bundled map and pointwise proofs
use a morphism with explicit endpoints.  Neither API chooses an inverse; invertibility is supplied by
the independent criteria recalled in Lemma 15.100.2.
