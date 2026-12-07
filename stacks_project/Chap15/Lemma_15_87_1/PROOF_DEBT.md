# API Rationale: Lemma 15.87.1

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedLimit.RightDerived.isZero_of_one_lt` | Precise higher-derived-limit vanishing statement for degrees above one. |
| `CategoryTheory.DerivedLimit.Vanishes.inDegree_two` | Bundled degree-two vanishing bound consumed by generic unbounded derived-functor machinery. |
| `CategoryTheory.DerivedLimit.Milnor.singleIso` | Explicit Milnor two-term model isomorphism for a system concentrated in one degree. |
| `CategoryTheory.SequentialInverseSystem.IsMittagLeffler.Limit.rightAcyclic` | Right-acyclicity theorem attached to the Mittag-Leffler predicate. |
| `CategoryTheory.SequentialInverseSystem.IsMittagLeffler.r1_isZero` | Fine-grained vanishing of the first derived limit. |
| `CategoryTheory.DerivedLimit.RightAcyclic.hasMonoEmbedding` | Existence of enough right-acyclic embeddings for the derived construction. |
| `CategoryTheory.Functor.RightAcyclic.Unbounded.everywhereDefined_of_vanishes` | Generic global existence criterion from the finite cohomological-dimension bound. |
| `CategoryTheory.Functor.RightAcyclic.Unbounded.Termwise.existsQuasiIsoTo` | Existential termwise right-acyclic replacement, without choosing one globally. |
| `CategoryTheory.Functor.RightAcyclic.Unbounded.Termwise.computesAt` | Fixed-replacement theorem identifying ordinary termwise limits with the derived value. |

Vanishing, acyclicity, replacement existence, and computation remain independent interfaces.  In
particular, the replacement theorem is Prop-valued and does not select a resolution from a proof.
