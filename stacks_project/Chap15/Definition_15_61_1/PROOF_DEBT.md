# Definition 15.61.1 integration

The source specializes the bundled-module Tor-independence predicate to two algebra carriers and
defines no duplicate predicate or proof unit.

| Recalled API | Design reason |
|---|---|
| `Tor.IsIndependent (ModuleCat.of R A) (ModuleCat.of R B)` | This typed check is the source-facing algebra-carrier specialization; the core predicate remains on bundled modules and therefore applies beyond algebras. |
| `CategoryTheory.ModuleCat.Tor.obj` | A single canonical owner supplies the Tor object in each degree, avoiding a competing chapter-level derived-functor definition. |
| `CategoryTheory.ModuleCat.Tor.IsIndependent` | The predicate is defined for arbitrary bundled modules so it does not depend on how an algebra carrier is presented. |
| `CategoryTheory.ModuleCat.Tor.IsIndependent.isZero` | The direct positive-degree vanishing view is convenient for object-level categorical arguments and hides no chosen zero isomorphism. |
| `CategoryTheory.ModuleCat.Tor.IsIndependent.iff_succ` | The successor-indexed equivalence matches natural-number induction and exposes exactly the positive-degree condition without integer side constraints. |

Full owner rationale is recorded in the Tor Independence debt document.
