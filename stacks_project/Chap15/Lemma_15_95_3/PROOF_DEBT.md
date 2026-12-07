# API Rationale: Lemma 15.95.3

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IdealPower.torSystem` | The inverse system of Tor terms is the canonical correction term in Milnor cohomology sequences. |
| `DerivedCategory.DerivedCompletion.Milnor.moduleTensorHomologySystem_eq_torSystem` | Equality identifies the computational tensor-homology system with the abstract Tor owner, preventing parallel models. |
| `DerivedCategory.DerivedCompletion.Milnor.moduleCohomologyShortExact` | For a module, the Milnor result is naturally a short exact sequence retaining both limit and derived-limit terms. |
| `DerivedCategory.DerivedCompletion.Milnor.boundedAboveCohomologyShortExact` | The bounded-above complex theorem generalizes the module calculation degreewise without exposing truncation proof infrastructure. |

The Tor system is concrete diagram data, its identification is a theorem, and the conclusions use
short exact sequences rather than only noncanonical group isomorphisms. Boundedness appears only
where needed for the complex-level generalization.
