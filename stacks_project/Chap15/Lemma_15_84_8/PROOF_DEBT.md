# API Rationale: Lemma 15.84.8

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IsPerfectOver.Nilpotent.of_tensorBaseChange` | Reflection direction for relative perfectness across a surjective nilpotent base change. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.Nilpotent.tensorBaseChange_iff` | Symmetric preservation-and-reflection interface for callers needing both directions. |
| `CategoryTheory.DerivedCategory.IsPerfectOver.Nilpotent.tensorBaseChange` | Names the explicit derived tensor base-change object shared by the two property theorems. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.extension_iff` | Independent pseudo-coherence reflection component. |
| `CategoryTheory.DerivedCategory.HasFiniteTorDimension.extension_iff_of_surjective_of_nilpotent_ker` | Independent finite-Tor-dimension reflection component. |

Perfectness is assembled from two reusable property equivalences.  The concrete base-change object
is explicit data and is not reconstructed from the Prop-valued reflection theorem.
