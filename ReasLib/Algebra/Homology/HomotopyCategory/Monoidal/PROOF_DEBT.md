# Proof Debt: Koszul monoidal homotopy category

The homotopy quotient, tensor unit comparison, and localized monoidal construction are explicit
canonical data.  The sole mathematical gate is the proposition that homotopy equivalences are
closed under tensoring.

| Owner API | Design reason | Required mathematical content |
|---|---|---|
| `CategoryTheory.HomotopyCategory.Koszul.quotientUnitIso` | The unit comparison is definitionally the identity on the quotient of the cochain tensor unit, so it is exposed as explicit `Iso.refl` data. | No deferred proof. |
| `TensorDescends`, `homotopyEquivalencesIsMonoidal`, `tensorDescends` | The named proposition documents the exact localization hypothesis; the canonical instance makes it available without chapter-local pins. It remains `Prop`, so it does not choose tensor data. | Prove homotopy equivalences are stable under identities, composition, and tensoring on either side. |
| `monoidalCategory`, `quotientMonoidal`, `symmetricCategory` | These instances are inferred from Mathlib's canonical monoidal localization using the explicit quotient, unit comparison, and tensor-descends proof. The `Koszul` namespace records the sign convention. | Instantiate the canonical localized monoidal, monoidal-functor, and symmetric structures. |

Only `homotopyEquivalencesIsMonoidal` and the proposition-valued `tensorDescends` instance have
body exactly `:= sorry`.  Any `sorryAx` reported for the three localized structures is inherited
through that proposition; their underlying data is the canonical localization construction.
