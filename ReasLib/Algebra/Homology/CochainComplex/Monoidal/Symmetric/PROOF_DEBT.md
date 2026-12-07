# Proof Debt: Koszul symmetry on cochain complexes

The integer sign function and the generic homological-complex tensor construction are existing
explicit data.  This leaf proves the integer sign laws and packages them into the canonical
cochain-complex instances; it does not choose an unrelated braiding or symmetry.

| Owner API | Design reason | Required mathematical content |
|---|---|---|
| `ComplexShape.upInt_sigma_add_left`, `upInt_sigma_add_right` | These are the two primitive bicharacter laws. Keeping them visible makes the exact arithmetic obligations reusable and keeps them out of structure-valued definitions. | Reduce the Koszul sign to parity of integer products and prove multiplicativity in each degree. |
| `ComplexShape.upIntBraidingSigns` | This instance packages only the two preceding proposition-valued laws; the sign function itself is already fixed by `ComplexShape.σ`. | Assemble the canonical `BraidingSigns (up ℤ)` structure from the two laws. |
| `ComplexShape.upInt_sigma_symm`, `upIntSymmetrySymmetry` | Symmetry is independent of bicharacter multiplicativity and therefore has its own primitive theorem and thin instance. | Prove the integer Koszul sign is invariant under exchanging the two degrees. |
| `CochainComplex.Koszul.braidedCategory`, `symmetricCategory` | The `Koszul` namespace distinguishes these structures from any other possible monoidal convention. Both instances delegate to the generic `HomologicalComplex.Koszul` construction, so no cochain-specific structure is selected by a placeholder. | Specialize the generic braided and symmetric structures to the integer cochain shape using the canonical sign-law instances. |

The three sign-law theorems have body exactly `:= sorry`.  The four structure instances are
explicit assemblies from those proposition-valued laws and the generic Koszul owners; any
reported `sorryAx` therefore comes from law fields, not from an unspecified carrier or functor.
