# Principal-open pseudo-coherence: API design and proof debt

## API design

The owner is indexed by an arbitrary set `s : Set R` with `Ideal.span s = ⊤`.  This is the
canonical reusable cover presentation and matches the existing localization-locality API for
finite modules and finite presentation.  Finite families are isolated in the `FiniteFamily` leaf.
No cover enumeration, finite free approximation, cochain representative, or cone is selected by a
public definition.

## Exact proof-unit manifest

All four declarations below are proposition-valued and have bodies exactly `:= sorry`.

| Declaration | Required mathematical content |
| --- | --- |
| `CategoryTheory.DerivedCategory.IsMPseudoCoherent.of_localizationSpan` | Descend homology vanishing and finite presentation along the principal-open cover, then induct by a finite free approximation and its cone. |
| `CategoryTheory.DerivedCategory.IsMPseudoCoherent.iff_localizationSpan` | Combine set-indexed descent with preservation under derived extension of scalars. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.of_localizationSpan` | Apply the `m`-pseudo-coherent descent theorem for every integer and use the canonical all-degree characterization. |
| `CategoryTheory.DerivedCategory.IsPseudoCoherent.iff_localizationSpan` | Combine pseudo-coherent descent with preservation under derived extension of scalars. |

Any finite free approximation, representative complex, and distinguished triangle used in the
proof are proof-local witnesses.  The public conclusions are properties of the original derived
object and contain no chosen model data.
