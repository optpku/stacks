# Proof debt: finite algebras over complete local rings

The canonical product map is the only data owner in this leaf.  Its
bijectivity is a separate proposition, so no inverse is chosen from deferred
proof data.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `IsCompleteLocalRing.finiteProductMap` | Concrete `R`-algebra map from a finite algebra to the product of completed AtPrime factors.  It is `noncomputable` only because the canonical completion maps are; the map itself is explicitly assembled from Mathlib tensor inclusions and the Pi owner. | data; no proof placeholder in the definition |
| `IsCompleteLocalRing.finiteProductMap_apply` | Evaluation specification at a prime over the closed point; downstream code should use this rather than unfold the tensor-product construction. | `:= sorry` |
| `IsCompleteLocalRing.finiteProductMap_bijective` | Source-facing decomposition theorem (tag `0325`), kept separate from the data map so the inverse is not hidden in a `Classical.choice`. | `:= sorry` |

The Noetherian, complete-local, finite-module assumptions are retained at the
owner boundary; no stronger finite-presentation or field assumptions are
introduced.

The map's `#print axioms` can include `sorryAx` inherited from proposition-valued
compatibility fields of the lower bundled `AlgHom` owners.  This is law debt in
the bundled structures, not a hidden computational witness or a chosen inverse.

## Proof-unit manifest

1. `IsCompleteLocalRing.finiteProductMap_apply` --
   `ReasLib/RingTheory/Completion/Finite.lean`.
2. `IsCompleteLocalRing.finiteProductMap_bijective` -- same file.
