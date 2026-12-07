# Koszul API Architecture

This directory owns Koszul complexes, their algebraic structure, regularity criteria, powered
systems, and Koszul--Tate constructions. The design starts with a linear form and adds finite-family
or divided-power assumptions only at the layer that needs them.

## Linear Core Before Coordinates

The foundational object is `koszulComplex φ` for an arbitrary linear form
`φ : E →ₗ[R] R`; it is not defined first from a list or a finite family. This choice has three
consequences:

- maps are induced by linear maps satisfying a compatibility equation;
- multiplication and homotopies are stated on arbitrary modules;
- finite families become a thin adapter through `koszulLinearForm` and `KoszulComplex.family`.

Accordingly, `Basic.lean`, `Map.lean`, `Multiplication.lean`, `Monoid.lean`, and
`Functoriality.lean` contain the coordinate-free construction and its maps. `Family.lean` owns the
finite-family specialization and the scoped `K•(f)` and `K•[n](f)` notation. The notation is never
the only API; named declarations remain available for search, rewriting, and direct application.

## Exact Powers Versus Tower Indices

Two index conventions are intentionally visible:

| Prefix | Stage represented |
|---|---|
| `pow*` | the Koszul complex on the exact powers `f i ^ n` |
| `power*` | zero-based inverse-system stage `n`, using `f i ^ (n + 1)` |

The exact-power layer is the algebraic owner of diagonal transition maps. It makes a statement for
arbitrary exponents `n ≤ m` and exposes the coordinate multiplier `f i ^ (m - n)`. The zero-based
layer is the categorical owner used by sequential inverse systems, where stage zero must already
use the original family. Keeping both layers prevents off-by-one arithmetic from being baked into
the reusable linear map and makes tower formulas readable.

Pure transition data does not require finiteness. For example, `powMapLinear` and its identity and
composition laws are defined for an arbitrary index type. A `[Finite ι]` assumption appears only
when forming the finite-family linear form, exterior-power Koszul complex, or a categorical system
that depends on those objects. This is the natural Mathlib-level generalization: assumptions are
attached to the construction that uses them, not to all neighboring API.

## Reindexing And Symmetry

Reindexing is an equivalence of mathematical presentations, so the API supplies both directions
and bundles them as an isomorphism. `KoszulComplex.Reindex` owns the forward map, inverse map,
two inverse laws, and chain/algebra isomorphisms. Downstream code should use these maps rather than
transporting functions and exterior powers by hand. No reindexing datum is selected from an
existence theorem.

The same symmetry principle applies to comparison and pro-system APIs: a forward comparison is
accompanied by its inverse or representative inverse and by explicit naturality laws. Missing
symmetry is treated as missing infrastructure rather than left for each proof to reconstruct.

## Algebra, DGA, And Divided-Power Layers

```text
linear form
  -> chain complex
  -> multiplication / commutative monoid
  -> powered chain-complex system
  -> chain-DGA system
  -> explicit divided-power Koszul stages
  -> finite Koszul--Tate approximations
  -> coherent pro-system comparison
```

`Power.lean` owns exact and zero-based chain complexes, multiplicative transitions, bimodules, and
inverse systems. `ChainDGA.lean` transports the already constructed monoid objects into the generic
chain-DGA framework and records the forgetful comparison. It does not invent divided powers from
strict commutativity. `Tate.lean` separately owns the explicit standard-basis divided-power
operation and finite approximations; `Tate/Pro.lean` owns coherent selected stages and the
pro-isomorphism.

This separation keeps the ordinary Koszul API independent of divided powers. The dependency on
`ReasLib.RingTheory.DividedPowers` begins only at the Koszul--Tate layer.

## Regularity And Homology

`Relations.lean` and the `Homology/First` leaves provide explicit low-degree models.
`Regularity.lean` relates vanishing of Koszul homology to regular-sequence predicates, while
`Regularity/BaseChange.lean` owns scalar-extension behavior. `WeakProregular.lean` consumes the
powered inverse system and states eventual-zero conditions without redefining its stages or maps.
Derived tensor factorizations similarly consume `Power.lean`.

Thus regularity predicates are consumers of the complex, not fields stored in the complex itself.
The same Koszul object remains reusable whether or not a later theorem can prove regularity.

## Data, Instances, And Proof Debt

Complexes, chain maps, algebra maps, systems, divided-power operations, and comparison maps are
explicit data owners. `Nonempty` is reserved for genuinely existential approximations or towers;
no canonical map is implemented by choosing from such a theorem. Apply, object, map, identity,
composition, and reindexing lemmas form the minimum consumer API for every data owner.

Instances record canonical structural facts such as nonnegativity and strict graded commutativity.
Presentation choices, exponent functions, approximations, and towers remain explicit. The owner
files require no local instances or local notation. Deferred `sorry` may inhabit differential,
naturality, inverse, or coherence laws, but not the carrier, operation, transition map, or selected
stage.

## Import Guidance

| Need | Import |
|---|---|
| Koszul complex of an arbitrary linear form | `ReasLib.RingTheory.Sequence.Koszul.Basic` |
| finite-family complex and scoped notation | `ReasLib.RingTheory.Sequence.Koszul.Family` |
| functorial maps and multiplicative structure | `ReasLib.RingTheory.Sequence.Koszul.Functoriality` |
| exact-power and zero-based inverse systems | `ReasLib.RingTheory.Sequence.Koszul.Power` |
| powered chain-DGA system | `ReasLib.RingTheory.Sequence.Koszul.ChainDGA` |
| homology regularity criteria | `ReasLib.RingTheory.Sequence.Koszul.Regularity` |
| weak proregularity | `ReasLib.RingTheory.Sequence.Koszul.WeakProregular` |
| canonical divided powers and finite approximations | `ReasLib.RingTheory.Sequence.Koszul.Tate` |
| coherent Koszul--Tate pro-system | `ReasLib.RingTheory.Sequence.Koszul.Tate.Pro` |

No file in this directory imports Chapter 23. Source-facing items should be tagged checks or thin
specializations of these mathematical owners.
