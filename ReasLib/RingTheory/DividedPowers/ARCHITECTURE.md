# Divided Powers: Reusable Layers

## Design Rationale

The directory is organized by growth of mathematical structure, not by the order in which the
Stacks Project introduces the results:

```text
ideal-level divided powers
  -> bundled divided-power rings and universal constructions
  -> graded divided-power algebras
  -> divided-power chain DGAs
  -> cells, base change, and homology
  -> Tate resolutions and the induced structure on Tor
```

This direction is intentional. Each layer may import the layers above it in the diagram only as
prerequisites; the ideal and graded APIs must remain usable without importing resolutions, Tor,
or Chapter 23. Generic chain-DGA, filtration, homology, and category-theoretic constructions live
under their neutral `ReasLib.Algebra` or `ReasLib.CategoryTheory` owners. The divided-power leaves
specialize those constructions instead of duplicating them.

Concrete mathematical data has a named owner before any existence theorem is exposed. In
particular, polynomial divided powers, gluing operations, comparison maps, scalar-extension maps,
cell models, and Tor operations are explicit definitions with apply/specification and uniqueness
API. An `Exists` or `Nonempty` theorem is used only when the mathematics is genuinely existential;
it is never used as a public `Classical.choose` implementation of an operation. When a quotient or
completion construction needs a representative choice, downstream code sees a
representative-independent apply theorem and a uniqueness theorem rather than the selected
witness.

There are two independent functorial axes for divided-power polynomials. `rename`/`renameDP`
changes the variable index, whereas `map` changes the coefficient divided-power ring. Keeping
these axes separate makes identity, composition, and the interchange/naturality law stateable and
prevents an overloaded `map` from hiding which mathematical input changed. The same principle is
used for semilinear maps versus ordinary maps into a scalar restriction.

Parity and degree conventions are owned once. The positive-even part is the domain of the graded
divided-power operation; chain-DGA compatibility and homology transport build on that owner.
Odd/even adjoining-variable models expose coefficient formulas, while their universal mapping
properties are stated on bundled algebras. Thus computations do not depend on inspecting a chosen
presentation, and abstract clients do not depend on coordinates.

Instances are reserved for coherent ambient structure and canonical laws. Competing models,
presentations, lifts, and comparison data remain explicit parameters. Local instances are avoided;
the exceptional scoped algebra instance in `DPPolynomial.lift` is uniquely determined by the
supplied `DPMorphism` and is documented at its use site. Stable notation is scoped and secondary to
the named owner, so search and direct application never require notation.

Proof debt is allowed only on representative-independence, algebraic laws, naturality, and other
Prop-valued fields. The operation, map, object, filtration, or comparison carrying those laws must
already be explicit. This boundary lets downstream statement work reuse the API without turning a
deferred proof into hidden non-Prop data.

## Direct Imports

| Need | Import |
|---|---|
| Strict nonnegative graded algebras and parity decompositions | `ReasLib.Algebra.DirectSum.NonnegGradedAlgebra` |
| Degree-preserving morphisms and their category | `ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Hom` |
| Degreewise transport of nonnegative graded algebras | `ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.Transport` |
| Ordinary degree-zero algebras and induced maps | `ReasLib.Algebra.DirectSum.NonnegGradedAlgebra.DegreeZero` |
| Indexed divided-power polynomials, explicit finite-support descent, and the finite-stage `CommAlgCat` colimit (`07H5`, `07H6`) | `ReasLib.RingTheory.DividedPowers.Polynomial` |
| Canonical divided powers assembled from generator-level operations (`07GP`) | `ReasLib.RingTheory.DividedPowers.Generators` |
| Explicit gluing of compatible divided powers on a supremum ideal (`07GQ`) | `ReasLib.RingTheory.DividedPowers.Glue` |
| Ordinary algebras as strict chain DGAs and the degree-zero functor | `ReasLib.Algebra.Homology.DifferentialGradedAlgebra.DegreeZero` |
| Chain-DGA augmentations and their canonical maps on `H₀` | `ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Augmentation` |
| Natural-degree restriction of chain-DGA augmentations | `ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Augmentation.NatRestriction` |
| Chain DGAs recovered from monoids in integer chain complexes | `ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Monoid` |
| Koszul signs for downward integer chain complexes | `ReasLib.Algebra.Homology.ComplexShapeSigns` |
| Extension of natural-degree chain monoids to integer chain DGAs | `ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Embedding.UpNat` |
| Divided powers on the positive-even part (`09PG`) | `ReasLib.RingTheory.DividedPowers.GradedAlgebra` |
| Bundled divided-power graded algebras, morphisms, and category | `ReasLib.RingTheory.DividedPowers.GradedAlgebra.Category` |
| Degreewise transport of graded algebras and divided powers (`09PQ` infrastructure) | `ReasLib.RingTheory.DividedPowers.GradedAlgebra.Transport` |
| Free divided-power graded presentations and canonical comparison isomorphisms | `ReasLib.RingTheory.DividedPowers.GradedAlgebra.Free` |
| Bundled odd/even adjoining-variable divided powers and universal maps (`09PH`, `09PI`) | `ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.DividedPowers` |
| Quotients by distinguished divided-power ideals (`0H86`) | `ReasLib.RingTheory.DividedPowers.Category.Quotient` |
| Principal-adic completion towers and the `ℤ_(p)` specialization (`07KD`) | `ReasLib.RingTheory.DividedPowers.AdicCompletion` |
| Graded homology algebra and maps induced by chain-DGA morphisms | `ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra` |
| Compatible nonnegative chain DGAs and their category (`09PJ`) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.ChainAlgebra` |
| DP chain algebras reconstructed from square-zero predifferentials | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.OfPredifferential` |
| Homogeneous DP derivations and canonical degree-two derivations (`09PR`) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.Derivation` |
| Divided powers induced on homology (`09PK`) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.Homology` |
| Intrinsic homology descent, presentation independence, and functoriality (`09PK`) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.Homology.Descent` |
| Semilinear divided-power chain-DGA morphisms (`09PQ` infrastructure) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.Semilinear` |
| Restriction of scalars and the semilinear Hom equivalence (`09PQ` infrastructure) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.RestrictScalars` |
| Common-base factorization of semilinear DP maps through scalar restriction | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.Semilinear.RestrictScalars` |
| Composition and canonical congruence for iterated DP scalar restriction | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.RestrictScalars.Composition` and `.Congr` |
| Scalar-extension models and canonical comparisons (`09PL`) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange` |
| Canonical semilinear unit into a supplied scalar-extension model (`09PL`, `09PQ`) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange.Unit` |
| Maps, natural-degree restriction, and flat homology of scalar-extension models | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange.Map`, `.NatRestriction`, and `.Homology` |
| Restriction-compatible base-change maps and homology descent along coefficient covers | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange.Map.RestrictScalars` and `.Homology.Descent` |
| One-cell odd/even extensions (`09PM`) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable` |
| Explicit odd/even one-cell predifferentials | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Predifferential.Odd` and `.Even` |
| Canonical coefficient model and comparison coordinates for arbitrary odd cells (`09PM`) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Model.Odd` |
| Canonical coefficient model and comparison coordinates for arbitrary even cells (`09PM`) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Model.Even` |
| Degree-one odd-cell cofiber sequence, boundary, and all-degree exactness (`0GZ6`) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Homology.Odd` |
| Bounded exponent filtration and graded pieces of an even cell (`0GZ6`) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Filtration.Even` |
| Associated spectral sequences and first differentials of even cells (`0GZ6`) | `ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Filtration.Even.PageOne` |
| Tate resolutions and comparison maps (`09PN`, `09PP`) | `ReasLib.RingTheory.DividedPowers.Tate` |
| Projective augmentation complexes of Tate resolutions | `ReasLib.RingTheory.DividedPowers.Tate.Projective` |
| Additive Tate-to-Tor comparison | `ReasLib.RingTheory.DividedPowers.Tate.Tor` |
| Tensor/base-change comparison for Tate models | `ReasLib.RingTheory.DividedPowers.Tate.Tor.BaseChange` |
| Identification of restricted model homology with canonical Tor modules | `ReasLib.RingTheory.DividedPowers.Tate.Tor.BaseChange.RestrictScalars` |
| Explicit divided-power algebra on Tor and construction independence (`09PQ`) | `ReasLib.RingTheory.DividedPowers.Tate.Tor.DividedPowers` |
| Pseudo-coherent finiteness for Tate resolutions (`0BZ9`) | `ReasLib.RingTheory.DividedPowers.Tate.PseudoCoherent` |
| Exact-power Koszul algebras, transition maps, and inverse systems | `ReasLib.RingTheory.Sequence.Koszul.Power` |
| Exact-power Koszul chain DGAs and their coherent inverse system | `ReasLib.RingTheory.Sequence.Koszul.ChainDGA` |
| Canonical divided powers and finite Koszul--Tate approximations (`0GZ4`) | `ReasLib.RingTheory.Sequence.Koszul.Tate` |
| Coherent Koszul--Tate towers and their pro-isomorphism (`0GZ5`) | `ReasLib.RingTheory.Sequence.Koszul.Tate.Pro` |

## Ownership

- `DividedPowers.Polynomial` owns indexed divided-power polynomials and their finite-subset
  presentation. `FiniteSubset.descValue` evaluates at the deterministic support stage, and
  `FiniteSubset.desc` is the resulting explicit algebra map. Its apply, stage-compatibility, and
  uniqueness API makes `existsUnique_desc` a corollary rather than a data owner. Over a
  commutative ring, `FiniteSubset.diagram`, `cocone`, `colimitDesc`, and `isColimit` package the
  same construction as the canonical colimit in `CommAlgCat`. `Canonical.normalize`,
  `positiveDpow`, and `rawDpow` give the divided-power operation by an explicit representative
  formula; `dividedPowers` descends it to the quotient and is the unique canonical structure.
  Variable reindexing is exposed as `rename` and then bundled as `renameDP`; `map` is reserved for
  functoriality in the divided-power coefficient ring. Their identity, composition, and naturality
  laws let downstream code combine the two axes without rebuilding ideal-preservation proofs.
  Consequently `dpLift` consumes this named owner directly, while the arbitrary-structure API is
  isolated under `IsCanonical`.
- `DividedPowers.Generators` owns the generator-level law bundle over a commutative semiring and
  explicitly assembles its prescribed operations into a divided-power structure, extending them
  by zero away from the generated ideal. Its apply and uniqueness API lets clients consume this
  datum directly; the existential formulations are compatibility corollaries, not data owners.
- `DividedPowers.Glue` owns the explicit convolution operation on a supremum ideal. It classically
  selects a decomposition internally, proves a decomposition-independent apply specification,
  and bundles the result as `DividedPowers.glue`; existence and uniqueness statements are
  corollaries rather than the only access to the glued datum.
- `NonnegGradedAlgebra` owns homogeneous pieces, multiplication, and parity decompositions. It
  exposes `one` and `mul` as bundle-selected homogeneous operations, so transport statements do
  not depend on ambiguous ambient instances. It does not reserve global syntax for abbreviations
  that have no stable downstream use.
- `NonnegGradedAlgebra.DegreeZero` reuses Mathlib's grade-zero operations and exposes the canonical
  ordinary algebra and the algebra homomorphism induced by every graded map.
- `NonnegGradedAlgebra.Hom` owns degree-preserving maps, their parity restrictions, and the
  category of graded algebras over a fixed base ring. Its base ring is inferred from source and
  target instead of being a redundant explicit argument.
- `NonnegGradedAlgebra.Transport` explicitly conjugates multiplication, unit, powers, scalar maps,
  and strict graded commutativity through a degreewise linear equivalence. The transported
  `gSemiring` and `gAlgebra` are named data owners, and `algebra` only bundles them. The sole scoped
  instance is internal to constructing Mathlib's dependent `GAlgebra` class and has exactly the
  public value `gSemiring A e`; no noncanonical instance is installed on the target family.
- `GradedAlgebra` owns the seven divided-power laws on the canonical positive-even part. The
  `09PG` tag belongs to this law bundle. Its base ring is inferred from the graded algebra, so
  public signatures use `A.DividedPowers` rather than repeating `R`.
- `GradedAlgebra.Category` owns `DividedPowerGradedAlgebra`, divided-power morphisms, their
  identity/composition/extensionality API, the category, and the forgetful functor to ordinary
  nonnegative graded algebras. Morphisms no longer live under the unrelated free-presentation
  owner.
- `GradedAlgebra.Free` owns the universal property of a free graded divided-power presentation and
  the canonical comparison isomorphism between any two presentations on the same graded generator
  family. The comparison maps are explicit lifts, not choices from an existence theorem.
- `GradedAlgebra.Transport` lifts degreewise algebra transport through the even, positive-even,
  and odd direct sums, then conjugates the divided-power operation. Its specification and
  uniqueness API are independent of Tor and are reusable for any graded identification.
- `GradedAlgebra.AdjoinVariable` owns the concrete coefficient pieces and explicit odd/even
  formulas. Its `Bundled` leaf owns the honest Koszul-signed algebra, inclusion, generator, and
  lift; its `DividedPowers` leaf owns parity reindexing, the canonical divided powers, a genuine
  coefficient specification, uniqueness, bundled DP algebras, and divided-power universal maps.
- `Category.Quotient` owns the quotient ring map and functor obtained by dividing each bundled
  divided-power ring by its distinguished ideal. Pushout results consume this functor rather than
  redefining its maps.
- `DividedPowers.AdicCompletion` owns principal-adic continuity, the stable quotient-power tower,
  its cone from a supplied completed divided-power structure, the explicit adic lift from every
  competing cone, and the resulting `IsLimit`, together with existence and uniqueness of the
  completed structure. The source's `ℤ_(p)` hypothesis uses the generic
  `Int.LocalizationAtPrime` owner; it never uses `Localization.Away p`, which would invert `p`
  itself. The canonical tower, cone, and limiting lift are explicit data, while the completed
  divided powers remain proposition-valued existence data until their construction is made
  explicit.
- `DifferentialGraded.ChainAlgebra` owns differential compatibility, the bundled
  `DividedPowerChainAlgebra`, its morphisms, their category, and the functor to
  `DividedPowerGradedAlgebra`. It also forgets to the neutral chain-DGA category. Ordinary
  derivation compatibility remains a lower-level ideal-theoretic API; it is not the canonical
  `09PJ` owner.
- `DifferentialGraded.OfPredifferential` is the inverse construction needed by explicit cell
  models: a divided-power-compatible square-zero predifferential is assembled into a chain DGA,
  with global strictness and compatibility instances. Its `gamma` and `gammaPos` fields are the
  original non-Prop operations; only their laws are rebuilt against the resulting bundle.
- `DifferentialGraded.Derivation` owns degree-`k` derivations closed under a specified
  predifferential and preserving divided powers. The square of a compatible predifferential is
  explicit data; the source's degree-two derivation is its canonical degree-`-2` specialization.
- `HomologyAlgebra` owns the canonical graded homology algebra and the explicit graded map induced
  by a chain-DGA morphism, with cycle-class, identity, and composition formulas. The neutral
  `ChainDGAlgebra.Strict.homology` functor assembles this API independently of divided powers.
- `DifferentialGradedAlgebra.DegreeZero` owns the explicit single-term chain DGA of an ordinary
  algebra, its maps, the functor `ChainDGAlgebra.Strict.degreeZero`, and the canonical equivalence
  between its `H₀` and the original algebra. `DifferentialGradedAlgebra.Augmentation` owns
  augmentations and their functorially induced algebra maps on canonical `H₀`. Its `Hom` structure
  carries a chain-DGA map and a possibly nonidentity map between augmentation targets, with
  explicit identity and composition; neither owner depends on divided powers or Chapter 23.
  `Augmentation.NatRestriction` restricts the
  integer-indexed augmentation complex to natural homological degrees through Mathlib's canonical
  `ChainComplex.toSingle₀Equiv`, without a local instance or a chosen witness.
- `DifferentialGradedAlgebra.NonnegativeModel` owns the extension-by-zero chain DGA, its canonical
  comparison to the original DGA, homology invariance for nonnegative inputs, and pullback of
  augmentations. `DifferentialGradedAlgebra.Augmentation.Quotient` owns base-ideal quotients of
  chain DGAs and morphisms, their functoriality, strict-commutativity instances, quotient
  augmentations, and the induced `H₀` maps. These are generic owners, not square-zero APIs.
- `DifferentialGradedAlgebra.ShiftedHomology` owns the map on homology induced by a closed
  homogeneous map of arbitrary degree, including representative formulas. Square-zero
  obstructions consume this API at degree `-2` rather than defining a bespoke homology map.
- `HomologyAlgebra.Representative` owns explicit normalized cycle representatives and their
  projection/specification API. `DifferentialGraded.Homology` uses those representatives to own
  explicit gamma values, homology classes, the bundled canonical divided powers, the semantic
  `IsInducedOnHomology` predicate, and uniqueness. Deferred proof laws do not replace the
  non-Prop operation data.
- `DifferentialGraded.Homology.Descent` replaces the presentation-dependent specification by a
  target-local cycle formula, proves independence between arbitrary positive-acyclic surjective
  presentations, bundles the resulting homology DP algebra, and makes induced homology maps into
  functorial divided-power morphisms.
- `DifferentialGraded.Semilinear` owns cross-ring divided-power chain-DGA maps, homogeneous and
  direct-sum evaluation, identity, composition, extensionality, and degreewise map properties.
  `DifferentialGraded.RestrictScalars` explicitly retains all operations under scalar restriction
  and identifies semilinear maps with ordinary maps into the restricted target. The common-base
  semilinear leaf and the composition/congruence leaves expose reusable factorization and coherence.
  Strict commutativity and nonnegativity of nested restrictions are global inferable instances, so
  these owners use no proof-local scalar instances.
- `DifferentialGraded.BaseChange` owns scalar-extension models. Its comparison is explicit on
  every homogeneous piece, then assembled into graded, chain-DGA, and divided-power morphisms;
  `BaseChange.comparisonIso` packages the forward and reverse comparisons. No public comparison
  datum is selected from an existential theorem.
- `DifferentialGraded.BaseChange.Unit` equips every supplied scalar-extension model with the
  explicit semilinear map `x ↦ 1 ⊗ₜ x`, including its differential, multiplication, divided-power,
  and model-comparison naturality API. `BaseChange.Map`, `NatRestriction`, and `Homology` own maps
  between models, their natural-degree complexes, and the flat homology comparison. The `Descent`
  leaf restricts a coefficient-cover map to the common base and transports its intrinsic homology
  divided powers. None of these leaves selects a model from `nonemptyBaseChange`.
- `DifferentialGraded.AdjoinVariable` owns the closed attaching condition together with the
  relative one-cell mapping property and the odd/even coefficient presentations. Its
  predifferential leaves own the explicit odd and even coefficient formulas before bundling;
  proof-law fields are separate theorems. An `Odd.Extension` or `Even.Extension` stores only the
  cell and the parity condition, never an arbitrary coordinate system. `Cell.Comparison`
  identifies any two realizations of the same cell and records inclusion naturality. The
  `Model.Odd` and `Model.Even` leaves compare every cell with its explicit model
  and derive the canonical coefficient equivalences, base/variable coefficients, differential,
  and multiplication formulas from that comparison. The `Homology.Odd.Cycle`
  leaf owns the bundled attaching cycle and its canonical multiplication chain map. The
  `Homology.Odd.Cofiber` leaf identifies a degree-one odd cell explicitly with the generic
  homotopy cofiber of that map. It owns the signed coefficient formula for the projection, the
  resulting short exact complex and boundary comparison, and their independence of the chosen
  cell presentation. The
  `Homology.Odd` leaf identifies that boundary with multiplication by the attaching class and
  exposes all three adjacent exact pairs in every natural degree; its degree-zero API is only a
  specialization.
- `DifferentialGraded.AdjoinVariable.Filtration.Even` owns the decreasing exponent filtration on
  the actual natural-degree even-cell complex, its extension to a filtered cochain complex,
  finite-filtration bounds, canonical coefficient descriptions of each graded piece, the
  associated-graded differential, and the exponent-lowering coefficient formula. It does not
  postulate or choose a spectral sequence.
  Its `PageOne` leaf states existence, boundedness, and convergence without choosing a spectral
  sequence. For each exponent it explicitly embeds the shifted degree shape, assembles a complex
  isomorphism from coefficient maps, and transports homology through canonical restriction and
  truncation isomorphisms. Relative to actual association data, it therefore supplies canonical
  first-page entry isomorphisms and identifies the actual first differential with multiplication
  by the attaching class; callers supply no entrywise comparison.
- `DifferentialGraded.SquareZeroLift` owns explicit lifts, the divided square of a lifted
  predifferential, its descent and transport to the canonical annihilator quotient, and the map
  `H₂(A / IA) ⟶ H₀(A / IA)`. The quotient DGA depends only on `(A, R' ⟶ R)`, not on a lift.
  `SquareZeroLift.Presentation` composes this map with the generic quotient augmentation to obtain
  `theta : H₂(A / IA) ⟶ S / IS` and realizes lifted presentation obstructions as values of
  `theta`. Presentation relations themselves live in the lower
  `Extension.Presentation.SquareZero` leaf.
- `Tate` owns free divided-power chain-DGA resolutions, finiteness predicates, and bundled
  morphisms over arbitrary maps between their augmentation targets. Their identities and
  composition are explicit data with unit and associativity laws. Identity-target comparison is
  expressed directly as `TateResolution.Hom A (AlgHom.id R S) B`, and
  `TateResolution.Hom.nonempty_over_id` provides the proposition-level existence spelling without
  an alias or exposed choice. Its source, target, and intermediate resolutions may use independent
  generator-index universes; only their common augmentation-target/DGA carrier universe is shared.
  The base ring, generator indices, and common augmentation-target/DGA universe are independent
  parameters. It consumes the generic augmentation and canonical `H₀` APIs directly.
  `Tate.Projective` preserves this universe generality and exposes the
  underlying projective augmentation complex, and `Tate.Tor` identifies its tensor homology with
  Mathlib Tor additively. The `Tor.BaseChange` leaf gives explicit complex and homology comparisons
  through the common canonical Tor model, with self, symmetry, transitivity, and forward/inverse
  naturality laws; `Tor.BaseChange.RestrictScalars` identifies the restricted models. The
  `Tor.DividedPowers` leaf then transports the
  complete strictly graded-commutative divided-power algebra onto the fixed Mathlib Tor modules and
  states independence of the cover, models, and Tate resolution. Its `algebraOfModel` construction
  accepts an arbitrary flat surjective coefficient cover; `Tor.Polynomial.algebra` is the shorter
  canonical-cover entry point used by chapter clients.
- `Sequence.Koszul.Power` owns exact-power and zero-based powered Koszul complexes, their explicit
  arbitrary and adjacent transitions, multiplicative Koszul algebras, restriction bimodules,
  ground-tensor multiplication, and coherent inverse systems. Koszul--Tate clients consume these
  owners instead of rebuilding powers or transition maps locally.
- `DifferentialGradedAlgebra.Monoid` extracts a chain DGA functorially from a monoid object in
  integer chain complexes and owns the global downward integer tensor signs.
  `DifferentialGradedAlgebra.Embedding.UpNat` registers the canonical natural-to-integer degree
  embedding and transports natural chain monoids without local instances.
  `Sequence.Koszul.ChainDGA` specializes this generic bridge to the powered Koszul tower,
  identifies its natural restriction with the original chain-complex tower, and globally infers
  strict graded commutativity from the exterior model at exact-power, zero-based, and system-object
  levels. It deliberately does not invent the non-Prop divided-power operation from categorical
  commutativity.

## Honest Boundaries

- Given an explicit Tate resolution and supplied base-change models,
  `TateResolution.Tor.Polynomial.algebra` is concrete non-Prop data on the canonical Mathlib Tor
  modules. The polynomial cover and its map are explicit, its operations are transported
  explicitly, and equality theorems remove dependence on every supplied model. The more general
  `algebraOfModel` additionally accepts any flat surjective coefficient cover. A zero-argument
  canonical datum still requires explicit constructors for the Tate resolution and base-change
  models. The present `Nonempty`/existence theorems have deferred proofs, so choosing from them
  would incorrectly put `sorryAx` in multiplication and divided-power data. This is a constructor
  boundary, not a missing multiplicative bridge.
- Powered Koszul--Tate towers (`0GZ4`, `0GZ5`) have explicit reusable owners under
  `RingTheory/Sequence/Koszul/Tate`. `DP.Canonical.gamma` is the explicit standard
  exterior-basis formula, `DP.system` bundles its differential and transition compatibility, and
  `DP.stage`, `DP.transition`, and `DP.tower` are the parameter-minimal canonical entry points.
  `Tate.Approximation` owns each finite-cell factorization with its augmentation and zeroth-homology
  specifications, while `Tate.Tower` owns the strictly increasing selected stages, intermediate
  transitions, comparison natural transformations, and pro-isomorphism. The latter existence
  results remain proposition-valued; no approximation or tower datum is selected from deferred
  `Nonempty` theorems.
- The degree-one adjoining-variable calculation (`0GZ6(1)`) has an explicit cofiber comparison,
  canonical short exact complex, connecting map, and the full repeating exact pattern
  `H_{n+1}(A⟨T⟩) ⟶ H_n(A) ⟶ H_n(A) ⟶ H_n(A⟨T⟩)`, plus terminal `H₀`
  surjectivity. For the degree-two clause, the actual filtration, deterministic exponent-piece
  complex and homology isomorphisms, bounded convergence, canonical first-page entry
  identifications, and `d₁` comparison are exposed.
- `DPPolynomial.Canonical.rawDpow` is explicit non-Prop data on representatives and
  `DPPolynomial.dividedPowers` is its quotient descent. Deferred proofs are confined to
  representative-independence and divided-power laws; no operation is chosen from
  `existsUnique_dividedPowers`. The same policy applies to the explicit standard-basis Koszul
  operation: inherited chain-DGA owners may still carry proof-field debt, but the operation is not
  a `Classical.choose` of a deferred existence statement.
- The bounded-element-source criterion is presently specialized to `DividedPowerRing`. A genuine
  generalization needs a categorical size/rank function together with a smallness theorem for the
  bounded subcategory; `ConcreteCategory` alone is insufficient because an object may carry large
  data invisible to its carrier.

Core chain-DGA and degreewise transport data support separate universes for the base ring and
homogeneous carriers. Some categorical comparison objects still require source and target
carriers in one universe because the existing project `Hom` categories impose that restriction;
cross-universe data should remain usable even when an `Iso` companion cannot yet be formed.
In particular, `TateResolution`, its supplied models and projective-resolution API, and the
`nonempty` and finite-existence theorems independently parameterize the base ring, presentation
indices, and target ring universes.  The additive `Tate.Tor` leaf deliberately specializes the
three rings to one universe at Mathlib's current `ModuleCat` monoidal boundary.  Inside a general
`TateResolution`, the degree-zero presentation indices and the positive-generator family still
share one universe.  The empty-presentation specialization `TateResolution.Positive` reindexes
`Empty` through `ULift` so that its positive generators may live in an independent universe.  A
corresponding separation for an arbitrary nonempty presentation would require a generalized owner
and explicit presentation-transport API rather than another facade theorem.

ReasLib leaves never import Chapter 23. Chapter files should normally be tagged `#check` facades
over these direct imports; a source file remains a documented model boundary when the missing
generic owner would otherwise force non-Prop data to depend on `sorryAx`.
