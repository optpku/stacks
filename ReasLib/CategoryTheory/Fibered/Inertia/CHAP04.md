# Chap04 API Map

This page is the short routing guide for Chap04 consumers.  Chap04 files are source-facing recall
entries; the reusable owners live in ReasLib and should be imported directly by later chapters.

## Modeling boundary

The Stacks Project describes relative inertia as pairs `(x, alpha)` with `alpha` an automorphism
whose image under the structure functor is the identity.  The neutral owner is therefore
`CategoryTheory.RelativeInertia F`; `BasedCategory.relativeInertia` and the Groupoids/Setoids/Sets
surfaces are specializations of that owner, not competing carriers.

The usual fibred-category presentation is contravariantly pseudofunctorial in the base.  In ReasLib
this is split between explicit cleavage data, chosen-cleavage specializations, and the bundled
`Pseudofunctor`/`StrongTrans` computations.  Keep those choice boundaries visible in imports.

## Label routes

| Stacks label | Reusable owner | Focused import |
|---|---|---|
| `034I` | `CategoryTheory.RelativeInertia` and `CategoryTheory.Inertia` as the neutral data owners | `CategoryTheory/Inertia/Relative` and `CategoryTheory/Inertia/Category` |
| `034H` | `BasedFunctor.RelativeInertia.diagonalComparison`, its explicit inverse/equivalence, and the fixed fibred specializations | `Fibered/Inertia/DiagonalComparison/Comparison/Construction/{Basic,Naturality,Computations}`, `Inverse/Construction`, or `Equivalence/Construction` |
| `04Z4` | `BasedCategory.Inertia.map`, `map₂`, `mapFunctor`, `pseudofunctor` | `Fibered/Inertia/Functoriality/Map`, `NatTrans`, or `Pseudofunctor`, plus the matching focused `Computations` leaf |
| `04Z3` | `BasedCategory.RelativeInertia.pseudoComma.identitySection` and its strong transformation | `Fibered/Inertia/Functoriality/Relative/StrongTrans/IdentitySection/Construction/{Component,StrongTrans}`, `Computations` |
| `04Z5` | `BasedCategory.RelativeInertia.toInertia` and its naturality iso; pseudo-comma `toInertiaIso` for `2`-cell transport | `Fibered/Inertia/ToInertia/{Construction,Computations}` or `Functoriality/{Naturality,Relative/ToInertia}` leaves |
| `04Z6` | `BasedCategory.RelativeInertia.Square.cone` and its homogeneous-universe bilimit instance | `Fibered/Inertia/Square/Bilimit/{Construction,Computations}` |
| `042I` | `RelativeInertia.Projection.Groupoids` closure and the absolute groupoid-fibred pseudofunctor | `Fibered/Inertia/Groupoids/{Closure,AbsolutePseudofunctor}` |
| `04Z7` | `FiberedCategoryOver.Groupoids.Hom.diagonal` | `Fibered/Groupoids/Diagonal/{Construction,Computations,Equivalence}` |
| `003R` | `CategoricalPullback.catCommSq` and its objectwise formulas | `Limits/CategoricalPullback/CatCommSqOver` |
| `02XF` | `CatCommSqOver.iteratedDiagonalComparison` and its canonical equivalence criterion | `Limits/CategoricalPullback/DiagonalModels/Comparison`, `Equivalence`, or `Bilimit` |
| `04YR` | `PseudoPullbackCone.LeftLegDiagonal.square` for the neutral represented statement, with `CatCommSqOver.LeftLegDiagonal` as the concrete Cat facade | `Bicategory/Limits/PseudoPullback/LeftLegDiagonal/{Construction,Presentation,Computations,Bilimit}` or `Limits/CategoricalPullback/LeftLegDiagonal/{Basic,Computations,Bilimit}` |
| `0040` | `BasedCategory.PseudoPullback.pair` and explicit cospan maps | `Fibered/PseudoPullback/Pair` and `Functoriality` leaves |

## Consumer rules

1. Import a `Construction` leaf for data and a `Computations` leaf for equations or verticality.
2. Use neutral `RelativeInertia`/`PseudoPullback` owners first; select a typed endpoint only at the
   property boundary.
3. Prefer `naturality`, `invNaturality`, `hom`, `inv`, and `IsHomLift` readouts over unfolding a
   private constructor or transporting an `Iso` by hand.
4. Use `ReasLib.CategoryTheory.Fibered.Inertia` only when the complete inertia stack is genuinely
   needed; otherwise import the focused owner in the table.

## Terminology cross-check

The Stacks Project describes a cleavage by pullback functors together with identity and composition
comparison isomorphisms, and packages the construction as a pseudofunctor on the opposite base
([Stacks 4.33, tag 02XJ](https://stacks.math.columbia.edu/tag/02XJ)).  This supports keeping
`Construction`, `Naturality`, and `Computations` separate, and supports the contravariant
orientation above.

The Chap04 definition of relative and absolute inertia is [Stacks Definition 4.34.2, tag
034I](https://stacks.math.columbia.edu/tag/034I).  The preceding [Stacks Lemma 4.34.1, tag
034H](https://stacks.math.columbia.edu/tag/034H) identifies this category with the self
`2`-fibre product of the relative diagonal and proves fibredness.  Accordingly,
`CategoryTheory.RelativeInertia` owns the raw `(x, α)` data, while
`BasedFunctor.RelativeInertia.diagonalComparison` owns the comparison over a base; `034H` should
not create a second unbased carrier.

The same pairs `(x, α)` with `F(α) = id` and their groupoid/setoid closure reappear in [Stacks 8.7,
tag 036X](https://stacks.math.columbia.edu/tag/036X).  Typed endpoints therefore expose closure and
projection bridges for the neutral owner.  Functorial maps belong to the next layer, matching
[Stacks equation 4.34.2.3, tag 04Z4](https://stacks.math.columbia.edu/tag/04Z4), rather than the
definition layer.

The fibred-in-sets case is the discrete-fibre specialization of fibred-in-groupoids and is tied to
the 2-fibre-product/presheaf presentation ([Stacks 4.38, tag 0042](https://stacks.math.columbia.edu/tag/0042)).
That is why the `Sets` layer must not introduce a second inertia carrier: it should reuse the
groupoid/neutral object and add only discreteness and preservation statements.

The explicit triple-and-compatible-pair model of [Stacks Example 4.31.3, tag
003R](https://stacks.math.columbia.edu/tag/003R) is already mathlib's
`CategoricalPullback`; ReasLib therefore adds square, comparison, and computation APIs rather
than another carrier.  The canonical iterated model in [Stacks Lemma 4.31.12, tag
02XF](https://stacks.math.columbia.edu/tag/02XF) is likewise separated into concrete data,
comparison, equivalence, and bilimit leaves.

[Stacks Lemma 4.31.14, tag 04YR](https://stacks.math.columbia.edu/tag/04YR) explicitly states
that the left-leg diagonal result is valid in any `(2, 1)`-category with `2`-fibre products.
The neutral owner is now `Bicategory.PseudoPullbackCone.LeftLegDiagonal`: its represented
`square.isBilimit` is stated in arbitrary bicategories, while
`square.isBiterminal_of_isBilimit` recovers the source-facing locally groupoidal conclusion.
The ordinary `CatCommSqOver.LeftLegDiagonal` construction remains a universe-independent Cat
facade, and its fixed-universe `Pith Cat` bilimit leaf is retained for source consumers.  The
relative-inertia `04Z6` cone is universe-polymorphic inside one homogeneous `BasedCategory`
bicategory; the generic pseudo-pullback cone is the formal target for a bridge with independently
sized source and target, but no such `04Z6` resize theorem is currently exported. Neither facade introduces a second
universal-property carrier.

## Current infrastructure audit

The 2-fibre-product source description ([003O](https://stacks.math.columbia.edu/tag/003O)) separates
the neutral quadruple `(w, a, b, φ)` and its compatible `1`/`2`-cells from the concrete category model
of [003R](https://stacks.math.columbia.edu/tag/003R). ReasLib follows that boundary: generic
`PseudoPullbackCone`/`PseudoCone` owns the bicategorical data, while
`CategoricalPullback.CatCommSqOver` and `ProductSlice` own Cat-level triples, slice projections,
and their computation/equivalence leaves. `ProductSlice.Basic`, `ProductSlice.Equivalence`, and
`ProductSlice.Computations` are a reusable specialization, not a second neutral carrier.

The iterated diagonal comparison is routed through `DiagonalModels` in the Cat layer, matching
[02XF](https://stacks.math.columbia.edu/tag/02XF). The generic bicategorical diagonal now has
direct `diagonal.pt/fst/snd/iso.{hom,inv}` readouts. The generic 04YR construction is split into
`LeftLegDiagonal/{Construction,Presentation,Computations,Bilimit}` (explicit cospan action,
pasting comparisons, computation readouts, and the represented bilimit); no iterated apex is
selected behind an existential or opaque wrapper.

For downstream routing, the broad `PseudoPullback` import now exports the complete
`ChangeCospan` presentation, hom, modification, transformation-functor, functoriality, and
equivalence surfaces, together with `MapCospan` computations and functoriality computations. The
typed absolute `StrongTrans` leaves for Groupoids, Setoids, and Sets expose both directions of
component naturality, underlying arrows, and `IsHomLift`; these are projections of neutral inertia
owners, not copied transformation data. `ProductSlice.RightVertical` is independently
universe-parameterized and split into focused construction/computation/comparison/diagonal leaves.

The resulting reuse rating is **A** for these layers: source-facing statements retain their
mathematical assumptions, concrete data has a named owner, and downstream calculations have direct
object/map/naturality/verticality readouts.  The generic represented 04YR owner and its locally
groupoidal bridge are now also **A**.  The honest residual rating is **B** only for older deep
consumers that still rely on historical definitional equalities; that is migration debt, not a
reason to weaken the neutral statements.

## Cell-level routing after the Wiki audit

The compatible `2`-cell clause in Stacks 003O is now directly usable at both boundaries. For a
property-selected two-fibre product, import
`Fibered/TwoFibreProduct/FullSubbicategory/Functoriality/Naturality` for the generic
`map₂.naturality` and `map₂.ext` theorems; the adjacent generic map owner supplies
`map₂.hom`, `map₂.base`, `map₂.fst`, and `map₂.snd`. The fixed fibred-category facade in
`Fibered/CategoryOver/TwoFibreProduct/Map/Computations/Action` deliberately exposes only the
stable `map₂.base`/`fst`/`snd` reductions of its opaque `map₂`. Its aggregate imports the neutral
locally-induced owner for consumers that need full underlying, naturality, or extensionality API.
This is an elaboration boundary rather than a mathematical omission: duplicating those wrappers at
the application layer causes Lean to unfold the complete induced endpoint construction.

The higher `pseudofunctor.map₂` statements intentionally use heterogeneous equality when the
induced hom endpoints carry selected witnesses. This is not missing normalization: replacing it
by ordinary equality would erase the endpoint transport that is present in the construction. The
ordinary equality/naturality API is therefore owned one layer below, at the fixed explicit carrier.

The categorical-pullback transport surface follows the same ownership rule. Common-base, leg, swap,
and domain computations are split into independent leaves under
`Limits/CategoricalPullback/Equivalences/Computations`; left/right domain equivalences further
split construction, component computations, and projection comparisons. This is the smallest
import boundary that still exposes the unit/counit formulas needed for the iterated diagonal
arguments of 02XF and 04YR.
