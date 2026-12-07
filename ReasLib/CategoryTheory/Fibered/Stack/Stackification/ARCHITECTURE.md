# Stackification architecture

Stackification is a property of a cartesian based functor, not a second bundled version of a
fibered category.  The directory therefore follows the semantic implication chain

```text
IsLocalEquivalence + target IsStack.OnSite
  -> IsStackification
  -> lift / comparison uniqueness / precomposition equivalence
```

The heterogeneous `CartesianBasedFunctor` declarations are the owners.  The
`FiberedCategoryOver.Hom` declarations are fixed-universe bridges for clients that already work
in the bicategory of bundled fibered categories.  They do not introduce another stackification
predicate or another comparison map.

## Predicate and construction boundaries

`Criteria.lean` contains only constructors from the two defining properties.  `Existence.lean`
contains the genuinely noncanonical existence and uniqueness statements; its target universe is
allowed to grow because a stackification need not live in the source universe.  Its `Presentation`
owner packages the target stack, comparison, and predicate as explicit Type-valued data, while
`existsOverSite` remains the source-faithful proposition.  `LocalEquivalence.lean` is the small
fixed-owner projection used by bicategorical consumers.  The main `Stackification.lean` file owns
the predicate and its semantic fields, while `TwoFibreProduct.lean` and `Pushforward.lean` prove
closure under independent categorical operations.

The universal-property theorems remain proposition-valued, but their repeated existential
elimination is isolated in explicit data owners. `CartesianBasedFunctor.IsStackification.LiftChoice`
packages a lift and its comparison (with `existsUniqueComparisonIso`, `comparisonIso_spec`, and
`comparisonIso_unique`), while `ComparisonChoice` in `Existence.lean` packages an equivalence
between two stackification targets, its equivalence proof, and the source comparison isomorphism.
Both owners have deterministic `of` constructors and separately documented noncanonical choice
boundaries. The fixed `FiberedCategoryOver.Hom.IsStackification.LiftChoice` is only a bundled
specialization with the same field/spec vocabulary; it does not redefine the predicate.

This placement keeps proof debt propositional.  The `IsStackification` predicate stores only a
local-equivalence proof and a target-stack proof; it does not hide a chosen carrier or
quasi-inverse.  When an actual presentation is needed, `Presentation` makes that target and its
comparison explicit.
The groupoid-specific `InGroupoidsOver/Stackification.lean` leaf has a parallel `Presentation`
only because the target's fibre shape is a real downstream datum; its comparison and
`IsStackification` fields are still the neutral owners, and `toPresentation` forgets the refinement
without rebuilding any predicate.
When a later construction needs an actual inverse, that choice is an explicit argument in the
appropriate comparison leaf.

`liftChoice` and `comparisonChoice` are convenience values obtained by `Classical.choice`; they are
not global instances and should be consumed through their named fields and specification lemmas.
This makes the noncanonical boundary visible while giving downstream proofs a stable object to
thread instead of rebuilding `∃ G, Nonempty (…)` packages locally.

## Cross-source meaning

The [nLab stackification entry](https://ncatlab.org/nlab/show/stackification) presents
stackification as the left adjoint to the inclusion of stacks, while the
[Wikipedia prestack entry](https://en.wikipedia.org/wiki/Prestack) presents stackification by
effective descent data.  The two viewpoints lead to different useful APIs, so neither is made a
replacement for the other here.  `IsStackification` owns the local-equivalence plus target-stack
criterion; `lift`, `liftIsoUnique`, and `precomp_isEquivalence` expose its reflective universal
property.  `Presentation` and `LiftChoice` are explicit data boundaries, not alternative
definitions.  This covers both natural-language formulations without introducing a redundant
"stackification functor" whose global choices and coherence have not been supplied.

## Closure owners

* `TwoFibreProduct` starts with the neutral pseudo-pullback map and proves local-equivalence and
  stackification closure before exposing the fixed bundled specialization.  The prestack condition
  on the common target is kept exactly where pseudo-pullback closure needs it.
* `Pushforward` composes a localized pushforward map with a stackification of its target.  Its
  heterogeneous theorem is the primary statement; the fixed theorem is a thin specialization.
* `Pushforward/Hom` owns the neutral Hom functor and its equivalence criterion.  `Pullback` owns
  the comparison induced by the pushforward unit.  `Map` owns transport through an explicit Hom
  quasi-inverse and its comparison/choice/uniqueness API.

These are complementary routes through one mathematical construction.  A consumer should import
the smallest leaf matching the datum already in scope instead of importing a chapter file or
unfolding a `Classical.choice` term.

## Parameters and instances

The explicit projection choice and Hom quasi-inverse in the pushforward leaves are Type-valued
mathematical data and therefore remain explicit.  `HasPullbacks`, `HasEqualizers`, and preservation
of the two shapes are canonical ambient assumptions and stay as instance parameters.  The long
universe expressions in the fixed bridge are a deliberate stabilization of the two bundled
objects; they are not extra user data.  New APIs should prefer the heterogeneous owner when the
caller does not need that stabilization.

No local `letI` is used to recreate canonical stack or fibration facts.  If a downstream proof
needs one, add a named bridge at the lowest owner rather than installing a proof-local instance.

## Review rule

For every new statement ask: is it a projection/specification of an existing owner, does it retain
the exact source assumptions, and can a consumer import one focused leaf and obtain both the object
and its computation/choice laws?  If the answer is no, move the declaration down to the neutral
owner or split data from its propositional laws before adding a chapter-facing bridge.
