# Pullback of stacks

The fixed-base pullback layer is a full-subbicategory presentation of the neutral fibred-category
pullback.  Its owner order is:

```text
FiberedCategoryOver.Pullback
  -> StackOver.Pullback.ambient
  -> full-subbicategory lift (`pseudofunctor`)
  -> action/comparison readouts
```

`ambient` owns the non-`Prop` pullback data.  `pseudofunctorOfPrecoverage` and `pseudofunctor`
only prove that the ambient result lies in the relevant stack predicate and lift the same data;
they do not define a second pullback.  The precoverage route is primary because it states exactly
the stability and continuity assumptions consumed by closure.  The Grothendieck-topology route is
a specialization with `HasPullbacks` and preservation of the displayed cospans.

## API boundary

`Action/*` exposes `map`, `map₂`, and the local Hom functor.  `Comparison.lean` exposes both
directions of the identity/composition comparison and the factorization through `ambient`.
These are computation/specification bridges and are tagged `04WC`; a consumer should not unfold
the full-subbicategory lift to obtain an object or component formula.

The stack hypothesis is attached only to object closure.  No global stack instance is synthesized
for an arbitrary ambient pullback, and no local `letI` is needed by downstream users.  If a new
statement uses only the neutral pullback, it belongs in `FiberedCategoryOver.Pullback`; a statement
using stack closure belongs here.

## Import route

Use `Pseudofunctor/Construction` for the owner, `Pseudofunctor/Action/*` for a focused action or
component formula, and `Pseudofunctor/Comparison` for coherence readouts.  `StackOver.pullback`
is the source-facing object abbreviation; it is not an alternate carrier.
