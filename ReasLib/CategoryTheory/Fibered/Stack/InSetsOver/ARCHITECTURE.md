# Stacks in Sets: API ownership

`StackOver.Sets J` is the discrete-fibration full subbicategory of
`StackOver.Setoids J`.  This is a specialization layer: it must reuse the setoid owner and add
only the discrete-fibration proof, rather than reconstructing stack or two-fibre-product data.

The stable downstream route is `Basic` for bundled objects, `Hom`/`Forgetful` for the
set-fibred morphism and two-cell views, and the appropriate `TwoFibreProduct` leaf for pullback
computations.  `toSets.pseudofunctor` is the 2-categorical owner of forgetting; the ordinary
functor, isomorphism bridges, and `Hom₂` names are its fine-grained readout API.

The anonymous `CoeOut` instances in `Basic` only support elaboration.  They are deliberately
not tagged or presented as public mathematical API; consumers should choose a named view such as
`toSets`, `toSetoids`, or `toGroupoids` when a coercion boundary matters.

The two-fibre-product hierarchy follows the same ownership rule.  Its ambient carrier comes
from `StackOver.Setoids.TwoFibreProduct`; this directory contributes the discrete-fibration
closure, then readouts at the set-fibred, based-functor, total-functor, cone, and projection
levels.  `0434` marks those specialized pullback declarations.  `02ZK` is reserved here for
the bundled-stack category interface inherited from the Chapter 8.5.5 presentation, not as a
claim that sets provide an independent ambient construction.
