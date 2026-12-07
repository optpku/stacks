# Closed-fiber length proof debt

The `Fiber` leaf is a thin, reusable view over Mathlib's canonical
`IsLocalRing.length_baseChange`.  The latter is deliberately retained as the
owner of the quotient presentation; these declarations only change the right
factor to `Module.length (Ideal.Fiber (maximalIdeal A) B)
(Ideal.Fiber (maximalIdeal A) B)`, using the canonical maximal-quotient/fiber
equivalence in a future proof.

## Reuse assessment

Both statements reuse Mathlib's `Module.length`, `IsFiniteLength`,
`Ideal.Fiber`, and flat-local hypotheses.  They are `thin_bridge` APIs rather
than a duplicate of the quotient theorem: downstream users working with a
closed fiber can import this leaf without rebuilding the quotient-to-fiber
transport.  The hypotheses match Mathlib's theorem and the source item; no
extra finite-generation or right-tensor algebra parameter is forced.

## API design reasons

- `IsLocalRing.length_baseChange_eq_mul_fiber` lives beside Mathlib's
  `IsLocalRing.length_baseChange`, so typeclass inference supplies the same
  local-ring, local-map, flatness, and module data.  The name uses Mathlib's
  `baseChange` spelling and says `mul_fiber` because the factor is a ring's
  self-length, not a quotient implementation detail.
- `IsLocalRing.isFiniteLength_baseChange_iff` takes the fiber finiteness
  proposition as its only explicit mathematical premise.  It avoids exposing
  the quotient ideal or a target-side `Algebra B (Ideal.Fiber ...)` choice,
  both of which are presentation details and would force callers to install
  the non-global `Algebra.TensorProduct.rightAlgebra` instance.
- The self-module form is intentional: `Module.length B (Ideal.Fiber ...)`
  is not canonical without that right action, while
  `Module.length (Ideal.Fiber ...) (Ideal.Fiber ...)` uses the ring's ordinary
  self-module and is globally inferable.  Chapter 10 keeps the quotient-side
  scalar-action comparison as a source bridge where the local defeq pin is
  already justified by the concrete calculation.
- No local `letI`, local notation, or witness-bearing data is introduced in
  this owner.  The declarations are propositions with deferred proof debt;
  the concrete carrier remains Mathlib's `Ideal.Fiber`.
- `Lemma_10_52_14` still activates
  `Algebra.TensorProduct.rightAlgebra` locally.  This is a documented
  definitional-equality pin, not missing global instance infrastructure:
  Mathlib intentionally keeps the right action non-global because the two
  actions on `S ⊗[R] S` would otherwise be ambiguous.  The pin is used only in
  the private quotient/fiber length comparisons that mention
  `Module.length S (Ideal.Fiber ...)`; it does not leak into either owner type.
- The three `Lemma_10_52_14` comparison helpers are private and have no
  external consumers.  Their irrelevant local-ring, local-map, and flatness
  section parameters are explicitly omitted.  They remain source proof
  infrastructure rather than competing public owners for `Ideal.map_map` or
  the quotient/fiber equivalence.

## Proof-unit manifest

| Declaration | File | Debt class | Planned proof route |
| --- | --- | --- | --- |
| `IsLocalRing.length_baseChange_eq_mul_fiber` | `ReasLib/RingTheory/LocalRing/Length/Fiber.lean` | `thin_bridge` | Rewrite Mathlib's quotient formula using `Ideal.Fiber.maximalQuotientAlgEquiv`, then compare the transported target action with the self-module action via the surjective fiber algebra map. |
| `IsLocalRing.isFiniteLength_baseChange_iff` | `ReasLib/RingTheory/LocalRing/Length/Fiber.lean` | `thin_bridge` | Use `Module.length_ne_top_iff` in both directions.  Fiber finiteness makes the forward product finite; positivity of the nontrivial closed fiber reflects finiteness from the product in the reverse direction. |

## Source bridges

`stacks_project/Chap10/Lemma_10_52_13.lean` retains both `02M1` clauses as
tagged checks of the two owner declarations.  `Lemma_10_52_14` retains its
quotient/fiber comparison helpers because their local right-algebra pin is
specific to the composite-fiber calculation; they are not promoted without a
stable downstream consumer.  Its public composite equality deliberately omits
the unused `A → B` localness and flatness instances: the source setup mentions
them, but the equality and its proof route only need the `B → C` base-change
hypotheses.  This keeps inferred theorem parameters minimal without changing
the displayed closed-fiber conclusion.
