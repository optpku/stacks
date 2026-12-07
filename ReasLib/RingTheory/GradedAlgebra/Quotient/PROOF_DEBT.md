# Graded-algebra quotient proof debt

The quotient constructions in `Quotient.lean` are statement-stage APIs.  Their computational
carriers and maps are canonical; deferred obligations are proposition-valued homogeneity,
inverse, and multiplicativity laws.  No chapter module is imported by this owner.

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `grading`, `componentMap`, `mk_mem_grading`, `exists_rep_of_mem_grading`, `componentMap_apply`, `predecompose`, `decomposeAlgHom`, `gradedAlgebra`, `decomposition` | `promote` | Canonical homogeneous-ideal quotient data used independently of Chapter 10. |
| `componentMap_surjective`, `componentLinearEquiv` | `promote` | Minimal consumption API for mapped quotient pieces; callers provide only the genuinely extra injectivity fact. |
| `spanSingleton_isHomogeneous` | `promote` | Named Prop proof unit for the principal producer, using Mathlib's homogeneous-span theorem at the element interface. |
| `spanSingletonGradedAlgebra` | `promote` | A homogeneous-element quotient producer used by degree-one induction, generalized to `SetLike.IsHomogeneousElem`. |
| former `spanSingletonDecomposition` | `remove` | Unused thin wrapper; the general `decomposition` already has the right interface. |

## API design reasons

- `grading`, `componentMap`, `predecompose`, `decomposeAlgHom`, `gradedAlgebra`, and
  `decomposition` are the general owners.  Keeping the quotient family as mapped source pieces
  makes the API usable for arbitrary index monoids and avoids a second quotient carrier.
- The representative and component-range lemmas deliberately live in a low-context layer: they
  omit `[DecidableEq ι]`, `[AddMonoid ι]`, and `[GradedAlgebra 𝒜]`.  Those instances are needed by
  multiplication and direct-sum decomposition, but not by a mapped submodule or its component map;
  removing the leaked parameters makes these lemmas reusable for arbitrary families of submodules.
- `componentMap_surjective` exposes the range property already encoded by the mapped submodule;
  `componentLinearEquiv` packages it with a caller-supplied injectivity proof.  Chapter code no
  longer reconstructs image witnesses or aliases `componentMap`.
- `spanSingleton_isHomogeneous` is a visible Prop proof unit rather than an inline proof term: the
  statement-stage data producer must not hide a new proof obligation in its concrete value.  Its
  eventual proof is the existing `Ideal.homogeneous_span` theorem specialized with
  `Set.mem_singleton_iff`.
- `spanSingletonGradedAlgebra` accepts `SetLike.IsHomogeneousElem 𝒜 a`, not a chosen index and
  membership proof.  The output does not depend on the witness degree, so exposing that index
  would be an unnecessary forced parameter.
- The principal structure is an explicit value, not a global instance: its construction depends
  on the supplied homogeneity proof, and registering all such choices would make typeclass search
  depend on proof arguments and compete with other quotient presentations.
- `(Ideal.span {a}).IsTwoSided` remains an instance input because it is automatic in commutative
  rings but genuinely required for a quotient ring in the noncommutative setting.
- The Chapter 10 facade now consumes this owner and retains only the source-specific irrelevant
  ideal and finite-generator statements.  This keeps downstream imports at the ReasLib leaf.
- The degree-zero quotient map in the chapter facade is exposed only as a `LinearEquiv` when its
  codomain is a mapped submodule.  We deliberately do not advertise an `AlgEquiv` until a canonical
  bundled degree-zero subalgebra owner exists; calling a linear equivalence an algebra equivalence
  would overstate the available structure and make downstream reuse brittle.

## Deferred obligations

The `sorry` fields are proof debt only.  The data owners should be retained when proofs are filled:

| API | Deferred side |
| --- | --- |
| `spanSingleton_isHomogeneous` | homogeneous-span proof |
| `spanSingletonGradedAlgebra` | inherited quotient algebra laws |
