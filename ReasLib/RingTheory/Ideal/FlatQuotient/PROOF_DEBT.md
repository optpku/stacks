# Flat quotient ideals: API design and proof debt

This owner packages the ideal-indexed flat quotient API used by Stacks tags `0522`, `0524`, and
`0525`.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Ideal.quotientSmulTopModule` | 5/5 | Names Mathlib's canonical quotient-ring action on `M / JM` so downstream statements can select it explicitly without declaring a competing global module instance. | concrete abbreviation, no proof debt |
| `Ideal.quotientSmulTopTower` | 5/5 | Records the unique compatibility between the ambient `R`-action and the quotient-ring action.  It is an instance because scalar-tower compatibility is canonical structure, not selected mathematical data. | concrete instance, no proof debt |
| `Ideal.IsFlatQuotient` | 5/5 | Keeps the varying ideal as an explicit argument and abbreviates the canonical `Module.Flat` proposition.  It is a predicate rather than a class because one module generally has many flat-quotient ideals. | proposition abbreviation, no proof debt |
| `Ideal.IsFlatQuotient.inf` | 5/5 | Binary meet closure is the reusable algebraic content of `0522`; placing it in the predicate namespace makes `hI.inf hJ` available without a chapter dependency. | `:= sorry` |
| `Ideal.top_isFlatQuotient` | 4/5 | The top ideal gives the zero quotient and supplies the base case for finite intersections and least-element arguments. | `:= sorry` |
| `Ideal.exists_isLeastFlatQuotient` | 5/5 | The Artinian conclusion is existential, so the API exposes the least-property witness without choosing a global distinguished ideal or adding noncanonical data. | `:= sorry` |
| `Ideal.flat_baseChange_iff_map_eq_bot` | 5/5 | Accepting an explicit `IsLeast` proof makes the base-change criterion independent of any chosen witness.  The target is an arbitrary commutative `R`-algebra; no unnecessary flatness or locality assumption is imposed. | `:= sorry` |

The commutative-ring and additive-module assumptions are exactly those required by ideal
quotients and `Module.Flat`.  `IsArtinianRing R` appears only for the least-ideal and base-change
results.  No local quotient action, scalar tower, notation, or representative is exposed by the
theorem statements.

The axiom checks for `quotientSmulTopModule`, `quotientSmulTopTower`, and `IsFlatQuotient` contain
no `sorryAx`; all deferred content is proposition-valued.

## Exact proof-unit manifest

The following declarations are in `ReasLib/RingTheory/Ideal/FlatQuotient.lean` and have bodies
exactly `:= sorry`.

1. `Ideal.IsFlatQuotient.inf`.
2. `Ideal.top_isFlatQuotient`.
3. `Ideal.exists_isLeastFlatQuotient`.
4. `Ideal.flat_baseChange_iff_map_eq_bot`.

Prove the first theorem by passing to the quotient by `I inf J` and applying flatness to the two
quotient presentations.  The top case is the zero module.  For an Artinian ring, use descending
chain stabilization together with binary meet closure to obtain a least ideal.  The base-change
criterion then transports quotient flatness through the canonical factor-ring tensor
comparisons owned by `Ideal.FlatQuotient.BaseChange`.
