# Content ideals: API design and proof debt

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `IsContentIdeal` | 5/5 | Defines content as an `IsLeast` property in the ideal lattice.  It is meaningful before flatness or existence is known, so the owner uses only a commutative semiring and a module. | explicit Prop definition |
| `IsContentIdeal.iff` | 5/5 | Exposes the two usable clauses, membership and minimality, without asking clients to unfold `IsLeast` or its set comprehension. | `:= sorry` |
| `IsContentIdeal.mem` | 5/5 | Provides the frequently used membership projection as a short dot theorem. | `:= sorry` |
| `IsContentIdeal.le` | 5/5 | Provides the minimality projection with the competing ideal explicit. | `:= sorry` |
| `IsContentIdeal.unique` | 5/5 | States proof-independent uniqueness without selecting a content ideal or requiring an existence instance. | `:= sorry` |

The source introduces content ideals in a flat-module section because later
existence and transport theorems use flatness.  The predicate and its order API
do not, so the owner deliberately stays at `[CommSemiring A] [AddCommMonoid M]`.
`IsContentIdeal` is a Prop rather than a class: a module element need not have a
content ideal, and instance search should not choose one.

## Exact proof-unit manifest

The following declarations in `ReasLib/Algebra/Module/ContentIdeal.lean` have
body exactly `:= sorry`:

1. `IsContentIdeal.iff`
2. `IsContentIdeal.mem`
3. `IsContentIdeal.le`
4. `IsContentIdeal.unique`

`IsContentIdeal` is an explicit Prop definition and has no proof body.

The historical definition file contained completed membership and minimality
projections.  The new `iff` and uniqueness companions are proposition-valued
glue around the same `IsLeast` owner.
