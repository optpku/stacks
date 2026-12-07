# Proof debt: finite-type quotient API

These declarations are proposition-valued permanence statements.  The
quotient ring homomorphism itself is the explicit owner
`RingHom.quotientByIdeal`; no map or generator is chosen from proof debt.

## API design rationale

The map-first theorem is placed under `RingHom.FiniteType` because finite type
is a property of one ring map and the quotient map is explicit data.  The
algebra companion is separate so ordinary `Algebra R S` users can rely on the
canonical quotient-algebra instance without manually changing the map-level
statement.  The nilpotence hypothesis stays an explicit argument: it describes
the chosen source ideal and should not become a global instance that pollutes
typeclass search.  The quotient target ideal is `I.map (algebraMap R S)`, the
canonical functorial construction, rather than a separately chosen ideal.

| Proof unit | Required mathematical content |
|---|---|
| `RingHom.FiniteType.quotientByIdeal` | Descend a finite generating set along the explicit quotient map. |
| `RingHom.FiniteType.of_quotient_nilpotent` | Lift finitely many quotient generators and apply Nakayama to the subalgebra they generate, using nilpotence of the source ideal. |
| `Algebra.FiniteType.of_quotient_nilpotent` | Apply the map-first theorem to `algebraMap R S`, identify `RingHom.quotientByIdeal` with the canonical quotient algebra map, and use `RingHom.finiteType_algebraMap`. |
