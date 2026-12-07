# Proof Debt: Injective and Projective Object Properties

The support instances below are proposition-valued object-property facts. They
do not choose or expose a particular embedding, cover, or finite product as
computational data.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Preadditive/Injective/Embedding` | `isInjective_hasMonoEmbedding` | Use an enough-injectives presentation to embed every object into an injective object. |
| `Preadditive/Injective/Closure` | `isInjective_isClosedUnderFiniteProducts` | Package mathlib's closure of injective objects under discrete finite limits as an object-property instance. |
| `Preadditive/Projective/Cover` | `isProjective_containsZero`, `isProjective_hasEpiCover` | Show that zero is projective and use an enough-projectives presentation to cover every object by a projective object. |
