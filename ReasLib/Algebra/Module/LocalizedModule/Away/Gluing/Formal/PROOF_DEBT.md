# API rationale: formal principal-open gluing

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `FormalGluing` | 5/5 | The mathematical object is a target module, source gluing datum, and an isomorphism between the two induced target-side gluing objects.  Using a gluing isomorphism packages all local comparisons and overlap compatibility without exposing carrier-level tensor/localization equations. |
| `FormalGluing.Hom` | 5/5 | A morphism has exactly the two primary maps and one comparison square.  The square lives in the generalized gluing category, so its componentwise overlap naturality is inherited rather than duplicated. |
| `FormalGluing.Hom.ext` | 5/5 | The square field is propositional; equality is therefore controlled by the global and source maps, which is the extensionality interface needed by category laws. |
| `FormalGluing.Hom.id_comm` / `id` | 4/5 | The identity data are explicit, while the comparison square is isolated as a named Prop proof. |
| `FormalGluing.Hom.comp_comm` / `comp` | 4/5 | Composition is componentwise on the two primary maps; only preservation of the comparison square is proof debt. |
| `FormalGluing.instCategory` | 5/5 | The source remark defines a category, not merely a collection of objects.  A reusable category instance allows `Can`, `H⁰`, equivalences, and adjunction-style comparisons to use standard category APIs. |
| `FormalGluing.globalModuleFunctor` | 5/5 | The global target module is a primary projection and is needed by reconstruction and forgetful comparisons. |
| `FormalGluing.sourceGluingFunctor` | 5/5 | The source gluing datum is the other primary projection; exposing it as a functor avoids rebuilding component maps in consumers. |
| `FormalGluing.globalTargetFunctor` | 5/5 | Applying `Gluing.ofModuleFunctor` to the global projection names one side of the defining comparison at the functor level. |
| `FormalGluing.sourceBaseChangeFunctor` | 5/5 | Applying `Gluing.baseChangeFunctor` to the source projection names the other side of the defining comparison. |
| `FormalGluing.comparison_naturality` / `comparisonNatIso` | 5/5 | The morphism square is exactly naturality of the objectwise comparison isomorphisms.  Packaging it as a natural isomorphism is the canonical categorical API for later formal-gluing functors. |

The root object uses a ring homomorphism `φ : R →+* S`, not an ambient
`Algebra R S` instance.  This matches the base-change owner and prevents a
noncanonical algebra structure from entering typeclass search.  The index
type is arbitrary, and no cover, finiteness, flatness, or finite-presentation
hypothesis is required to define the category.

The source gluing universe is inferred from the comparison with
`Gluing.ofModule` and `Gluing.baseChange`; the global module is explicitly
`ModuleCat.{max u v} S`, matching the universe normalization already forced by
those two functors.  Public statements do not expose raw scalar instances,
carrier coercions, `Eq.mp`, or local instance pins.

`FormalGluing`, `Hom`, identities, composites, functors, and the natural
isomorphism are explicit data.  Any inherited `sorryAx` comes only from named
Prop-valued cocycle, overlap-naturality, functor-law, or commutative-square
certificates in this leaf and its canonical dependencies.

## Proof-unit manifest

- `LocalizedModule.Away.FormalGluing.Hom.ext` in
  `ReasLib/Algebra/Module/LocalizedModule/Away/Gluing/Formal.lean` is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.Hom.id_comm` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.Hom.comp_comm` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.Hom.id_comp` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.Hom.comp_id` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.Hom.assoc` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.globalMap_id` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.globalMap_comp` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.sourceMap_id` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.sourceMap_comp` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.comparison_naturality` in the same file
  is `:= sorry`.

All other declarations in this leaf are explicit data definitions rather
than proof units.
