# API rationale: degree-zero sections of formal gluing data

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `FormalGluing.h0Source` | 5/5 | The source text compares a global target-ring section with a compatible source-local family.  Restricting the global module along the explicit ring homomorphism `φ` avoids installing a noncanonical `Algebra R S` instance. |
| `FormalGluing.h0LocalTarget` | 5/5 | The local base-change unit is canonical along the path `R → Rₐ → S_(φ a)`, so this path owns the target `R`-module structure.  The alternative path through `S` is transported once by `Localization.Away.baseChangeRestrictScalarsIso`. |
| `FormalGluing.h0GlobalLocalMap` | 5/5 | This map is the exact global contribution: localize the target module, apply the defining comparison of the formal gluing object, then normalize scalar restriction.  Naming the composite keeps three categorical transports out of every kernel calculation. |
| `FormalGluing.h0GluedLocalMap` | 5/5 | The local contribution is projection from compatible source sections followed by `PreGluing.baseChangeUnit`.  It uses the source gluing equalizer rather than the whole family, so pairwise compatibility is already absorbed. |
| `FormalGluing.h0ComparisonComponent` | 5/5 | The textbook compatibility equation is represented as the difference of the two canonical local maps.  A kernel can then express simultaneous equality without a bespoke predicate package. |
| `FormalGluing.h0Target` / `h0CompatibilityMap` | 5/5 | `LinearMap.pi` assembles all local equations while retaining an arbitrary index type.  No `Finite ι` or covering condition is needed merely to define degree-zero sections. |
| `FormalGluing.h0CompatibilityMap_apply` | 4/5 | This projection rule lets later proofs reason one local component at a time without unfolding `LinearMap.pi`. |
| `FormalGluing.h0Module` / `mem_h0Module_iff` | 5/5 | The kernel is the actual degree-zero module, while the membership theorem exposes the source-semantic equality of global and local sections.  This avoids hiding concrete data behind an existential package. |
| `FormalGluing.h0Object` | 5/5 | The kernel carrier is bundled only at the functor boundary.  Keeping component maps unbundled permits their source and target carriers to live in different universes; the final module naturally lives in `max u v w`. |
| `FormalGluing.h0UnderlyingMap` | 5/5 | A formal-gluing morphism acts on the ambient product by its restricted global map and the canonical glued-module map.  `LinearMap.prodMap` records both concrete components explicitly. |
| `FormalGluing.h0LocalTargetMap` / `h0TargetMap` | 5/5 | Base change of the source gluing morphism supplies the local maps; two explicit scalar restrictions and `LinearMap.piMap` package the induced target-family map without rebuilding module instances. |
| `FormalGluing.h0ComparisonComponent_naturality` / `h0CompatibilityMap_naturality` | 5/5 | The component theorem isolates the mathematical naturality square, and the family theorem is the exact statement needed to preserve the kernel.  Both are Prop proof debt, not map data. |
| `FormalGluing.h0Map_mem` / `h0Map` / `h0Map_apply` | 5/5 | Kernel preservation is isolated as a proposition; `LinearMap.codRestrict` then supplies the concrete induced map.  The apply theorem prevents downstream users from inspecting the subtype proof. |
| `FormalGluing.h0Map_id` / `h0Map_comp` / `h0Functor` | 5/5 | These are precisely the functor laws and their data package.  The explicit universe annotations on `ModuleCat.ofHom` prevent elaboration from choosing the smaller local-module universe. |

The canonical API takes only commutative rings, an explicit ring homomorphism
`φ : R →+* S`, a principal-open family `f : ι → R`, and a formal gluing
object.  It does not assume that the family covers, that `ι` is finite, or
that any module is finite, flat, or Noetherian.  Those hypotheses concern
reconstruction or equivalence results, not the definition of `H⁰`.

No local instance is introduced.  The two possible `R`-actions on a target
local module are kept as bundled restriction-of-scalars objects and compared
by a named isomorphism.  The local maps remain `LinearMap`s rather than
`ModuleCat` morphisms because their carriers naturally occupy different
universes; only the final kernel is bundled as `ModuleCat.{max u v w} R`.

The leaf directly imports the three owners used in its concrete maps:
`Away.BaseChange` for the scalar square, `Gluing.OfModule` for the global
localization unit, and `Gluing.BaseChange` for local base-change units and
morphisms.  This keeps the construction independent of which declarations a
previously compiled transitive `Formal` import happened to re-export.

All sources, local targets, component maps, family maps, kernels, ambient
maps, induced maps, and the functor are explicit terms rather than data
placeholders.  Their `#print axioms` output can still inherit `sorryAx` from
Prop-valued law fields in the imported formal-gluing, localization, and
base-change owners.  In addition, `h0Map` and `h0Functor` depend on the named
kernel-preservation and functor-law proof units below.  Thus the inherited
axiom is confined to explicit proof fields; no carrier or map is itself
supplied by `sorry`.

## Proof-unit manifest

- `LocalizedModule.Away.FormalGluing.h0CompatibilityMap_apply` in
  `ReasLib/Algebra/Module/LocalizedModule/Away/Gluing/Formal/H0.lean` is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.mem_h0Module_iff` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0ComparisonComponent_naturality` in the
  same file is `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0CompatibilityMap_naturality` in the
  same file is `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0Map_mem` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0Map_apply` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0Map_id` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.h0Map_comp` in the same file is
  `:= sorry`.

All other declarations in this leaf are explicit data definitions or
abbreviations rather than proof units.
