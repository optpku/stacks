# API rationale: canonical formal gluing of a module

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `FormalGluing.ofModule` | 5/5 | The global component is literal scalar extension, the source component is the canonical principal-open gluing of the module, and the comparison is the explicit owner `Gluing.ofModuleBaseChangeIso`.  No local comparison is reconstructed here. |
| `FormalGluing.ofModuleMap_comm` / `ofModuleMap` | 5/5 | A module map has canonical images under scalar extension and principal localization.  Their compatibility is exactly naturality of the global-module gluing base-change comparison. |
| `FormalGluing.ofModuleMap_id` / `ofModuleMap_comp` | 4/5 | These are the two categorical laws required to package the construction as the source remark's `Can` functor. |
| `FormalGluing.ofModuleFunctor` | 5/5 | This is the canonical library owner of `Can`: it acts on arbitrary modules and maps and targets the generalized `FormalGluing` category, independent of finite-index source spelling. |

The functor takes a ring homomorphism `φ : R →+* S` and an arbitrary family
`f : ι → R`.  It does not require the family to cover `Spec R`, nor does it
require finiteness, flatness, finite presentation, or Noetherian hypotheses.
Those conditions belong to later equivalence and reconstruction results, not
to formation of the canonical object.

All object and morphism components are explicit data imported from the
scalar-extension, `Gluing.ofModule`, and base-change owners.  Inherited
`sorryAx` is confined to the named naturality and functor-law propositions;
no module, local map, gluing datum, or comparison isomorphism is supplied by
`sorry`.

## Proof-unit manifest

- `LocalizedModule.Away.FormalGluing.ofModuleMap_comm` in
  `ReasLib/Algebra/Module/LocalizedModule/Away/Gluing/Formal/OfModule.lean` is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.ofModuleMap_id` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.FormalGluing.ofModuleMap_comp` in the same file is
  `:= sorry`.

All other declarations in this leaf are explicit data definitions rather
than proof units.
