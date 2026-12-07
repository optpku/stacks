# API rationale: base change of global-module gluing

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `Gluing.ofModuleBaseChangeLocalIso` | 5/5 | Both target local pieces map canonically to scalar extension of the same source localization along `Localization.awayMap`.  Composing through that owner gives the exact local comparison without choosing representatives. |
| `Gluing.ofModuleBaseChangeHom_comm` / `ofModuleBaseChangeHom` | 5/5 | The forward local isomorphisms are explicit data; only their pairwise-overlap naturality is propositional. |
| `Gluing.ofModuleBaseChangeInv_comm` / `ofModuleBaseChangeInv` | 5/5 | The inverse uses the actual inverse local isomorphisms.  Owning it explicitly avoids constructing an inverse morphism by choice from bijectivity. |
| `Gluing.ofModuleBaseChange_hom_inv_id` / `ofModuleBaseChange_inv_hom_id` | 4/5 | These are the two Prop-valued laws required to package the explicit morphisms as a categorical isomorphism. |
| `Gluing.ofModuleBaseChangeIso` | 5/5 | This is the objectwise comparison required by formal gluing: localize the extended module, or base-change its source gluing. |
| `Gluing.ofModuleAfterBaseChangeFunctor` | 5/5 | Naming the first composite functor makes the domain/codomain and operation order explicit in downstream statements. |
| `Gluing.baseChangeAfterOfModuleFunctor` | 5/5 | Naming the second composite functor prevents consumers from rebuilding a long composition and accidentally reversing the order. |
| `Gluing.ofModuleBaseChange_naturality` / `ofModuleBaseChangeNatIso` | 5/5 | The local comparison is functorial in the source module; the natural isomorphism is the canonical categorical owner consumed by `FormalGluing` and its `Can` functor. |

The owner assumes only commutative rings, a ring homomorphism, an arbitrary
index type, a denominator family, and a module.  Finiteness of the family,
covering, flatness, finite presentation, and Noetherian hypotheses play no
role in the comparison.

The local isomorphism is explicit: `LocalizedModule.Away.baseChangeIso`
normalizes the localization of the extended global module, while
`PreGluing.baseChangeLocalModuleIso` normalizes the local piece of the
base-changed gluing.  Both land in scalar extension of the same opaque source
local piece, so their composite requires no public cast or raw scalar-instance
argument.

Every non-Prop declaration contains its actual local morphisms, inverses,
functor components, and isomorphism components.  Inherited `sorryAx` is
confined to the named overlap-naturality, inverse-law, and naturality proof
certificates listed below.

## Proof-unit manifest

- `LocalizedModule.Away.Gluing.ofModuleBaseChangeHom_comm` in
  `ReasLib/Algebra/Module/LocalizedModule/Away/Gluing/OfModule/BaseChange.lean`
  is `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModuleBaseChangeInv_comm` in the same file is
  `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModuleBaseChange_hom_inv_id` in the same file
  is `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModuleBaseChange_inv_hom_id` in the same file
  is `:= sorry`.
- `LocalizedModule.Away.Gluing.ofModuleBaseChange_naturality` in the same file
  is `:= sorry`.

All other declarations in this leaf are explicit data definitions rather
than proof units.
