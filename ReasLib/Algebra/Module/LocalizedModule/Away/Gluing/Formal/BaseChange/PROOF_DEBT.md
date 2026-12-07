# API rationale: formal gluing base change

The `05EQ` owner separates three layers: composition and family transport for
principal-open gluing, base change of an arbitrary formal gluing object, and
the natural comparison showing that the canonical `Can` functor commutes
with base change.  All modules, gluing data, component maps, isomorphisms,
objects, and functors are explicit data.

## Proof-unit manifest

The following theorem bodies in `Formal/BaseChange.lean` are exactly
`:= sorry`.

1. `LocalizedModule.Away.FormalGluing.baseChangeMap_comm`
2. `LocalizedModule.Away.FormalGluing.baseChangeMap_id`
3. `LocalizedModule.Away.FormalGluing.baseChangeMap_comp`
4. `LocalizedModule.Away.FormalGluing.canBaseChangeHom_comm`
5. `LocalizedModule.Away.FormalGluing.canBaseChangeInv_comm`
6. `LocalizedModule.Away.FormalGluing.canBaseChange_hom_inv_id`
7. `LocalizedModule.Away.FormalGluing.canBaseChange_inv_hom_id`
8. `LocalizedModule.Away.FormalGluing.canBaseChange_naturality`

The concrete comparison `baseChangeComparisonIso` uses the supplied square
equality directly through `congrArg`; no deferred equality proof enters its
data.  The data declarations may inherit `sorryAx` through the named
propositional laws listed above or through imported category/coherence law
owners, but no carrier, map, inverse, or comparison morphism is itself a
placeholder.
