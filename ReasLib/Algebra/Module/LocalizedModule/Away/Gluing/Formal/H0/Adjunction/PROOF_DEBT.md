# API rationale: the canonical formal-gluing adjunction

The adjunction owner exposes the actual unit and counit maps.  The counit is
not chosen from a Hom-set existence statement: its global component is the
adjoint transpose of the first degree-zero projection, and its local
components are the localized second projection followed by evaluation of a
compatible gluing family.

This facade supports an arbitrary index universe `w` using
`FormalGluing.{u, w, w}` and `ModuleCat.{max u w}`.  The two gluing-module
carrier universes are intentionally aligned with the index universe.

## Proof-unit manifest

The following theorem bodies in `Adjunction.lean` are exactly `:= sorry`.

1. `LocalizedModule.Away.FormalGluing.h0CounitSourceMap_comm`
2. `LocalizedModule.Away.FormalGluing.h0CounitHom_comm`
3. `LocalizedModule.Away.FormalGluing.h0Counit_naturality`
4. `LocalizedModule.Away.FormalGluing.h0AdjunctionUnit_app`
5. `LocalizedModule.Away.FormalGluing.h0Adjunction_left_triangle`
6. `LocalizedModule.Away.FormalGluing.h0Adjunction_right_triangle`

All projections, local maps, formal-gluing morphisms, natural
transformations, and adjunction data are explicit.  Any `sorryAx` in those
data is inherited only through the named compatibility, naturality, triangle,
or imported categorical law fields.
