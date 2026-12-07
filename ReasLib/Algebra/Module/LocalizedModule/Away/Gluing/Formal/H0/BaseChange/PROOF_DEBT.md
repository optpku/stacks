# API rationale: degree-zero formal-gluing base change

`h0BaseChangeNatTrans` is concrete data obtained from Mathlib's mate
equivalence, the explicit canonical formal-gluing adjunction, and the
explicit `Can` base-change natural isomorphism.  The component
`h0BaseChangeApp` is a transparent view of that natural transformation.

This leaf introduces no new proof unit.  Its data may inherit `sorryAx` from
the named adjunction triangle identities, comparison naturality, or other
Prop-valued laws in the imported owners.  No component map or inverse is a
placeholder.  Applications state invertibility separately, so a proof of
flat base change is never used to choose the forward map.
