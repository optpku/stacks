# Proof Debt: Twist-Compatible Maps of Projective Spectra

This leaf owns the map and integral-twist comparison induced by a graded ring
homomorphism on its natural projective-spectrum domain. The morphism and twist
maps are concrete; compatibility is carried in proposition-valued fields.

## API design

| Declaration | Role and design reason | Proof/data status |
| --- | --- | --- |
| `AlgebraicGeometry.ProjMap` | Bundles the scheme morphism, the comparison on every integral twist, and exactly the section, unit, multiplication, and basic-open laws needed downstream. A structure is appropriate because map and `theta` are reusable data, while the five laws travel with them. | Explicit structure owner; its law fields are Prop-valued. |
| `ProjMap.instCoeOut` | Coerces a bundled projective map to its underlying scheme morphism, matching normal categorical use without adding a second map. | Explicit projection instance; no `sorryAx`. |
| `ProjMap.map_spec` | Names the underlying morphism projection for APIs where coercions would obscure types. | Transparent `abbrev`; no debt. |
| `ProjMap.theta_spec` | Names the degreewise twist comparison projection and keeps dependent pullback types inferable. | Transparent `abbrev`; no debt. |
| `ProjMap.thetaCompatibilityProp` | Groups the three twist laws already carried by a `ProjMap`, giving downstream code one semantic predicate without altering the structure fields. | Transparent Prop abbreviation. |
| `ProjMap.basicOpenCompatibilityProp` | Groups the two geometric basic-open laws already carried by a `ProjMap`. | Transparent Prop abbreviation. |
| `ProjMap.projMapThetaCompatibility` | States the same three twist laws for an unbundled candidate `map` and `theta`, so constructors can formulate their obligations before a `ProjMap` exists. | Transparent Prop abbreviation; data inputs remain explicit. |
| `ProjMap.projMapBasicOpenCompatibility` | States the two basic-open obligations for an unbundled candidate morphism. | Transparent Prop abbreviation. |
| `ProjMap.fieldData_spec` | Exposes all five semantic field laws as the two grouped predicates. This is the source-semantic bundle required for a multi-field structure owner. | `:= sorry`. |
| `ProjMap.fields_spec` | Provides the frequently paired degree-square and unit laws without forcing callers to unpack the full multiplication/basic-open package. | `:= sorry`. |
| `ProjMap.degree_commutes_spec` | Gives direct access to the degreewise global-section square while retaining the structure projection as the named source of the proof. | `:= sorry`. |
| `ProjMap.theta_map_one_spec` | Gives the degree-zero unit computation rule for the twist comparison. | `:= sorry`. |
| `ProjMap.theta_map_mul_spec` | Gives the multiplication computation rule on pulled-back twist sections. | `:= sorry`. |
| `ProjMap.theta_compatibility_spec` | Packages all three twist laws as a single conjunction for consumers that need the complete monoidal comparison. | `:= sorry`. |
| `ProjMap.basicOpen_spec` | Packages the preimage equality and the affine-local map formula for one positive homogeneous element. | `:= sorry`; the element and degree proofs remain explicit. |
| `ProjMap.preimage_basicOpen_spec` | Exposes only the open-set equality for topology-level consumers. | `:= sorry`. |
| `ProjMap.basicOpenIsoSpec_inv_comp_spec` | Exposes only the affine-local morphism equality for scheme-map consumers. | `:= sorry`. |
| `AlgebraicGeometry.projMap` | Constructs the canonical owner from `projMapMap` and `projMapTheta`; it does not choose either datum from an existential statement. | Explicit noncomputable data with five inline Prop-law `sorry` fields. |

The fine-grained specifications coexist with the grouped predicates because
different consumers use topology, section maps, or twist multiplication
independently. They are projections and proposition-level views, not duplicate
map or twist data.

## Concrete-data audit

`ProjMap` and its coercion contain no local proof placeholders in non-Prop
fields. Their `#print axioms` output already inherits `sorryAx` from
proposition-valued laws in `ProjTwistPresentation`, pullback, and sheaf-level
owners referenced by the field types. The canonical `projMap` uses the explicit
owners `projMapMap` and `projMapTheta` and additionally defers exactly its five
structure-law fields. No morphism, natural transformation, twist comparison,
inverse, or representative is selected by a local `sorry`.

## Proof-unit manifest

The following theorem bodies are exactly `:= sorry` in
`ReasLib/AlgebraicGeometry/ProjectiveSpectrum/Map/Twist.lean`.

1. `AlgebraicGeometry.ProjMap.fieldData_spec`
2. `AlgebraicGeometry.ProjMap.fields_spec`
3. `AlgebraicGeometry.ProjMap.degree_commutes_spec`
4. `AlgebraicGeometry.ProjMap.theta_map_one_spec`
5. `AlgebraicGeometry.ProjMap.theta_map_mul_spec`
6. `AlgebraicGeometry.ProjMap.theta_compatibility_spec`
7. `AlgebraicGeometry.ProjMap.basicOpen_spec`
8. `AlgebraicGeometry.ProjMap.preimage_basicOpen_spec`
9. `AlgebraicGeometry.ProjMap.basicOpenIsoSpec_inv_comp_spec`

`AlgebraicGeometry.projMap` additionally has five inline `sorry` proof fields:
`degree_commutes`, `theta_map_one`, `theta_map_mul`, `preimage_basicOpen`, and
`basicOpenIsoSpec_inv_comp`. These are proposition-valued structure laws;
`map` and `theta` are the explicit concrete payload.
