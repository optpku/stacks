# Abstract injective amplitude

This directory owns injective amplitude for an arbitrary abelian category with a derived
category.  The fixed-interval property is separated from Ext recognition and bounded devissage so
foundational users do not inherit enough-injectives, enough-projectives, or dimension imports.

## Root API design

| API | Reuse | Design reason |
| --- | --- | --- |
| `injectiveAmplitudeIn` | 5/5 | Defines an `ObjectProperty` using one bundled `CochainComplex.InjectiveIn` witness and an isomorphism under `Nonempty`; this supports generic property operations without selecting a representative. |
| `HasInjectiveAmplitudeIn` | 5/5 | Object-level spelling of the fixed-interval property, definitionally tied to the owner. |
| `finiteInjectiveDimension` | 5/5 | Takes the supremum over integer intervals, so finite injective dimension is itself an object property. |
| `HasFiniteInjectiveDimension` | 5/5 | Object-level spelling used in theorem hypotheses. |
| `hasInjectiveAmplitudeIn_iff_exists_representative` | 5/5 | Exposes the bundled witness exactly as stored by the property. |
| `hasInjectiveAmplitudeIn_iff_exists_complex` | 5/5 | Gives older and computational consumers the raw complex, support, and termwise injectivity formula. |
| `HasInjectiveAmplitudeIn.mono` | 5/5 | Enlarges the support interval without reopening the representative existential. |
| `HasInjectiveAmplitudeIn.ofIso` | 5/5 | Makes invariance under replacement of the derived object explicit. |
| `HasInjectiveAmplitudeIn.isGE` | 5/5 | Extracts the lower t-structure bound. |
| `HasInjectiveAmplitudeIn.isLE` | 5/5 | Extracts the upper t-structure bound. |
| `injectiveAmplitudeIn_isClosedUnderIsomorphisms` | 4/5 | Registers the fixed-interval property with generic object-property transport. |
| `hasFiniteInjectiveDimension_iff` | 5/5 | Converts the lattice definition to the textbook existential interval formulation. |
| `HasInjectiveAmplitudeIn.hasFiniteInjectiveDimension` | 5/5 | Forgets a chosen interval through a named theorem. |
| `HasFiniteInjectiveDimension.ofIso` | 5/5 | Transports the finite-interval existential across a derived isomorphism. |
| `finiteInjectiveDimension_isClosedUnderIsomorphisms` | 4/5 | Registers the finite property with generic object-property transport. |

## Ext API design

| API | Reuse | Design reason |
| --- | --- | --- |
| `HasInjectiveAmplitudeIn.ext_subsingleton` | 5/5 | Forward Ext vanishing uses only the supplied bounded injective representative and therefore imposes no enough-injectives hypothesis. |
| `HasInjectiveAmplitudeIn.ext_eq_zero` | 4/5 | Elementwise source-facing view of the canonical `Subsingleton` result. |
| `InjectiveAmplitude.of_isGE_isLE_ext_succ` | 5/5 | Fine-grained reconstruction uses the two t-bounds and only the first Ext degree above the upper endpoint. |
| `InjectiveAmplitude.iff_isGE_isLE_ext_succ` | 5/5 | Symmetric recognition statement for callers that already know t-structure bounds. |
| `InjectiveAmplitude.iff_ext_subsingleton` | 5/5 | All-heart-object recognition also detects the t-bounds; enough projectives is required only for this converse. |

## Bounded-data API design

| API | Reuse | Design reason |
| --- | --- | --- |
| `HasInjectiveAmplitudeIn.ofBoundedHomology` | 5/5 | Preserves explicit endpoints and one uniform natural-number dimension bound, yielding the sharp interval `[c,d+m]`. |
| `HasInjectiveAmplitudeIn.ofBoundedTerms` | 5/5 | Direct `Q.obj` version for a supplied bounded representative. |
| `HasInjectiveAmplitudeIn.ofBoundedRepresentative` | 5/5 | Adds isomorphism transport so callers need not rewrite their derived object to `Q.obj K`. |
| `HasFiniteInjectiveDimension.ofBoundedHomology` | 5/5 | Eliminates explicit bounds by using the canonical bounded-derived wrapper and pointwise finiteness. |
| `HasFiniteInjectiveDimension.ofBoundedTerms` | 5/5 | Direct bounded-complex finite-dimension consequence. |
| `HasFiniteInjectiveDimension.ofBoundedRepresentative` | 5/5 | Source-facing represented-object consequence with no proof-local transport. |

## Proof and data audit

The two root `ObjectProperty` definitions and object-level abbreviations are explicit.  Every
remaining declaration listed above is a statement-stage `Prop` proof unit.  The two closure
instances contain only proposition-valued law fields.  Existential representatives and
isomorphisms remain beneath `Prop`; no complex, map, or isomorphism is selected as reusable data.

The exact owner files are:

- `ReasLib/CategoryTheory/DerivedCategory/InjectiveAmplitude.lean`
- `ReasLib/CategoryTheory/DerivedCategory/InjectiveAmplitude/Ext.lean`
- `ReasLib/CategoryTheory/DerivedCategory/InjectiveAmplitude/Bounded.lean`
