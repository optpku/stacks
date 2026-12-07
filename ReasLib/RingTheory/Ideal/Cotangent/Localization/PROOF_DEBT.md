# Proof Debt: Cotangent Modules at Prime Localizations

This leaf constructs the canonical comparison between the cotangent module of
a prime and the cotangent space of its local ring. The construction is explicit
data assembled from existing tensor, localization, and cotangent equivalences;
only equality and finrank proofs remain deferred.

## API design

| Declaration | Role and design reason | Proof/data status |
| --- | --- | --- |
| `Ideal.Cotangent.map_rid_tensorIdeal_eq_map_localizationAtPrime` | Identifies the ideal obtained after tensor extension and collapse with ordinary extension to `Localization.AtPrime p`. Publishing this equality isolates the cast used by the comparison equivalence and makes the transport reusable. | `:= sorry`; no new ideal or ring map is defined. |
| `Ideal.Cotangent.map_localizationAtPrime_eq_maximalIdeal` | Records the canonical identification of the extended prime with the maximal ideal of its local ring. It is kept separate from the tensor comparison because it is useful independently. | `:= sorry`. |
| `Ideal.Cotangent.localizationAtPrimeEquiv` | Owns the concrete linear equivalence. It composes quotient-scalar cancellation, localization base change, cotangent base change, the tensor right unit, and the residue-field tensor unit, rather than hiding the datum behind an existence statement. | Explicit noncomputable data. Its local scalar-tower and epimorphism instances are definitional pins confined to the construction. |
| `Ideal.Cotangent.localizationAtPrimeEquiv_finrank` | Exposes the immediate finrank invariant of the equivalence so consumers need not unfold the composite map. | `:= sorry`. |
| `Ideal.Cotangent.finrank_quotientCotangent_eq_localizationAtPrime` | Specializes at a maximal ideal and rewrites the scalar fields into the source-facing quotient and local residue fields. This is the closed-point interface used by embedding-dimension arguments. | `:= sorry`; maximality is a canonical bracketed premise. |

The four local instances inside `localizationAtPrimeEquiv` are intentionally
not global. Two pin the quotient and residue-field epimorphisms required by
tensor cancellation; two pin the corresponding scalar towers. Exporting any
of them would introduce target-dependent instance paths and could change
definitional equality in downstream tensor expressions.

## Concrete-data audit

`localizationAtPrimeEquiv` contains no selected basis, inverse, or
representative. Its `#print axioms` output may contain `sorryAx` through the
two proposition-valued ideal equalities used by `Ideal.Cotangent.equivOfEq`.
That debt is confined to equality transport; the constituent linear
equivalences and their maps are explicit canonical data.

## Proof-unit manifest

The following theorem bodies are exactly `:= sorry` in
`ReasLib/RingTheory/Ideal/Cotangent/Localization.lean`.

1. `Ideal.Cotangent.map_rid_tensorIdeal_eq_map_localizationAtPrime`
2. `Ideal.Cotangent.map_localizationAtPrime_eq_maximalIdeal`
3. `Ideal.Cotangent.localizationAtPrimeEquiv_finrank`
4. `Ideal.Cotangent.finrank_quotientCotangent_eq_localizationAtPrime`

`Ideal.Cotangent.localizationAtPrimeEquiv` is the explicit data owner and is
not itself a theorem-level placeholder.
