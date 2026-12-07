# Proof debt: adjoining roots of a DVR uniformizer

This leaf separates the explicit `AdjoinRoot` model from its arithmetic properties and from the
existential unramified-cover criterion for tame ramification.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `DVR.UniformizerRoot.root_pow` | Computational equation for the explicit distinguished root. | `:= sorry` equality proof |
| `DVR.UniformizerRoot.scalarTower` | Coherence of the explicit base and fraction-field algebra maps. | `:= sorry` proposition-valued instance |
| `DVR.UniformizerRoot.rootRingScalarTower` | Coherence of the root-ring action with the base algebra. | `:= sorry` proposition-valued instance |
| `DVR.UniformizerRoot.fractionPolynomial_irreducible` | Eisenstein irreducibility of `X^n - π` over the fraction field. | `:= sorry` proposition |
| `DVR.UniformizerRoot.fractionPolynomialIrreducible` | Canonical `Fact` consumed by the `AdjoinRoot` field instance. | `:= sorry` proposition-valued instance |
| `DVR.UniformizerRoot.finrank_eq` | Source degree computation. | `:= sorry` proposition |
| `DVR.UniformizerRoot.finiteDimensional` | Canonical finite-dimensionality for nonzero exponent. | `:= sorry` proposition-valued instance |
| `DVR.UniformizerRoot.rootRingIsDomain` | Canonical domain structure on the integral root model. | `:= sorry` proposition-valued instance |
| `DVR.UniformizerRoot.rootRing_isIntegralClosure` | Identifies the explicit quotient with the integral closure. | `:= sorry` proposition |
| `DVR.UniformizerRoot.rootRing_isFractionRing` | Explicit fraction-field comparison theorem. | `:= sorry` proposition |
| `DVR.UniformizerRoot.rootRingIsFractionRing` | Canonical fraction-field instance used by DVR APIs. | `:= sorry` proposition-valued instance |
| `DVR.UniformizerRoot.rootRingIsDVR` | Canonical DVR structure on the explicit root ring. | `:= sorry` proposition-valued instance |
| `DVR.UniformizerRoot.rootRing_isDVR` | Source-facing DVR theorem under explicit hypotheses. | `:= sorry` proposition |
| `DVR.UniformizerRoot.rootRingIsExtension` | Canonical local injective DVR-extension instance. | `:= sorry` proposition-valued instance |
| `DVR.UniformizerRoot.ramificationIndex_eq` | Computes the ramification index as the root exponent. | `:= sorry` proposition |
| `DVR.UniformizerRoot.isTotallyRamified` | Packages unique branch and residue equivalence for the supplied field model. | `:= sorry` proposition |
| `DVR.UniformizerRoot.isTamelyRamified` | Adds the prime-to-residue-characteristic arithmetic hypothesis. | `:= sorry` proposition |
| `DVR.UniformizerRoot.exists_eq_adjoin_root_pow` | Classifies intermediate fields by powers of the distinguished root. | `:= sorry` existential proposition |
| `DVR.UniformizerRoot.isTamelyRamified_tfae_uniformizerRootCover` | Equates tameness with one and uniform families of unramified root covers. | `:= sorry` proposition |

`DVR.UniformizerRoot.HasUnramifiedCover` is an explicit proposition definition.  Its existential
field and algebra structures are the mathematical witnesses asserted by the source and are not
installed globally.

## Proof-unit manifest

All nineteen deferred declarations above are in
`ReasLib/RingTheory/DiscreteValuationRing/Extension/UniformizerRoot.lean`; each declaration is one
independent proof unit and has an immediately following `Proof strategy:` comment.

## Data audit

`polynomial`, `RootRing`, `fractionPolynomial`, `RootExtension`, and `root` are explicit
`Polynomial`/`AdjoinRoot` expressions.  `fractionAlgebra`, `baseAlgebra`, and `rootRingAlgebra` are
explicit canonical algebra constructions.  Their non-Prop carrier, operations, root, and algebra
maps do not use `sorry`; deferred obligations are equations, coherence laws, instances of
proposition-valued classes, or source existence statements.  The owner prints axioms for all
concrete model declarations at the bottom of the file.
