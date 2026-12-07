# Proof Debt: Tor-independent pushout comparison

## API design reason

`ModuleCat.Pushout.DerivedExtension.TensorProduct.comparisonApp_isIso_of_torIndependent` is a
separate proposition-valued theorem because the comparison map is already concrete in the
`Comparison` owner. Its bundled-module Tor-independence hypothesis is explicit evidence about the
chosen pair of algebras, and the derived object `K` is explicit because it identifies the component.

## Proof-unit manifest

That theorem, in
`ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/Pushout/TorIndependent.lean`, has body
exactly `:= sorry`. It supplies no comparison morphism or inverse data.
