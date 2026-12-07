# Proof Debt: Change-of-rings Tor spectral sequence

This leaf owns the change-of-rings Tor spectral-sequence interface for tag `068F`.

## API design reasons

| Owner API | Design reason |
|---|---|
| `pageTwo` | Uses the derived change-of-rings tensor owner so `Tor_m^R(M,S)` retains its canonical `S`-module structure before the outer Tor. |
| `abutment` | Computes `Tor^R(M,N)` in `ModuleCat S`, preserving the action supplied by the `S`-module `N` instead of forgetting and rebuilding it. |
| `ConvergesTo`, `ConvergesTo.spec` | Keep the filtered complex and abutment isomorphisms existential in `Prop`; the API records convergence without selecting spectral-sequence data. |
| `IsChangeOfRings`, `IsChangeOfRings.spec` | Bundle exactly the page-two formula and convergence clause behind a stable predicate. |
| `IsChangeOfRings.pageTwoIso` | Projects the bidegree-specific identification under `Nonempty`, avoiding a globally chosen family of isomorphisms. |
| `IsChangeOfRings.converges` | Projects convergence without exposing the internal filtered-complex witness. |
| `existsChangeOfRings` | States the source theorem as proposition-valued existence, which is the strongest safe interface at statement stage. |

`R` and `S` stay explicit because they determine different module categories and the direction of
restriction/change of rings. The algebra structure remains an ambient instance because it is the
canonical map used by every term. Natural-number Tor degrees are explicit to keep the displayed
homological indexing separate from the negative cohomological page coordinates.

## Proof-unit manifest

The following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Tensor/SpectralSequence/ChangeOfRings.lean`
have body exactly `:= sorry`:

- `CategoryTheory.DerivedCategory.TorSpectralSequence.ChangeOfRings.ConvergesTo.spec`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.ChangeOfRings.IsChangeOfRings.spec`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.ChangeOfRings.IsChangeOfRings.pageTwoIso`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.ChangeOfRings.IsChangeOfRings.converges`;
- `CategoryTheory.DerivedCategory.TorSpectralSequence.ChangeOfRings.existsChangeOfRings`.

Every listed target is a proposition. `pageTwo` and `abutment` are transparent abbreviations over
existing derived tensor, homology, and Tor owners. Their axiom audit inherits `sorryAx` only from
the lower-level proposition-valued derived change-of-rings availability; this leaf does not select
new module, functor, or isomorphism data by `sorry`.
