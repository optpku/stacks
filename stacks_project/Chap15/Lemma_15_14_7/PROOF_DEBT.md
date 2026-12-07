# Lemma 15.14.7 API rationale

This file is a tagged recall of
`ReasLib/RingTheory/Henselian/StrictHenselian/AbsolutelyIntegrallyClosed.lean`; it has no
independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `IsAbsolutelyIntegrallyClosed.strictHenselianLocalRing` | Provides the reusable local-ring instance at the natural generality: any local absolutely integrally closed ring is strictly Henselian. |
| `IsAbsolutelyIntegrallyClosed.localizationAtPrime_strictHenselian` | Specializes the instance to localization at an explicit prime, bundling the canonical localization and locality facts needed by geometric callers. |

The selected prime remains an argument, while locality and absolute integral closedness are
canonical instances. No root, residue-field model, or equivalence is chosen by the facade.
