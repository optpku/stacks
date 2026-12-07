# API rationale: Lemma 10.61.1

The old chapter file contained several private lemmas for a proof by contradiction through an
isolated generic point and successive principal quotients.  None was referenced outside that file,
so they are not reusable API.  The mathematical contract is now owned by
`PrimeSpectrum.infinite_coe_of_ne_bot_of_two_le_ringKrullDim`.

The source-facing bridge preserves the exact historical name and keeps the Stacks tag.  New code
should import `ReasLib.RingTheory.KrullDimension.OpenSubset` and use the spectrum namespace.  The
owner records why the open is bundled, why nonemptiness is `U ≠ ⊥`, and why the three structural
typeclasses remain explicit.
