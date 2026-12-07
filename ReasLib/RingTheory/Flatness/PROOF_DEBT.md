# Flatness Proof Debt

The nilpotent flatness owners keep their scalar restrictions and quotient models explicit.  The
remaining obligations are proposition-valued theorem proofs; no concrete module, ring map, or
quotient data is selected by `sorry`.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Nilpotent` | `Module.Flat.Nilpotent.of_quotient_flat_of_tensorMul_injective` | Apply the nilpotent ideal flatness criterion to the injective ideal-tensor multiplication map. |
| `Nilpotent` | `Module.Flat.Nilpotent.of_injective_algebraMap` | Iterate the contracted-ideal criterion along an injective algebra map. |
| `Nilpotent` | `Module.Flat.Nilpotent.of_quotient_flat_of_flat` | Transport flatness of the extended-ideal quotient and base-flatness to flatness over the target ring. |
| `Nilpotent` | `Module.Flat.Nilpotent.of_quotient_flat_of_flat_tower` | Apply the preceding target-ring criterion to `RestrictScalars S S' M` without adding local scalar instances. |
| `Artinian` | `Module.Flat.Artinian.of_injective_algebraMap` | Use nilpotence of the Artinian Jacobson radical and projectivity of the semisimple quotient to apply the nilpotent criterion. |
| `ArtinianLocal` | `Module.Flat.ArtinianLocal.iff_quotient_flat_and_tensorMul_injective`, `Module.Flat.ArtinianLocal.iff_quotient_flat_and_tor_one` | Prove the ideal-tensor criterion for a proper ideal in an Artinian local ring, then derive the source-facing `Tor₁` form from the quotient-first bridge. |
| `LocalRing` | `Module.Flat.LocalRing.iff_free`, `Module.Flat.LocalRing.iff_projective`, `Module.Flat.LocalRing.tfae_free_projective` | Lift a residue-field basis through the nilpotent maximal ideal and use the standard free/projective implications over a local ring. |
| `Flat/LocallyNilpotent/Fiber` | `Module.Flat.LocallyNilpotent.of_fiber_flat`, `RingHom.Flat.atPrime_of_locally_nilpotent_fiber`, `RingHom.EssFinitePresentation.atPrime_of_locally_nilpotent_fiber` | Apply the locally nilpotent quotient-fiber criterion and its prime-local flatness and essential-finite-presentation consequences. |
| `NilpotentFiber` | `RingHom.Flat.Nilpotent.atPrime_of_quotient_flat` | Combine nilpotent quotient flatness, base flatness, and the nontrivial-fiber hypothesis. |
| `Integral` | `Module.Flat.Integral.of_finitePresentation_mvPolynomial` | Spread a finite polynomial-module presentation to a finite injective integral stage, descend flatness there, and transport it back by base change. |
