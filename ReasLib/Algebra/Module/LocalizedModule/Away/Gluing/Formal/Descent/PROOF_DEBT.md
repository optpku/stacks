# API rationale: formal-gluing descent of module maps

The two descent theorems retain the source's genuine existential content.
Once a witness is fixed, all four kernel and cokernel comparison isomorphisms
are explicit composites of preservation and transport isomorphisms.

## Proof-unit manifest

The following theorem bodies in `Formal/Descent.lean` are exactly
`:= sorry`.

1. `LocalizedModule.Away.FormalGluing.exists_mapToBaseChangeDescent_of_kernel_cokernel_idealPowerTorsion`
2. `LocalizedModule.Away.FormalGluing.mapToBaseChange_square_eq`
3. `LocalizedModule.Away.FormalGluing.mapToBaseChangeKernelIso_comm`
4. `LocalizedModule.Away.FormalGluing.mapToBaseChangeCokernelIso_comm`
5. `LocalizedModule.Away.FormalGluing.exists_mapFromBaseChangeDescent_of_kernel_cokernel_idealPowerTorsion`
6. `LocalizedModule.Away.FormalGluing.mapFromBaseChange_square_eq`
7. `LocalizedModule.Away.FormalGluing.mapFromBaseChangeKernelIso_comm`
8. `LocalizedModule.Away.FormalGluing.mapFromBaseChangeCokernelIso_comm`

The local preservation instances use the supplied flatness proof for kernels
and the extension/restriction adjunction for cokernels.  The current facade
uses `ModuleCat.{u}` because mathlib's flat finite-limit owner is aligned at
that universe.  No module, morphism, comparison map, or inverse is a
placeholder.
