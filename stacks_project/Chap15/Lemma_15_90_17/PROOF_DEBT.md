# API Rationale: Lemma 15.90.17

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.FormalGluing.exists_mapToBaseChangeDescent_of_kernel_cokernel_idealPowerTorsion` | Existential descent for a map into a base-changed module. |
| `LocalizedModule.Away.FormalGluing.mapToBaseChangeKernelIso` | Explicit kernel comparison attached to a chosen descent square. |
| `LocalizedModule.Away.FormalGluing.mapToBaseChangeKernelIso_comm` | Compatibility square with the kernel inclusion. |
| `LocalizedModule.Away.FormalGluing.mapToBaseChangeCokernelIso` | Explicit cokernel comparison for the same orientation. |
| `LocalizedModule.Away.FormalGluing.mapToBaseChangeCokernelIso_comm` | Compatibility square with the cokernel projection. |
| `LocalizedModule.Away.FormalGluing.exists_mapFromBaseChangeDescent_of_kernel_cokernel_idealPowerTorsion` | Existential descent for a map out of a base-changed module. |
| `LocalizedModule.Away.FormalGluing.mapFromBaseChangeKernelIso` | Kernel comparison for the second orientation. |
| `LocalizedModule.Away.FormalGluing.mapFromBaseChangeKernelIso_comm` | Kernel-inclusion compatibility square. |
| `LocalizedModule.Away.FormalGluing.mapFromBaseChangeCokernelIso` | Cokernel comparison for the second orientation. |
| `LocalizedModule.Away.FormalGluing.mapFromBaseChangeCokernelIso_comm` | Cokernel-projection compatibility square. |

Descent remains existential because the descended module and map are noncanonical.  Once a descent
and commutative square are supplied, kernel/cokernel isomorphisms are concrete canonical data with
their defining compatibility laws exposed separately.
