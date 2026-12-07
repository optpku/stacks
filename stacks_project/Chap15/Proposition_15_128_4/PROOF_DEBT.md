# API Rationale: Proposition 15.128.4

| Recalled API | Design reason |
|---|---|
| `Module.ClosedFiber.sectionDependenceLocus` | The dependence locus of selected sections is a named subset of the spectrum, defined intrinsically by visible fiber dependence. |
| `Module.ClosedFiber.irreducibleComponentsCodimAtLeast` | The codimension condition is stated on irreducible components rather than on a chosen component decomposition. |
| `Module.ClosedFiber.CodimControlledExtension.prescribedValues` | A codimension-controlled extension records that the new section matches all prescribed closed-fiber values. |
| `Module.ClosedFiber.CodimControlledExtension.dependenceLocus_subset` | Its dependence locus is contained in the controlled exceptional set, the geometric core of the construction. |
| `Module.ClosedFiber.CodimControlledExtension.components_codimAtLeast` | Every remaining irreducible component satisfies the required codimension bound. |
| `Module.ClosedFiber.existsSectionWithCodimControlledDependenceLocus` | The existence theorem chooses a section extending the family while improving the dependence-locus codimension. |

The locus and codimension predicate are canonical propositions; `CodimControlledExtension` bundles
the laws of a chosen section; existence remains noncanonical.  Components are quantified rather
than enumerated.
