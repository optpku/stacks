# API Rationale: Lemma 15.91.14

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.Tor.isZero_one_extension_quotientByPowerTorsion_of_glueingPair` | Passing from principal-power quotients to the quotient by all power torsion is the module-level derived consequence; the canonical quotient construction avoids choosing representatives or an ad hoc cokernel. |

`IsZero` is retained because it composes directly with homological APIs and is invariant under the
canonical isomorphisms between quotient models. The theorem needs only the glueing-pair condition
and ordinary module structure, so stronger source-specific hypotheses are deliberately absent.
