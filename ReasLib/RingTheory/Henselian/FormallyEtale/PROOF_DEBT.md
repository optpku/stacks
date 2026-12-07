# Formal etaleness of henselizations: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `IsHenselizationOf.formallyEtale` | Makes formal etaleness an atomic property of the structural map, reusable independently of any chosen adic ideal. |
| `IsHenselizationOf.formallySmoothForMaximalIdeal` | Provides the canonical maximal-ideal-adic consequence separately, avoiding a stronger or more general topology parameter on the core map theorem. |
| `IsStrictHenselizationOf.formallyEtale` | Gives the strict-henselization map the same property-oriented interface as an ordinary henselization. |
| `IsStrictHenselizationOf.formallySmoothForMaximalIdeal` | Specializes formal smoothness to the target maximal ideal, the topology used by the source lemma. |

The two namespaces remain separate because their structure classes carry
different universal properties. A single strict-henselization theorem can be
instantiated for either strict map appearing in the source tower; no duplicate
owner declaration is needed.

## Exact proof-unit manifest

All four declarations above in
`ReasLib/RingTheory/Henselian/FormallyEtale.lean` have bodies exactly
`:= sorry`.
