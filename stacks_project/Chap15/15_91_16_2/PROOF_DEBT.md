# API Rationale: 15.91.16.2

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.FormalGluing.Single.h0Torsion` | Quotienting `H0` by principal-power torsion gives the canonical torsion-reduced left term and avoids choosing representatives. |
| `LocalizedModule.Away.FormalGluing.Single.localizedBaseRange` | Naming the localized base range isolates the right quotient target used by several maps and exactness statements. |
| `LocalizedModule.Away.FormalGluing.Single.h0TorsionSequence` | The quotient maps are packaged as one sequence so their compatibility is owned once. |
| `LocalizedModule.Away.FormalGluing.Single.h0TorsionSequence_shortExact_of_glueingPair` | The glueing-pair theorem states the exact property of this canonical sequence without mixing proof evidence into its data definition. |

The quotient modules and sequence are concrete owner data; only short exactness is theorem debt.
The API remains generic in the formal-glueing datum and does not assume the original module is
torsion-free.
