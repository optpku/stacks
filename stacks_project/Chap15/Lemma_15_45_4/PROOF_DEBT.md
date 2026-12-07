# Lemma 15.45.4 recall audit

| Recalled API | Design reason |
| --- | --- |
| `IsHenselizationOf.isReduced_tfae` | Preserves the three clauses of the source lemma in one proposition. |
| `IsHenselizationOf.isReduced_iff` | Gives ordinary-henselization consumers a direct rewrite. |
| `IsStrictHenselizationOf.isReduced_iff` | Gives strict-henselization consumers the analogous direct rewrite. |

The owner deliberately imposes no Noetherian hypothesis. The public source
import exposes that stronger reusable interface. There are no `:= sorry` proof
units in this facade.
