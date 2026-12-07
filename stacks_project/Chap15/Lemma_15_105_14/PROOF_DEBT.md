# API Rationale: Lemma 15.105.14

| Recalled API | Design reason |
|---|---|
| `Algebra.WeaklyEtale.of_isLocalization` | Localization structure canonically yields weak etaleness without choosing generators or a finite presentation. |
| `Algebra.WeaklyEtale.of_etale` | Every etale algebra supplies the weaker canonical class through its flat and unramified tensor-square properties. |
| `Algebra.WeaklyEtale.of_isColimit` | Filtered colimits preserve weak etaleness at the invariant algebra level, hiding noncanonical stage presentations. |

These are three independent constructors for the same canonical class.  The colimit theorem is owned
in ReasLib rather than a chapter bridge; no raw ind-etale witness, localization submonoid, or etale
stage is exported by the facade.
