# API Rationale: Lemma 15.76.2

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.QuotientLifting.exists_termsIn` | Lifts a bounded-above representative whose terms lie in an explicit class across a quotient ring. |

The term class and its lifting hypothesis remain parameters of the owner; the source facade does not
install a local class instance or select representative data.
