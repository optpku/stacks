# API Rationale: Lemma 15.126.5

| Recalled API | Design reason |
|---|---|
| `exists_mem_heightOne` | Under the stated dimension hypotheses, an element lies in a height-one prime, with the prime returned existentially because no canonical branch exists. |

The API states exactly the prime-existence fact needed by the source.  It neither orders height-one
primes nor installs a chosen prime as global data.
