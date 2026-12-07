# API Rationale: Lemma 15.129.2

| Recalled API | Design reason |
|---|---|
| `Module.Projective.exists_free_prod_free` | Every projective module has a complementary free module making the product free, with complement and equivalence returned existentially. |

Projectivity guarantees a splitting but not a canonical complement or basis.  The owner therefore
states existence and does not install free structures for a selected complement globally.
