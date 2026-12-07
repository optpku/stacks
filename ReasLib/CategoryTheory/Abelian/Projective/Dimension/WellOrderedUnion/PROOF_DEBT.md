# Proof Debt: Well-Ordered Projective-Dimension Unions

`Submodule.lower` and `Submodule.successiveQuotient` are explicit lattice constructions and carry
no proof debt.  The main theorem is proposition-valued.  Its intended proof must not import a
chapter file: the direct-sum devissage currently developed for Chap10 Lemma 10.84.2 first needs a
neutral ReasLib owner.

| Owner | Proof unit | Required mathematical content |
| --- | --- | --- |
| `DirectSumDevissage` prerequisite | well-ordered direct-sum decomposition | Promote the chapter 10.84.2 decomposition machinery to a neutral owner before using it here. |
| `WellOrderedUnion` | `HasProjectiveDimensionLE.of_wellOrdered_union` | Reindex the well-order by its ordinal type, split the zero-dimensional case into projective successive factors through the promoted devissage owner, and induct on the bound using free covers and the short-exact projective-dimension inequalities. |
