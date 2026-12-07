# API integration rationale: Lemma 10.63.14

The canonical recall is `associatedPrimesOfModule.Quotient.image_comap_eq`. Nesting the theorem
under the quotient operation keeps the exact-associated-prime owner and the quotient map visible
without the former long root declaration; the deprecated root bridge remains in ReasLib while
10.65 consumers migrate.
