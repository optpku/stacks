# API integration rationale: Remark 10.65.6

The quotient contraction recall now uses `associatedPrimesOfModule.Quotient.image_comap_eq`. This keeps the quotient map and exact-associated-prime owner visible at the call site while leaving the fiber localization comparison unchanged.
