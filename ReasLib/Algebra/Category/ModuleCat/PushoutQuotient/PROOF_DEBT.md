# Pushout-quotient proof debt

This manifest lists every direct `sorry` in
`ReasLib.Algebra.Category.ModuleCat.PushoutQuotient`. The quotient, its structure maps,
the linear universal map, the pushout cocone, its colimit witness, and the comparison
isomorphism are explicit. Only the following proposition-valued kernel computations remain.

- `ModuleCat.PushoutQuotient.ker_inl`: identify the preimage of the relation range under
  `n |-> (n, 0)` with `Submodule.map f (LinearMap.ker g)`.
- `ModuleCat.PushoutQuotient.ker_inr`: symmetrically identify the preimage under
  `p |-> (0, p)` with `Submodule.map g (LinearMap.ker f)`.
- `ModuleCat.PushoutQuotient.ker_inl_comp`: use `ker_inl` to identify the kernel of the
  common source map with `LinearMap.ker f sup LinearMap.ker g`.
