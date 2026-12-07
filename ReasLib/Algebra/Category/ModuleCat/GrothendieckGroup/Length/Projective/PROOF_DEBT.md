# Projective rank and finite-length comparison proof debt

Both declarations are proposition-valued; this leaf introduces no chosen module, comparison map,
or equivalence data.

Reuse assessment: `new_owner` for the comparison square, with `reuse_existing` for both
Grothendieck-group maps, projective rank, and the standard multiplication homomorphism.

| API | Proof obligation |
| --- | --- |
| `CategoryTheory.ModuleCat.K0.finiteLength_comp_projectiveToFinite` | Evaluate both homomorphisms on finite-projective generators.  Use finite projective freeness over a local ring and `Module.length_of_free_of_finite` to identify length with `length_R(R) * rank`. |
| `CategoryTheory.ModuleCat.K0.finiteLength_projectiveToFinite` | Evaluate the homomorphism identity at the selected Grothendieck class. |

## API design reasons

- The map-level equality is primary: it is the commutative square and composes directly with later
  Grothendieck-group maps.  The pointwise theorem is retained as stable simp/rewrite glue.
- `ModuleCat.K0` owns both Grothendieck groups and their comparison map, so the namespace permits
  short names without repeating `projectiveGrothendieckGroup` at the root.
- `IsArtinianRing R` supplies finite composition length; `IsLocalRing R` supplies the projective
  rank map through finite-projective freeness.  Neither assumption is promoted to a broader owner.
- The theorem is universe-polymorphic in finite modules.  No residue-field generator is selected,
  so the same-universe restriction of `finiteLengthEquiv` is unnecessary here.
- Multiplication by `length_R(R)` is expressed with `AddMonoidHom.mulLeft`; a second named wrapper
  would add no mathematical structure or downstream capability.
