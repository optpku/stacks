# Proof Debt: Coproduct and Biproduct Triangles

`Coproduct.lean` owns the objectwise coproduct data itself.  Its non-Prop
objects and maps are explicit; the following pending items are only equality,
triangle-morphism coherence, universal-property, or distinguishedness proofs.

- `coproductTriangle.mor₁`, `coproductTriangle.mor₂`, and
  `coproductTriangle.mor₃`
- `coproductTriangle.ι_comm₁`, `coproductTriangle.ι_comm₂`, and
  `coproductTriangle.ι_comm₃`
- `coproductTriangle.ι_hom₁`, `coproductTriangle.ι_hom₂`, and
  `coproductTriangle.ι_hom₃`
- `coproductTriangle.desc_comm₁`, `coproductTriangle.desc_comm₂`, and
  `coproductTriangle.desc_comm₃`
- `coproductTriangle.desc_hom₁`, `coproductTriangle.desc_hom₂`, and
  `coproductTriangle.desc_hom₃`
- `coproductTriangle.ι_desc`, `coproductTriangle.hom_ext`,
  `coproductTriangle.cofan_fac`, and `coproductTriangle.cofan_uniq`
- `coproductTriangle_distinguished`

The first four groups are elementary coproduct computations; the final theorem
is the pretriangulated closure statement of Stacks 0CRG.  Consumers should use
the named computations and universal-property API rather than the proof route
through the opposite category.

## Binary Biproducts

`Biproduct.lean` owns the explicit objectwise binary biproduct triangle and
its concrete inclusion, projection, lift, descent, and binary-bicone data.
The data fields of `biproductTriangle` and `biproductTriangle.isBilimit` are
given directly; remaining obligations are only triangle-morphism squares,
binary universal-property equations, or distinguishedness proofs.

- `biproductTriangle.inl_comm₁`, `biproductTriangle.inl_comm₂`, and
  `biproductTriangle.inl_comm₃`, with the symmetric `inr` equations
- `biproductTriangle.fst_comm₁`, `biproductTriangle.fst_comm₂`, and
  `biproductTriangle.fst_comm₃`, with the symmetric `snd` equations
- `biproductTriangle.lift_comm₁`, `biproductTriangle.lift_comm₂`, and
  `biproductTriangle.lift_comm₃`, with the symmetric `desc` equations
- the four inclusion-projection equations, the lift/descent computation
  equations, and the two extensionality theorems
- the uniqueness proof fields of `biproductTriangle.isBilimit`
- `biproductTriangle.distinguished`, its two summand converses, and
  `biproductTriangle.distinguished_iff`

`Biproduct/Map.lean` separately owns the componentwise map, its three
triangle-morphism squares, inclusion/projection naturality, and identity and
composition laws. Consumers should depend on those named operations rather
than reconstructing a componentwise triangle morphism with local choices.

## Special and Co-special Triangles

`Special.lean` owns only proposition-valued triangle properties. Its primitive
data is the three shifted covariant exactness fields of `Triangle.IsSpecial`;
`Triangle.IsCoSpecial` is the canonical opposite-category view and introduces
no independent witness data. The pending proof terms are therefore all
proposition-level transport, exactness, or isomorphism statements:

- unshifted exactness and the three covariant/contravariant factorization APIs
- shifted and unshifted zero-composite consequences
- transport along triangle isomorphisms and closure under shift, rotation, and
  inverse rotation
- `isSpecial_of_distinguished` and `isCoSpecial_of_distinguished`
- the six special/co-special five-lemma-style isomorphism criteria

The shift and rotation instances are canonical consequences of the property;
the distinguishedness bridges deliberately remain explicit theorems rather
than proof-carrying global instances.

## Zero Cones, Completion, and Endomorphism Calculus

`Zero.lean` gives the fixed-morphism forms of Mathlib's zero-third-object
criterion without choosing a cone. `Completion.lean` specializes Mathlib's
triangle-comparison theorem to two distinguished completions of one fixed
first morphism. `Endomorphism.lean` separates the individual-triangle
idempotent calculation from the global idempotent-completeness machinery.
None of these leaves owns non-Prop witness data; the pending terms are the
following proposition-level claims:

- `isIso_iff_forall_isZero_obj₃_of_distinguished`
- `isIso_iff_zeroCone_distinguished`
- `Triangle.existsIsoOfSameMor₁`
- `Triangle.Endomorphism.comp₂_eq_zero`
- `Triangle.Endomorphism.existsIdempotentOfOuter`

Consumers should import `Zero` for zero-cone criteria, `Completion` for
comparison of completions, and `Endomorphism` for idempotent lifting, rather
than depending on a chapter-local lemma or an idempotent-completion
implementation.
