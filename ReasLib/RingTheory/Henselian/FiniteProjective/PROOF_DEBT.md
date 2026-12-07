# Finite-projective reduction: API design and proof debt

This leaf owns reduction modulo an ideal on the full subcategory of finite-projective modules and
the henselian-pair comparison API for tag `0D4A`.  The category and scalar-extension functor remain
the canonical Mathlib/ReasLib objects; the leaf does not introduce a parallel module structure.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `finiteProjectiveReduction_property` | 5/5 | `ObjectProperty.lift` needs precisely the fact that scalar extension along `R → R ⧸ I` preserves finite generation and projectivity. Naming that Prop keeps the proof obligation separate from the functor's object and morphism data. | `:= sorry` |
| `finiteProjectiveReductionFunctor` | 5/5 | Reduction is the canonical `ModuleCat.extendScalars` functor restricted to the finite-projective full subcategories. Using `ObjectProperty.lift` preserves the ambient functor definitionally and avoids hand-built object or morphism maps. | explicit data; only the subcategory-membership proof field inherits `sorryAx` |
| `finiteProjectiveReduction_isoClasses_bijective_of_henselianRing` | 5/5 | Isomorphism classes are the invariant stated by the source. `Function.Bijective` records both essential object lifting and reflection without selecting a noncanonical inverse on quotient classes. | `:= sorry` |
| `exists_finiteProjective_lift_of_henselianRing` | 5/5 | This atomic surjectivity consequence is the form downstream constructions need. The result is existential and the isomorphism is wrapped in `Nonempty`, so no arbitrary lift or chosen categorical isomorphism becomes public data. | `:= sorry` |
| `finiteProjective_iso_of_quotient_iso_of_henselianRing` | 4/5 | This is the injectivity/reflection half at object level. Keeping it separate avoids forcing callers to unfold `isomorphismClasses` and quotient representatives. | `:= sorry` |

`I : Ideal R` is explicit because reduction depends on a selected ideal. `HenselianRing R I` is a
bracketed parameter because it is canonical structure on the pair and should be available to
typeclass search. The module objects themselves live in `ModuleCat.FiniteProjective`, whose bundled
property supplies the finite and projective instances; the API does not rebuild them with local
instances.

The axiom audit of `finiteProjectiveReductionFunctor` includes `sorryAx` only through the
Prop-valued membership evidence passed to `ObjectProperty.lift`. Its underlying objects are
canonical scalar extensions and its morphisms are those of `ModuleCat.extendScalars`; no carrier,
linear map, or functor action is selected by `sorry`.

## Exact proof-unit manifest

All deferred declarations are in `ReasLib/RingTheory/Henselian/FiniteProjective.lean` and have
bodies exactly `:= sorry`.

1. `finiteProjectiveReduction_property` -- combine preservation of `Module.Finite` and
   `Module.Projective` under scalar extension.
2. `finiteProjectiveReduction_isoClasses_bijective_of_henselianRing` -- prove the henselian
   bijection on finite-projective isomorphism classes.
3. `exists_finiteProjective_lift_of_henselianRing` -- extract an object-level lift from the
   surjective half of that bijection.
4. `finiteProjective_iso_of_quotient_iso_of_henselianRing` -- reflect a reduced isomorphism to an
   isomorphism over `R`.
