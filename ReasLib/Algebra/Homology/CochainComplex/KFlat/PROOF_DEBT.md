# Proof Debt: K-flat cochain complexes

K-flatness is proposition-valued throughout this owner tree.  The definitions fix no resolution,
factorization, colimit, or tensor comparison.  Specialized ModuleCat leaves discharge ambient
categorical hypotheses while retaining the shape-general theorem as the mathematical core when
one exists.

## Foundational and closure APIs

| Owner API | Design reason | Required mathematical content |
|---|---|---|
| `CochainComplex.IsKFlat` | This is a transparent abbreviation of shape-general `HomologicalComplex.IsKFlat`; the cochain namespace is an ergonomic view, not a second predicate. | No deferred proof. |
| `CochainComplex.IsTermwiseFlat`, `isTermwiseFlat_iff_categorical` | The explicit degreewise `Module.Flat` predicate supports algebraic callers, while the iff is the single migration bridge to the categorical termwise-flat owner. | Identify categorical flatness of every bundled module term with `Module.Flat` in each integer degree. |
| `acyclic_tensorObj_of_isKFlat`, `isKFlat_iff` | The projection and iff expose the defining elimination rule without forcing clients to unfold the generic predicate. | Unfold the shape-general definition and its universal acyclicity condition. |
| `CochainComplex.IsKFlat.quasiIso_tensorHom_left` | This is the primitive fixed-K-flat-factor invariance theorem. It stays coefficient-category generic and requires no resolution choice. | Use the cone characterization of quasi-isomorphisms and K-flat preservation of acyclicity. |
| `CochainComplex.IsKFlat.quasiIso_tensorHom_right` | Varying the K-flat factor against an arbitrary complex needs the explicit ambient `KFlat.HasResolutions` hypothesis; keeping it on this stronger theorem avoids burdening the primitive fixed-factor API. | Replace the arbitrary factor by a K-flat model and use symmetry plus two-out-of-three. |
| `CochainComplex.IsKFlat.extendScalars` | The current owner is a commutative, same-universe ModuleCat specialization because its canonical proof infrastructure is the commutative projection formula. It does not claim the textbook's future side-aware noncommutative generalization. | Combine the extension/restriction projection formula with preservation and reflection of acyclicity under restriction. |
| `CochainComplex.IsKFlat.tensor` | Tensor closure belongs at the arbitrary monoidal preadditive coefficient-category layer, so module, sheaf, and derived clients share one theorem. | Associate a third acyclic tensor factor and apply K-flatness successively. |
| `HomotopyCategory.KFlat.isTriangulated` and the three `IsKFlat.obj*_of_distinguished` theorems | The bundled object-property instance is canonical categorical structure; the three projections are retained separately because callers often possess exactly two vertex hypotheses. | Prove closure under shifts, isomorphisms, and mapping cones, then apply triangulated two-out-of-three. |
| `ShortComplex.ShortExact.isKFlat_X₁`, `isKFlat_X₂`, `isKFlat_X₃` | The three directions remain distinct APIs. The termwise-flat right term is explicit theorem-specific evidence ensuring tensor preserves the relevant short exact row, not a global instance. | Tensor the short exact sequence, use universal exactness from right-term flatness, and apply acyclic two-out-of-three. |
| `CochainComplex.isKFlat_of_boundedAbove_of_flat` | This ModuleCat bridge discharges exact countable-coproduct hypotheses for the generic bounded-above termwise-flat theorem. Boundedness and termwise flatness remain explicit properties of the chosen complex. | Filter by brutal truncations and pass K-flatness through the bounded-above construction. |
| `CochainComplex.IsKFlat.colimit_of_isFiltered`, `isKFlat_colimit_of_isFiltered` | The generic theorem owns exact filtered-colimit closure; the ModuleCat companion supplies the standard exact-colimit and tensor-colimit instances. A sequential system is simply the `ℕ` specialization. | Commute tensor and homology with the filtered colimit and use objectwise K-flatness. |
| `CochainComplex.isKFlat_of_tensor_finitelyPresented_acyclic` | Detection on degree-zero finitely presented modules is genuinely module-specific, so it is not forced into the abstract monoidal owner. The test module and its finite-presentation instance stay quantified in the hypothesis. | Express arbitrary modules as filtered colimits of finitely presented modules and propagate tensor acyclicity through the colimit. |

Every theorem listed above has body exactly `:= sorry`; definitions and abbreviations are explicit.
No deferred declaration in these leaves returns non-`Prop` data.

## Resolution, module invariance, and factorization APIs

| Owner API | Design reason | Required mathematical content |
|---|---|---|
| `CochainComplex.exists_termwiseEpi_kFlatResolution` | The termwise-epimorphism form retains exactly the resolution data used by later lifting arguments. The witness remains under an existential proposition, so the API does not globally choose a resolution. | Construct a termwise-flat K-flat complex mapping quasi-isomorphically and degreewise epimorphically to the input. |
| `CochainComplex.exists_epi_kFlatResolution` | The complex-level epimorphism view is kept separately because categorical localization clients consume `Epi f`, while degreewise arguments consume the previous theorem. | Convert degreewise epimorphisms of module complexes into an epimorphism of complexes. |
| `ModuleCat.KFlat.hasResolutions` | This proposition-valued localization gate packages existence of K-flat covers without selecting one. It belongs to `ModuleCat.KFlat` because the generic homotopy-category predicate is coefficient-category independent. | Derive the generic resolution condition from the module resolution theorem. |
| `ModuleCat.KFlat.TermwiseFlat.hasResolutions` | The stronger good-model gate is separate: termwise flatness is useful for tensor exactness but should not strengthen every K-flat consumer. | Retain the termwise-flat witness while proving the good-model localization condition. |
| `ModuleCat.KFlat.quasiIso_tensorHom_right` | The module specialization discharges the ambient K-flat-resolution hypothesis once. Both endpoint K-flat proofs remain explicit because they are properties of the chosen complexes. | Apply the generic right-variable invariance theorem using module K-flat resolutions. |
| `CochainComplex.exists_kFlat_factorization_up_to_homotopy` | Factorization data stays existential and proposition-valued; no intermediate complex or map is chosen globally. The K-flat-source proof is explicit theorem evidence. | Resolve the target, lift the source map up to homotopy, and retain a quasi-isomorphic K-flat intermediate complex. |
| `CochainComplex.exists_termwiseFlat_kFlat_factorization_up_to_homotopy` | The termwise-flat refinement is separate so callers that only need K-flatness do not carry a stronger hypothesis or conclusion. | Perform the same factorization while preserving termwise flatness of the source in the intermediate model. |

The two `hasResolutions` declarations return `Prop`; they are theorems rather than installed global
instances so import order cannot silently choose a localization model. The factorization and
resolution witnesses occur only inside existential propositions, satisfying the concrete-data
discipline.

## Resolution proof-unit manifest

The following declarations have body exactly `:= sorry`:

- `CochainComplex.exists_termwiseEpi_kFlatResolution` and
  `CochainComplex.exists_epi_kFlatResolution` in
  `ReasLib/Algebra/Homology/CochainComplex/KFlat/ModuleCat/Resolution.lean`;
- `ModuleCat.KFlat.hasResolutions` and `ModuleCat.KFlat.TermwiseFlat.hasResolutions` in the same
  resolution leaf;
- `ModuleCat.KFlat.quasiIso_tensorHom_right` in
  `ReasLib/Algebra/Homology/CochainComplex/KFlat/ModuleCat/QuasiIso.lean`;
- `CochainComplex.exists_kFlat_factorization_up_to_homotopy` and
  `CochainComplex.exists_termwiseFlat_kFlat_factorization_up_to_homotopy` in
  `ReasLib/Algebra/Homology/CochainComplex/KFlat/ModuleCat/Factorization.lean`.
