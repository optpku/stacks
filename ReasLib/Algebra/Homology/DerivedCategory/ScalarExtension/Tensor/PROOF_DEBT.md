# Proof Debt: Tensor preservation by derived scalar extension

This leaf owns the derived tensor comparison for scalar extension. Tag `068I` uses the inverse
component of its canonical comparison isomorphism.

## API design reasons

| Owner API | Design reason |
|---|---|
| `homotopy`, `derived`, `qh` | Fix the aligned ModuleCat universe used by this facade and name the canonical homotopy and derived categories without creating alternate owners. |
| `homotopyExtension`, `extension` | Keep the pre-localization and derived scalar-extension functors distinct, so their localization counit has an unambiguous type. |
| `homotopyTensor`, `derivedTensor` | Name the source tensor bifunctors once and make the two-variable nature of the comparison visible. |
| `tensorCounit`, `tensorQis` | Expose the canonical derived-tensor model certificate and the exact product quasi-isomorphism property used by the universal construction. |
| `CochainTensorInvertible`, `cochainTensorInvertible` | Separate the proposition that the cochain tensorator is invertible from the comparison isomorphism built with that certificate. The certificate is canonical for scalar extension. |
| `homotopyTensorComparisonOf`, `homotopyTensorComparison` | Offer an explicit-certificate constructor and a canonical convenience view; consumers controlling instances can use the former. |
| `extensionCounit` | Names the localization counit for scalar extension rather than reconstructing it at every comparison. |
| `sourceRaw`, `targetRaw` | Keep the two homotopy-level routes around the tensor/scalar-extension square independently inspectable. |
| `sourceCounit`, `targetCounit` | Record the two left-derived model counits explicitly, including their orientation. |
| `SourceIsLeftDerived`, `TargetIsLeftDerived` | Give proposition-valued names to the two universal-property obligations. |
| `source_isLeftDerived`, `target_isLeftDerived` | Install only canonical proposition-valued model certificates; no functor data is selected by these instances. |
| `comparisonOf`, `comparison` | Separate construction from explicit tensorator/model evidence and the canonical scalar-extension comparison. |
| `comparisonApp`, `comparison_app` | Expose an object component without duplicating the natural transformation and give a stable simplification law. |
| `comparisonInvOf`, `comparisonInv` | Construct the reverse comparison from the source universal property independently of invertibility of the forward map. |
| `comparisonInvApp`, `comparisonInv_app` | Provide the reverse object component and its stable formula. |
| `comparisonInvOf_counit`, `comparisonInv_counit` | State the universal counit equation characterizing the explicit and canonical reverse comparisons. |
| `comparisonOf_isIso`, `comparison_isIso` | Keep invertibility as proposition-valued evidence, separate from the comparison morphism itself. |
| `comparisonIsoOf`, `comparisonIso` | Package the already constructed forward and reverse maps into an isomorphism; the explicit form accepts all certificates. |
| `comparisonIsoApp`, `comparisonIso_app`, `comparisonIso_hom`, `comparisonIso_inv` | Give source-facing component and projection laws without forcing callers to unfold the isomorphism construction. |
| `ambientTensorComparisonOf`, `ambientTensorComparison` | Transport the derived-bifunctor comparison to ambient monoidal tensor only when explicit compatibility is available. |
| `ModelIsNatural` | Names the proposition that a chosen family of fixed-right models is natural in the right variable; the model family itself remains explicit data. |
| `ambientTensorComparisonOfModels` | Builds the ambient comparison from two explicit model families and their naturality certificates rather than synthesizing models globally. |
| `comparisonOf_counit`, `comparison_counit` | State the forward universal counit equation in explicit and canonical forms. |
| `comparisonOf_isComparison`, `comparison_isComparison` | Expose the complete generic comparison predicate for reuse by later universal-property proofs. |

The ring map `sigma` is explicit because it determines every functor and comparison. Ambient
algebra and monoidal structures stay as instances. Explicit-certificate APIs precede canonical
convenience APIs so instance search never hides which tensorator or derived model is used.

## Proof-unit manifest

Only the following declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ScalarExtension/Tensor.lean` still have body exactly
`:= sorry`:

- `CategoryTheory.ModuleCat.DerivedExtension.Tensor.source_isLeftDerived`;
- `CategoryTheory.ModuleCat.DerivedExtension.Tensor.target_isLeftDerived`.

Both targets are proposition-valued universal-property instances. The cochain tensorator
certificate is proved from coproduct preservation. Component formulas are definitional, while the
forward/reverse counit equations, comparison predicate, invertibility, and Iso projection laws now
delegate to the proof-complete `Functor.LeftDerived.TensorComparison` owner. Consequently, this
leaf's comparison API inherits local deferred assumptions only through the two predicates above;
it never replaces a concrete functor, natural transformation, or isomorphism with `sorry`.
