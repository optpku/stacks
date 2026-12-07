# Proof Debt: Finite Filtered Derived Categories

The modules in this directory own the finite filtered derived category and its
bounded localization API.  `Quotient.Category` and
`Quotient.functor` are directly Mathlib's canonical localization
carrier and quotient for `finiteQuasiIso`.  Constructions that descend
associated graded take an explicit inversion certificate, so the deferred
source bridge is never captured invisibly by non-Prop functor data.

Some concrete functors inherit ordinary functor-law proof debt from the lower
filtered-complex layer.  That is distinct from a chosen localization witness:
the data owners expose every additional mathematical certificate as an
explicit parameter.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Derived/Triangulated` | `Acyclic.eqHomologicalKernel`, `Acyclic.trW_eq_quasiIso`, `Acyclic.isTriangulated`, and the acyclic-subcategory closure instances | Identify associated-graded acyclicity with the homological kernel and transport the standard triangulated/localization structure. |
| `Derived/Triangulated` | `Acyclic.kernel_eq`, `Acyclic.existsHomologyFactorization` | Compute the kernel and factor degree-zero associated-graded homology through the finite filtered localization. |
| `Derived/Triangulated` | `QuasiIso.hasLeftCalculus`, `QuasiIso.compatibleWithTriangulation`, `QuasiIso.isSaturated` | Supply the Prop-valued Verdier hypotheses that enhance the already-defined canonical localization. |
| `Derived/Triangulated` | `AssociatedGraded.Lift.isTriangulated`, `GradedPiece.Lift.isTriangulated` | Transport exactness through associated-graded descent and derived evaluation after the Verdier enhancement is available. |
| `Derived/AssociatedGraded` | `AssociatedGraded.inverts` | Associated graded sends finite filtered quasi-isomorphisms to ordinary quasi-isomorphisms. `AssociatedGraded.lift` requires this fact as an explicit argument. |
| `Derived/BoundedQuasiIso` | `Plus.QuasiIso.iff`, `Minus.QuasiIso.iff`, `Bounded.QuasiIso.iff`, the three acyclic `iff` lemmas, and the three `Acyclic.trW` equalities | Restrict finite quasi-isomorphisms and finite acyclics along the bounded homotopy inclusions. |
| `Derived/BoundedLocalization` | `Plus.Quotient.objMem`, `Minus.Quotient.objMem`, `Bounded.Quotient.objMem` | Associated graded sends each bounded finite filtered homotopy object to the corresponding bounded ordinary derived object. |
| `Derived/BoundedLocalization` | the three `kernel_eq` and `isLocalization` declarations under `Plus.Quotient`, `Minus.Quotient`, and `Bounded.Quotient` | Prove the three bounded finite filtered quotient functors are the expected localizations and compute their kernels. |
| `CategoryTheory/Localization/Lifting/Computation` | `Localization.Lifting.iso.hom_naturality`, `Localization.Lifting.iso.inv_naturality`, and `Localization.Lifting.map_localization` | Expose model-independent naturality and map computation for every localization lifting; all three bounded finite filtered quotient lifts reuse this owner. |
| `Derived/BoundedFunctor` | `Plus.GradedPiece.inverts`, `Minus.GradedPiece.inverts`, `Bounded.GradedPiece.inverts` | A bounded finite filtered quasi-isomorphism remains a quasi-isomorphism after taking one associated-graded piece. |
| `Derived/BoundedFunctor` | `Plus.Forget.inverts`, `Minus.Forget.inverts`, `Bounded.Forget.inverts` | A bounded finite filtered quasi-isomorphism becomes an ordinary quasi-isomorphism after forgetting the finite filtration. |
| `Derived/BoundedFunctor/AssociatedGraded` | `Plus.AssociatedGraded.inverts`, `Minus.AssociatedGraded.inverts`, `Bounded.AssociatedGraded.inverts` | A bounded finite filtered quasi-isomorphism becomes a quasi-isomorphism after taking the whole associated graded. The corresponding `lift` and `facIso` declarations take the inversion certificate explicitly. |
| `Derived/BoundedFunctor/Comparison` | the three `AssociatedGraded.compInclusionIso` declarations | Compare each bounded whole-associated-graded functor with the unbounded one after the canonical bounded-derived inclusion; the proof is inherited from the generic bounded comparison owner. |
| `Derived/BoundedFunctor/{AssociatedGraded,GradedPiece,Forget}/Computation` | the `facIso_hom_naturality` and `facIso_inv_naturality` pairs in each `Plus`, `Minus`, and `Bounded` namespace | Expose both map directions of every bounded factorization comparison. These are Prop-valued rewrite bridges; they do not add a second functor or hide a localization certificate. |
| `Derived/Injective` | `Plus.FilteredInjective.isEquivalence` | Prove that bounded-below finite filtered-injective complexes compute the bounded-below finite filtered derived category. The certificate-taking `equivalenceOf` has an explicit input; the canonical specialization has the separate construction debt described below. |
| `Derived/Preadditive` | `FilteredInjective.rightOrthogonal`, `FilteredInjective.isLocal`, `Locality.precompBijective`, and `Locality.mapBijective` | Show that normalized bounded-below filtered-injective homotopy objects are right-orthogonal to finite filtered acyclics and hence local for finite filtered quasi-isomorphisms. |
| `Derived/InjectiveHomotopy` | `FilteredInjective.nullHomotopy` | Translate finite-filtered acyclic orthogonality into the concrete null-homotopy statement for cochain maps into bounded-below filtered-injective complexes. |
| `Derived/Forget/Homology` | `Forget.Homology.factorIso_hom_app`, `Forget.Homology.factorIso_inv_app` | Expose the objectwise computation of derived homology after forgetting a finite filtration. |
| `Derived/AssociatedGraded/Homology` | `AssociatedGraded.Homology.factorIso_hom_app`, `AssociatedGraded.Homology.factorIso_inv_app` | Expose the objectwise computation of derived homology after finite associated graded. |
| `Derived/GradedPiece/Homology` | `GradedPiece.Homology.factorIso_hom_app`, `GradedPiece.Homology.factorIso_inv_app` | Expose the objectwise computation of derived homology after a finite associated-graded piece. |
| `Derived/Forget/Computation` | `Forget.Computation.facIso_hom_naturality`, `Forget.Computation.facIso_inv_naturality` | Provide map-level naturality equations for the forgetful derived factorization. |
| `Derived/AssociatedGraded/Computation` | `AssociatedGraded.Computation.facIso_hom_naturality`, `AssociatedGraded.Computation.facIso_inv_naturality` | Provide map-level naturality equations for the associated-graded derived factorization. |
| `Derived/GradedPiece/Computation` | `GradedPiece.Computation.facIso_hom_naturality`, `GradedPiece.Computation.facIso_inv_naturality` | Provide map-level naturality equations for derived graded-piece factorizations. |
| `Derived/GradedObject/Computation` | `Graded.Computation.evalIso_hom_app`, `Graded.Computation.evalIso_inv_app` | Compute evaluation of the graded-object-valued finite derived functor. |
| `Derived/BoundedFunctor/RightDerived` | the `fac`, `fac_app`, `inv_fac`, and `inv_fac_app` declarations under `Plus.GradedPiece.RightDerived` and `Plus.Forget.RightDerived` | Expose both directions of the uniqueness comparison for bounded-below right-derived functors without requiring clients to unfold Mathlib's Kan-extension constructor. |
| `Derived/BoundedFunctor/LeftDerived` | the `fac`, `fac_app`, `inv_fac`, and `inv_fac_app` declarations under `Minus.GradedPiece.LeftDerived` and `Minus.Forget.LeftDerived` | Expose both directions of the uniqueness comparison for bounded-above left-derived functors without requiring clients to unfold Mathlib's Kan-extension constructor. |

The definitions `Quotient.Category` and `Quotient.functor` do
not hide a chosen localization model. `AssociatedGraded.lift`,
the unbounded `GradedPiece.lift`, the three bounded target
categories, the quotient lifts under `Plus.Quotient`, `Minus.Quotient`, and
`Bounded.Quotient`, the bounded
graded-piece and forgetful functors, and the filtered-injective comparison take
`AssociatedGraded.Inverts` explicitly whenever that certificate is
needed. `FilteredInjective.homotopy` remains independent of this descent
certificate.

The canonical `Plus.FilteredInjective.equivalenceOfEnoughInjectives` still extracts its inverse,
unit, and counit from the admitted `isEquivalence` certificate. This is missing construction
data, rather than ordinary proof-law debt. Its `equivalenceOfEnoughInjectives_inverse` theorem
still only restates that choice. The derived comparison `RightDerived.isoOfEnoughInjectives`
inherits this gap.

The data supplied by an explicit strict filtered-injective resolution are already usable:
`resolutionObj` and `resolutionMap` take the homotopy images of its stored complex and map;
`resolutionComparison` takes the homotopy class of its stored comparison;
`rightResolution` packages these as a localizer right resolution. The isomorphism
`resolutionIso` uses that comparison and its formal inverse in the canonical localization,
with computation lemmas for both directions. These constructions do not choose a resolution
or a lift. Completing the canonical inverse requires actual constructors for strict
filtered-injective resolutions and homotopy lifts; the existing `Resolution.nonempty` and
`exists_homotopy_lift` are admitted existence statements and cannot supply those data.
