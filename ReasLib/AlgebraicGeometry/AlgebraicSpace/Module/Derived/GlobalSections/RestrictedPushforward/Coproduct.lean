module

public import Mathlib.Algebra.Category.Grp.AB
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections.Abelian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.RestrictedPushforward.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Permanence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.AbsoluteAffineDiagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute.Permanence
public import ReasLib.CategoryTheory.Preadditive.CompactObject

/-!
# Coproducts and restricted derived global sections

The functor here is the actual inclusion of `D_QCoh` followed by abelian-valued
K-injective derived global sections and degree-zero cohomology. The affine
certificate specializes the qcqs theorem in `GlobalSections.Abelian`; it adds
no further derived-section comparison or preservation hypothesis.

For indices in `Type u`, the source coproducts are supplied by
`DerivedQCoh.hasCoproducts`, the intermediate derived coproducts by the
Grothendieck abelian coproduct owner, and the target coproducts by `AddCommGrpCat`.
In particular empty and infinite small families use the same comparison.

The restricted Leray comparison transports the affine certificate along a
qcqs morphism without a target preservation hypothesis. Over an affine base,
this applies to the actual graph morphism `toSpecGamma X`. For an arbitrary
base, the existing qcqs theorem in `GlobalSections.Abelian` supplies the
certificate directly; the graph target is not assumed to be affine.

Larger indices use the existing nonzero-support and `Shrink` transport, with
explicit source and target coproduct existence and a local Hom universe.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictedPushforward

/-- Degree-zero abelian derived global sections on the actual quasicoherent
derived subcategory. -/
abbrev globalSectionsH0 {S : Scheme.{u}} (X : AlgebraicSpace S) :
    DerivedQCoh X ⥤ AddCommGrpCat.{u} :=
  moduleDerivedQCohGlobalSectionsAb X ⋙
    DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0

/-- An affine target is quasi-compact: transport the compact affine scheme
atlas along its representing isomorphism, only inside this proposition. -/
theorem affine_isQuasiCompact {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsAffine X] : IsQuasiCompact X := by
  obtain ⟨T, hT, ⟨e⟩⟩ := IsAffine.exists_affineScheme (X := X)
  letI := hT
  exact IsQuasiCompact.of_surjective e.inv

/-- Affine degree-zero derived global sections preserve every coproduct
indexed in the scheme universe. No preservation certificate is an input. -/
theorem globalSectionsH0_preservesCoproducts_affine
    {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAffine X] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (globalSectionsH0 X) := by
  letI : IsQuasiCompact X := affine_isQuasiCompact X
  exact moduleDerivedGlobalSectionsAb_h0_preservesCoproducts_qcqs X I

/-- The standard coproduct comparison of the actual affine H⁰ functor is
invertible. Both coproducts exist without additional assumptions on the family. -/
theorem globalSectionsH0_sigmaComparison_isIso
    {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAffine X]
    {I : Type u} (E : I → DerivedQCoh X) :
    IsIso (sigmaComparison (globalSectionsH0 X) E) := by
  letI := globalSectionsH0_preservesCoproducts_affine X I
  infer_instance

/-- The forward comparison is the standard `sigmaComparison`, determined by
the images of the coproduct injections. -/
@[reassoc (attr := simp)]
theorem globalSectionsH0_ι_sigmaComparison
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    {I : Type u} (E : I → DerivedQCoh X) (i : I) :
    Sigma.ι (fun j => (globalSectionsH0 X).obj (E j)) i ≫
        sigmaComparison (globalSectionsH0 X) E =
      (globalSectionsH0 X).map (Sigma.ι E i) :=
  ι_comp_sigmaComparison (globalSectionsH0 X) E i

/-- The unique inverse completion of the specified standard comparison. -/
def globalSectionsH0CoproductIso
    {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAffine X]
    {I : Type u} (E : I → DerivedQCoh X) :
    (∐ fun i => (globalSectionsH0 X).obj (E i)) ≅
      (globalSectionsH0 X).obj (∐ E) := by
  letI := globalSectionsH0_sigmaComparison_isIso X E
  exact asIso (sigmaComparison (globalSectionsH0 X) E)

@[simp]
theorem globalSectionsH0CoproductIso_hom
    {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAffine X]
    {I : Type u} (E : I → DerivedQCoh X) :
    (globalSectionsH0CoproductIso X E).hom =
      sigmaComparison (globalSectionsH0 X) E := rfl

/-- The inverse sends the image of each source injection to its target injection. -/
@[reassoc (attr := simp)]
theorem globalSectionsH0_map_ι_coproductIso_inv
    {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAffine X]
    {I : Type u} (E : I → DerivedQCoh X) (i : I) :
    (globalSectionsH0 X).map (Sigma.ι E i) ≫
        (globalSectionsH0CoproductIso X E).inv =
      Sigma.ι (fun j => (globalSectionsH0 X).obj (E j)) i := by
  letI := globalSectionsH0_sigmaComparison_isIso X E
  exact map_ι_comp_inv_sigmaComparison (globalSectionsH0 X) E i

set_option backward.isDefEq.respectTransparency false in
/-- Leray on the actual restricted pushforward. Its forward map comes from
the specified K-injective model comparison; only that specified map is inverted. -/
def globalSectionsH0PushforwardIso
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    DerivedQCoh.pushforwardCohomologyIn f ⋙ globalSectionsH0 Y ≅
      globalSectionsH0 X :=
  isoWhiskerLeft (DerivedQCoh.inclusion X)
    (isoWhiskerRight (asIso (derivedGammaPushforwardComparisonOfModels f))
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0))

set_option backward.isDefEq.respectTransparency false in
/-- On an object, the restricted H⁰ comparison is homology of the specified
general Leray map on its underlying derived object. -/
@[simp]
theorem globalSectionsH0PushforwardIso_hom_app
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (E : DerivedQCoh X) :
    (globalSectionsH0PushforwardIso f).hom.app E =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((derivedGammaPushforwardComparisonOfModels f).app E.obj) := rfl

/-- A qcqs morphism to an affine target supplies the source H⁰ coproduct
certificate. No preservation certificate on the target is an input. -/
theorem globalSectionsH0_preservesCoproducts_of_affineTarget
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine Y] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (globalSectionsH0 X) := by
  letI := globalSectionsH0_preservesCoproducts_affine Y I
  letI : PreservesColimitsOfShape (Discrete I)
      (DerivedQCoh.pushforwardCohomologyIn f ⋙ globalSectionsH0 Y) := inferInstance
  exact preservesColimitsOfShape_of_natIso (globalSectionsH0PushforwardIso f)

/-- Over an affine base, use the actual morphism to the product with
`Spec Γ(X, 𝒪_X)`, restricted derived pushforward, and the affine certificate. -/
theorem globalSectionsH0_preservesCoproducts_qcqs_affineBase
    {S : Scheme.{u}} [AlgebraicGeometry.IsAffine S] (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (globalSectionsH0 X) := by
  letI := specGamma_isAffine_of_affineBase X
  exact globalSectionsH0_preservesCoproducts_of_affineTarget (toSpecGamma X) I

/-- Over `Spec ℤ`, the composite is the absolute canonical morphism to the
actual affine spectrum, as identified by `toSpecGamma_specZ`. -/
theorem globalSectionsH0_preservesCoproducts_toSpecGamma
    (X : AlgebraicSpace specZ.{u})
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (globalSectionsH0 X) := by
  letI : AlgebraicGeometry.IsAffine
      (overSpecZ (Spec (globalSectionsRing X))).left :=
    inferInstanceAs (AlgebraicGeometry.IsAffine (Spec (globalSectionsRing X)))
  letI : IsAffine (ofOver (overSpecZ (Spec (globalSectionsRing X)))) :=
    instIsAffine_ofOver _
  letI : QuasiCompact (toSpecGamma X ≫ specGammaComparison X) :=
    QuasiCompact.of_isQuasiCompact _
  letI : QuasiSeparated (toSpecGamma X ≫ specGammaComparison X) :=
    QuasiSeparated.of_isAbsolutelyQuasiSeparated _
  exact globalSectionsH0_preservesCoproducts_of_affineTarget
    (toSpecGamma X ≫ specGammaComparison X) I

/-- The existing qcqs theorem applies to the actual H⁰ functor over any base.
It requires only the geometric qcqs hypotheses, with no target certificate. -/
theorem globalSectionsH0_preservesCoproducts_qcqs
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (globalSectionsH0 X) :=
  moduleDerivedGlobalSectionsAb_h0_preservesCoproducts_qcqs X I

/-- The specified standard comparison for every small family on a qcqs space
is invertible, including the empty family. -/
theorem globalSectionsH0_sigmaComparison_isIso_qcqs
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X]
    {I : Type u} (E : I → DerivedQCoh X) :
    IsIso (sigmaComparison (globalSectionsH0 X) E) := by
  letI := globalSectionsH0_preservesCoproducts_qcqs X I
  infer_instance

/-- The unique inverse completion of the qcqs standard coproduct comparison. -/
def globalSectionsH0CoproductIso_qcqs
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X]
    {I : Type u} (E : I → DerivedQCoh X) :
    (∐ fun i => (globalSectionsH0 X).obj (E i)) ≅
      (globalSectionsH0 X).obj (∐ E) := by
  letI := globalSectionsH0_sigmaComparison_isIso_qcqs X E
  exact asIso (sigmaComparison (globalSectionsH0 X) E)

@[simp]
theorem globalSectionsH0CoproductIso_qcqs_hom
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X]
    {I : Type u} (E : I → DerivedQCoh X) :
    (globalSectionsH0CoproductIso_qcqs X E).hom =
      sigmaComparison (globalSectionsH0 X) E := rfl

/-- Reuse nonzero-support shrinking for a larger existing coproduct.
`LocallySmall` is a hypothesis on the source, not a claim that the index is small. -/
theorem globalSectionsH0_preservesCoproducts_large
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X]
    [LocallySmall.{u} (DerivedQCoh X)] (I : Type v)
    [HasColimitsOfShape (Discrete I) (DerivedQCoh X)]
    [HasColimitsOfShape (Discrete I) AddCommGrpCat.{u}] :
    PreservesColimitsOfShape (Discrete I) (globalSectionsH0 X) :=
  Functor.preservesCoproductsOfShape_of_locallySmall (globalSectionsH0 X)
    (globalSectionsH0_preservesCoproducts_qcqs X) I

/-- The same standard comparison for a larger index, with both coproducts
and the source local Hom universe explicitly supplied. -/
theorem globalSectionsH0_sigmaComparison_isIso_large
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X]
    [LocallySmall.{u} (DerivedQCoh X)] {I : Type v}
    [HasColimitsOfShape (Discrete I) (DerivedQCoh X)]
    [HasColimitsOfShape (Discrete I) AddCommGrpCat.{u}]
    (E : I → DerivedQCoh X) :
    IsIso (sigmaComparison (globalSectionsH0 X) E) := by
  letI := globalSectionsH0_preservesCoproducts_large X I
  infer_instance

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictedPushforward
