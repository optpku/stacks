module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.CohomologyProduct
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Homology
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor.Monoidal
public import ReasLib.CategoryTheory.Functor.Derived.TensorComparison
public import ReasLib.CategoryTheory.Monoidal.Functor.TensorComparison
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Model
import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.KFlat
import ReasLib.Algebra.Homology.CochainComplex.KFlat.Tensor
import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Tensor preservation for derived scalar extension

@stack 064M

This leaf owns the derived tensor comparison attached to extension of scalars.  The homotopy-level
tensorator and the two left-derived model conditions are named separately, so downstream proofs can
reuse exactly the certificate they have.  The optional bridge to the ambient derived-category
tensor is explicit: no monoidal structure or model identification is manufactured here.

The convenience aliases in this file use the aligned module universe `ModuleCat.{u, u}`.  The
carrier-polymorphic scalar-extension and `RHom.At` APIs remain the owners for independent ring and
carrier universes.  The model-family bridge also expects its `Model` values to be built over the
ambient `MonoidalCategory` instances in scope; downstream code should preserve those instances
rather than rebinding them locally.
-/

open CategoryTheory CategoryTheory.DerivedCategory CategoryTheory.Limits
  CategoryTheory.MonoidalCategory ComplexShape
open CategoryTheory.Functor.LeftDerived

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedExtension.Tensor

variable {R S : Type u} [CommRing R] [CommRing S]
variable (σ : R →+* S)

/-- `064M:` The homotopy category of modules over a commutative ring in the aligned universe. -/
@[stacks 064M "aligned module homotopy category"]
abbrev homotopy (A : Type u) [CommRing A] :=
  HomotopyCategory (ModuleCat.{u} A) (up ℤ)

/-- `064M:` The derived category of modules over a commutative ring in the aligned universe. -/
@[stacks 064M "aligned module derived category"]
abbrev derived (A : Type u) [CommRing A] :=
  DerivedCategory (ModuleCat.{u} A)

/-- `064M:` The canonical homotopy-to-derived localization for aligned module categories. -/
@[stacks 064M "aligned module localization"]
abbrev qh (A : Type u) [CommRing A] : homotopy A ⥤ derived A :=
  DerivedCategory.Qh

/-- `064M:` Extension of scalars on aligned module homotopy categories. -/
@[stacks 064M "homotopy extension of scalars"]
abbrev homotopyExtension : homotopy R ⥤ homotopy S :=
  (ModuleCat.extendScalars σ).mapHomotopyCategory (up ℤ)

/-- `064M:` The canonical aligned derived extension-of-scalars functor. -/
@[stacks 064M "aligned derived extension of scalars"]
abbrev extension : derived R ⥤ derived S :=
  ModuleCat.derivedExtensionOfScalars.{u, u, u} σ

/-- `064M:` The tensor bifunctor on aligned module homotopy categories. -/
@[stacks 064M "homotopy tensor bifunctor for modules"]
abbrev homotopyTensor (A : Type u) [CommRing A] :
    homotopy A × homotopy A ⥤ homotopy A :=
  MonoidalCategory.tensor (homotopy A)

/-- `064M:` The canonical two-variable derived tensor bifunctor on aligned module categories. -/
@[stacks 064M "derived tensor bifunctor for modules"]
abbrev derivedTensor (A : Type u) [CommRing A] :
    derived A × derived A ⥤ derived A :=
  DerivedCategory.DerivedTensor.Bifunctor.functor

/-- `064M:` The canonical counit from the two-variable derived tensor to homotopy-level tensor. -/
@[stacks 064M "derived tensor counit for aligned modules"]
noncomputable abbrev tensorCounit (A : Type u) [CommRing A] :
    (qh A).prod (qh A) ⋙ derivedTensor A ⟶ homotopyTensor A ⋙ qh A :=
  DerivedCategory.DerivedTensor.Bifunctor.counit ≫
    (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorIso
      (C := ModuleCat.{u} A)).inv

/-- `07A4:` The Prop-valued invertibility condition for the cochain tensor comparison of scalar
extension. -/
@[stacks 07A4 "invertible cochain tensor comparison condition"]
abbrev CochainTensorInvertible (σ : R →+* S) : Prop :=
  Functor.Homotopy.Cochain.TensorComparison.IsInvertible
    (ModuleCat.extendScalars.{u, u, u} σ)

/-- `07A4:` Extension of scalars has invertible cochain tensor comparison.  The canonical instance
reduces to preservation of the coproducts defining totalized tensor complexes. -/
@[stacks 07A4 "invertible cochain tensor comparison for scalar extension"]
instance cochainTensorInvertible (σ : R →+* S) : CochainTensorInvertible σ := by
  intro K L
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
  rw [Functor.Homotopy.Cochain.tensorComparison_isIso_iff_homotopyEquivalence]
  haveI := Functor.Cochain.tensorComparison_isIso_of_preservesColimits
    (ModuleCat.extendScalars.{u, u, u} σ) K L
  exact (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).1
    (inferInstance : IsIso ((HomotopyCategory.quotient (ModuleCat.{u} S) (up ℤ)).map
      (Functor.Cochain.tensorComparison
        (ModuleCat.extendScalars.{u, u, u} σ) K L)))

/-- `07A4:` The homotopy-level tensor comparison as an isomorphism from an explicit invertibility
certificate. -/
@[stacks 07A4 "homotopy tensor comparison from an explicit certificate"]
noncomputable def homotopyTensorComparisonOf
    (h : CochainTensorInvertible σ) :
      (homotopyExtension σ).prod (homotopyExtension σ) ⋙ homotopyTensor S ≅
      homotopyTensor R ⋙ homotopyExtension σ :=
  (Functor.TensorComparison.ofCoreMonoidal (homotopyExtension σ)
    (Functor.Homotopy.Cochain.coreMonoidalOf
      (ModuleCat.extendScalars.{u, u, u} σ) h)).symm

/-- `07A4:` The canonical homotopy-level tensor comparison, using the named scalar-extension
invertibility instance. -/
@[stacks 07A4 "canonical homotopy tensor comparison for scalar extension"]
noncomputable abbrev homotopyTensorComparison :
    (homotopyExtension σ).prod (homotopyExtension σ) ⋙ homotopyTensor S ≅
      homotopyTensor R ⋙ homotopyExtension σ :=
  homotopyTensorComparisonOf σ (inferInstance)

/-- `064M:` The localization counit for aligned derived extension of scalars. -/
@[stacks 064M "derived scalar-extension localization counit"]
noncomputable abbrev extensionCounit :
    (qh R) ⋙ extension σ ⟶ homotopyExtension σ ⋙ qh S :=
  ModuleCat.derivedExtensionOfScalarsCounit σ

/-- `064M:` The product of quasi-isomorphisms used by the two-variable derived tensor model. -/
@[stacks 064M "product quasi-isomorphism property for tensor"]
abbrev tensorQis (A : Type u) [CommRing A] :
    MorphismProperty (homotopy A × homotopy A) :=
  DerivedCategory.DerivedTensor.Bifunctor.qis (C := ModuleCat.{u} A)

/-- `064M:` The raw source functor for tensoring before extension of scalars. -/
@[stacks 064M "raw source tensor-extension functor"]
noncomputable abbrev sourceRaw : homotopy R × homotopy R ⥤ derived S :=
  Functor.LeftDerived.TensorComparison.sourceRaw
    (qh S) (homotopyExtension σ) (homotopyTensor R)

/-- `064M:` The raw target functor for extension of scalars in both variables before tensoring. -/
@[stacks 064M "raw target tensor-extension functor"]
noncomputable abbrev targetRaw : homotopy R × homotopy R ⥤ derived S :=
  Functor.LeftDerived.TensorComparison.targetRaw
    (qh S) (homotopyExtension σ) (homotopyTensor S)

/-- `064M:` The source-model counit for derived tensor followed by scalar extension. -/
@[stacks 064M "source derived tensor-extension counit"]
noncomputable abbrev sourceCounit :
    (qh R).prod (qh R) ⋙ (derivedTensor R ⋙ extension σ) ⟶ sourceRaw σ :=
  Functor.LeftDerived.TensorComparison.sourceCounit
    (qh R) (qh S) (homotopyExtension σ) (extension σ)
    (homotopyTensor R) (derivedTensor R) (extensionCounit σ)
    (tensorCounit R)

/-- `064M:` The target-model counit for scalar extension in both variables followed by derived
tensoring. -/
@[stacks 064M "target derived tensor-extension counit"]
noncomputable abbrev targetCounit :
    (qh R).prod (qh R) ⋙ ((extension σ).prod (extension σ) ⋙ derivedTensor S) ⟶
      targetRaw σ :=
  Functor.LeftDerived.TensorComparison.targetCounit
    (qh R) (qh S) (homotopyExtension σ) (extension σ)
    (homotopyTensor S) (derivedTensor S) (extensionCounit σ)
    (tensorCounit S)

/-- `064M:` The source model predicate for the scalar-extension tensor comparison. -/
@[stacks 064M "source left-derived tensor-extension model"]
abbrev SourceIsLeftDerived : Prop :=
  (derivedTensor R ⋙ extension σ).IsLeftDerivedFunctor
    (sourceCounit σ) (tensorQis R)

/-- `064M:` The target model predicate for the scalar-extension tensor comparison. -/
@[stacks 064M "target left-derived tensor-extension model"]
abbrev TargetIsLeftDerived : Prop :=
  ((extension σ).prod (extension σ) ⋙ derivedTensor S).IsLeftDerivedFunctor
    (targetCounit σ) (tensorQis R)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Certify the specified counit using its values on an augmented replacement.
The computation isomorphism uses the localized augmentation and this same counit. -/
private theorem sourceModel_of_replacement
    {C D H : Type*} [Category* C] [Category* D] [Category* H]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    (P : C ⥤ C) (η : P ⟶ 𝟭 C) (hη : ∀ A, W (η.app A))
    (F : C ⥤ H) (T : D ⥤ H) (ε : L ⋙ T ⟶ F)
    (hε : ∀ A, IsIso (ε.app (P.obj A))) : T.IsLeftDerivedFunctor ε W := by
  let θ : P ⋙ (L ⋙ T) ⟶ L ⋙ T :=
    Functor.whiskerRight η (L ⋙ T) ≫ (Functor.leftUnitor (L ⋙ T)).hom
  have hθ (A : C) : IsIso (θ.app A) := by
    haveI : IsIso (L.map (η.app A)) := by
      simpa only [Localization.isoOfHom_hom] using
        (Localization.isoOfHom L W (η.app A) (hη A)).isIso_hom
    change IsIso (T.map (L.map (η.app A)) ≫ 𝟙 _)
    infer_instance
  letI : ∀ A, IsIso (θ.app A) := hθ
  letI : IsIso θ := NatIso.isIso_of_isIso_app θ
  letI : ∀ A, IsIso ((Functor.whiskerLeft P ε).app A) := hε
  letI : IsIso (Functor.whiskerLeft P ε) :=
    NatIso.isIso_of_isIso_app (Functor.whiskerLeft P ε)
  let e : L ⋙ T ≅ P ⋙ F :=
    (asIso θ).symm ≪≫ asIso (Functor.whiskerLeft P ε)
  have hAug (A : C) : IsIso (F.map (η.app (P.obj A))) := by
    let f : P.obj (P.obj A) ⟶ P.obj A := η.app (P.obj A)
    haveI : IsIso (L.map f) := Localization.inverts L W f (hη (P.obj A))
    letI := hε A
    letI := hε (P.obj A)
    have hi : IsIso (T.map (L.map f) ≫ ε.app (P.obj A)) := by infer_instance
    have hn := ε.naturality f
    change T.map (L.map f) ≫ ε.app (P.obj A) =
      ε.app (P.obj (P.obj A)) ≫ F.map f at hn
    rw [hn] at hi
    exact (isIso_comp_left_iff _ _).mp hi
  have hn : θ ≫ ε = Functor.whiskerLeft P ε ≫
      Functor.whiskerRight η F ≫ (Functor.leftUnitor F).hom := by
    ext A
    simpa [θ, Category.id_comp, Category.comp_id] using ε.naturality (η.app A)
  have hc : Functor.LeftDerived.Deformation.counit L P η F T e = ε := by
    simpa [Functor.LeftDerived.Deformation.counit, e, Category.assoc] using
      congrArg (fun f => inv θ ≫ f) hn.symm
  rw [← hc]
  exact Functor.LeftDerived.Deformation.isLeftDerived L W P η hη F T e hAug


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transport K-flat scalar-extension computation to the homotopy counit. -/
private theorem scalarCounit_isIso (σ : R →+* S) (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : K.IsKFlat) :
    IsIso ((extensionCounit σ).app
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj K)) := by
  have h := ModuleCat.DerivedExtension.counit_isIso_of_isKFlat σ K
    ((CochainComplex.isKFlatOver_iff_isKFlat K).mpr hK)
  dsimp only [ModuleCat.derivedExtensionComplexCounit,
    Functor.LeftDerived.Homotopy.cochainCounit, NatTrans.comp_app] at h
  rw [isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff] at h
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transport K-flat tensor computation to the specified homotopy tensor counit. -/
private theorem tensorCounit_isIso (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.IsKFlat) :
    IsIso ((tensorCounit R).app
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj K,
        (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj L)) := by
  have h := DerivedCategory.DerivedTensor.Bifunctor.counitAppOfComplex_isIso_of_isKFlat_left
    K L ((CochainComplex.isKFlatOver_iff_isKFlat K).mpr hK)
  rw [DerivedCategory.DerivedTensor.Bifunctor.counitAppOfComplex_isIso_iff] at h
  letI := h
  dsimp only [tensorCounit, NatTrans.comp_app]
  infer_instance


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Two K-flat inputs also compute the iterated source counit: their tensor is K-flat,
so its subsequent scalar-extension counit is invertible. -/
private theorem sourceCounit_isIso_of_isKFlat (σ : R →+* S)
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.IsKFlat) (hL : L.IsKFlat) :
    IsIso ((sourceCounit σ).app
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj K,
        (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj L)) := by
  let q := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
  let e : (homotopyTensor R).obj (q.obj K, q.obj L) ≅ q.obj (K ⊗ L) :=
    Functor.Monoidal.μIso q K L
  haveI : IsIso ((extensionCounit σ).app (q.obj (K ⊗ L))) :=
    scalarCounit_isIso σ (K ⊗ L) (CochainComplex.IsKFlat.tensor hK hL)
  have hn := (extensionCounit σ).naturality e.hom
  have hi : IsIso (((qh R) ⋙ extension σ).map e.hom ≫
      (extensionCounit σ).app (q.obj (K ⊗ L))) := by infer_instance
  rw [hn] at hi
  haveI : IsIso ((extensionCounit σ).app ((homotopyTensor R).obj (q.obj K, q.obj L))) :=
    (isIso_comp_right_iff _ _).mp hi
  haveI := tensorCounit_isIso K L hK
  rw [Functor.LeftDerived.TensorComparison.sourceCounit_app]
  infer_instance


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- `064M:` The source model is the canonical left-derived model for the tensor-extension source. -/
@[stacks 064M "source left-derived tensor-extension instance"]
instance source_isLeftDerived (σ : R →+* S) : SourceIsLeftDerived σ := by
  let q := DerivedCategory.DerivedTensor.Bifunctor.complexQuotient (C := ModuleCat.{u} R)
  let V := (HomologicalComplex.homotopyEquivalences (ModuleCat.{u} R) (up ℤ)).prod
    (HomologicalComplex.homotopyEquivalences (ModuleCat.{u} R) (up ℤ))
  let L := (qh R).prod (qh R)
  let U := (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ)).prod
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))
  let P := (ModuleCat.CellReplacement.functor R).prod (ModuleCat.CellReplacement.functor R)
  let η := (ModuleCat.CellReplacement.augmentationNatTrans R).prod
    (ModuleCat.CellReplacement.augmentationNatTrans R)
  let T := derivedTensor R ⋙ extension σ
  let ε : (q ⋙ L) ⋙ T ⟶ q ⋙ sourceRaw σ :=
    (Functor.associator q L T).hom ≫ Functor.whiskerLeft q (sourceCounit σ)
  letI : (q ⋙ L).IsLocalization U := Functor.IsLocalization.of_iso U
    (DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso
      (C := ModuleCat.{u} R)).symm
  have hη (A) : U (η.app A) :=
    ⟨ModuleCat.CellReplacement.augmentation_quasiIso_base A.1,
      ModuleCat.CellReplacement.augmentation_quasiIso_base A.2⟩
  have hε (A) : IsIso (ε.app (P.obj A)) := by
    change IsIso (𝟙 _ ≫ (sourceCounit σ).app (q.obj (P.obj A)))
    rw [Category.id_comp]
    exact sourceCounit_isIso_of_isKFlat σ
      (ModuleCat.CellReplacement.replacement A.1)
      (ModuleCat.CellReplacement.replacement A.2)
      (ModuleCat.DerivedTensorConstruction.replacement_isKFlat R A.1)
      (ModuleCat.DerivedTensorConstruction.replacement_isKFlat R A.2)
  have h := sourceModel_of_replacement (q ⋙ L) U P η hη (q ⋙ sourceRaw σ) T ε hε
  letI : T.IsRightKanExtension ε := h.isRightKanExtension
  obtain ⟨w⟩ := Functor.IsRightKanExtension.nonempty_isUniversal (F' := T) (α := ε)
  exact ⟨⟨⟨Functor.LeftDerived.Deformation.terminalWitnessOfPrecomp q V L
    (sourceRaw σ) T (sourceCounit σ) w⟩⟩⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On K-flat inputs the specified target counit computes tensoring the two extended
complexes. Extension of scalars preserves K-flatness, so the tensor counit also computes. -/
private theorem targetCounit_isIso_of_isKFlat (σ : R →+* S)
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.IsKFlat) (hL : L.IsKFlat) :
    IsIso ((targetCounit σ).app
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj K,
        (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj L)) := by
  let q := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
  let F := (ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)
  let qS := HomotopyCategory.quotient (ModuleCat.{u} S) (up ℤ)
  let eK := ((ModuleCat.extendScalars σ).mapHomotopyCategoryFactors (up ℤ)).app K
  let eL := ((ModuleCat.extendScalars σ).mapHomotopyCategoryFactors (up ℤ)).app L
  let f : ((homotopyExtension σ).prod (homotopyExtension σ)).obj (q.obj K, q.obj L) ⟶
      (qS.obj (F.obj K), qS.obj (F.obj L)) := Prod.mkHom eK.hom eL.hom
  haveI : IsIso f := (eK.prod eL).isIso_hom
  haveI : IsIso ((tensorCounit S).app (qS.obj (F.obj K), qS.obj (F.obj L))) :=
    tensorCounit_isIso (F.obj K) (F.obj L) (hK.extendScalars σ)
  have hn := (tensorCounit S).naturality f
  have hi : IsIso ((((qh S).prod (qh S)) ⋙ derivedTensor S).map f ≫
      (tensorCounit S).app (qS.obj (F.obj K), qS.obj (F.obj L))) := by infer_instance
  rw [hn] at hi
  haveI : IsIso ((tensorCounit S).app
      (((homotopyExtension σ).prod (homotopyExtension σ)).obj (q.obj K, q.obj L))) :=
    (isIso_comp_right_iff _ _).mp hi
  haveI := scalarCounit_isIso σ K hK
  haveI := scalarCounit_isIso σ L hL
  haveI : IsIso (Prod.mkHom ((extensionCounit σ).app (q.obj K))
      ((extensionCounit σ).app (q.obj L))) :=
    ((asIso ((extensionCounit σ).app (q.obj K))).prod
      (asIso ((extensionCounit σ).app (q.obj L)))).isIso_hom
  rw [Functor.LeftDerived.TensorComparison.targetCounit_app]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- `064M:` The target model is the canonical left-derived model for the tensor-extension target. -/
@[stacks 064M "target left-derived tensor-extension instance"]
instance target_isLeftDerived (σ : R →+* S) : TargetIsLeftDerived σ := by
  let q := DerivedCategory.DerivedTensor.Bifunctor.complexQuotient (C := ModuleCat.{u} R)
  let V := (HomologicalComplex.homotopyEquivalences (ModuleCat.{u} R) (up ℤ)).prod
    (HomologicalComplex.homotopyEquivalences (ModuleCat.{u} R) (up ℤ))
  let L := (qh R).prod (qh R)
  let U := (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ)).prod
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))
  let P := (ModuleCat.CellReplacement.functor R).prod (ModuleCat.CellReplacement.functor R)
  let η := (ModuleCat.CellReplacement.augmentationNatTrans R).prod
    (ModuleCat.CellReplacement.augmentationNatTrans R)
  let T := (extension σ).prod (extension σ) ⋙ derivedTensor S
  let ε : (q ⋙ L) ⋙ T ⟶ q ⋙ targetRaw σ :=
    (Functor.associator q L T).hom ≫ Functor.whiskerLeft q (targetCounit σ)
  letI : (q ⋙ L).IsLocalization U := Functor.IsLocalization.of_iso U
    (DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso
      (C := ModuleCat.{u} R)).symm
  have hη (A) : U (η.app A) :=
    ⟨ModuleCat.CellReplacement.augmentation_quasiIso_base A.1,
      ModuleCat.CellReplacement.augmentation_quasiIso_base A.2⟩
  have hε (A) : IsIso (ε.app (P.obj A)) := by
    change IsIso (𝟙 _ ≫ (targetCounit σ).app (q.obj (P.obj A)))
    rw [Category.id_comp]
    exact targetCounit_isIso_of_isKFlat σ
      (ModuleCat.CellReplacement.replacement A.1)
      (ModuleCat.CellReplacement.replacement A.2)
      (ModuleCat.DerivedTensorConstruction.replacement_isKFlat R A.1)
      (ModuleCat.DerivedTensorConstruction.replacement_isKFlat R A.2)
  have h := sourceModel_of_replacement (q ⋙ L) U P η hη (q ⋙ targetRaw σ) T ε hε
  letI : T.IsRightKanExtension ε := h.isRightKanExtension
  obtain ⟨w⟩ := Functor.IsRightKanExtension.nonempty_isUniversal (F' := T) (α := ε)
  exact ⟨⟨⟨Functor.LeftDerived.Deformation.terminalWitnessOfPrecomp q V L
    (targetRaw σ) T (targetCounit σ) w⟩⟩⟩

/-- `064M:` The derived tensor-preservation comparison from an explicit homotopy tensorator and
target-model certificate. -/
@[stacks 064M "derived tensor comparison from explicit certificates"]
noncomputable def comparisonOf
    (τ : (homotopyExtension σ).prod (homotopyExtension σ) ⋙ homotopyTensor S ≅
      homotopyTensor R ⋙ homotopyExtension σ)
    (hTarget : TargetIsLeftDerived σ) :
    derivedTensor R ⋙ extension σ ⟶
      (extension σ).prod (extension σ) ⋙ derivedTensor S :=
  Functor.LeftDerived.TensorComparison.comparisonOf
    (qh R) (qh S) (homotopyExtension σ) (extension σ)
    (homotopyTensor R) (homotopyTensor S) (derivedTensor R) (derivedTensor S)
    (tensorQis R) (extensionCounit σ) (tensorCounit R) (tensorCounit S) τ hTarget

/-- `064M:` The canonical derived tensor-preservation comparison for scalar extension. -/
@[stacks 064M "canonical derived tensor comparison for scalar extension"]
noncomputable def comparison :
    derivedTensor R ⋙ extension σ ⟶
      (extension σ).prod (extension σ) ⋙ derivedTensor S :=
  comparisonOf σ (homotopyTensorComparison σ) (target_isLeftDerived σ)

/-- `064M:` The component of the canonical derived tensor comparison at `(K,L)`. -/
@[stacks 064M "canonical derived tensor comparison component"]
noncomputable abbrev comparisonApp (K L : derived R) :
    (derivedTensor R ⋙ extension σ).obj (K, L) ⟶
      ((extension σ).prod (extension σ) ⋙ derivedTensor S).obj (K, L) :=
  (comparison σ).app (K, L)

/-- `064M:` The named component agrees with the canonical scalar-extension comparison. -/
@[simp, stacks 064M "canonical derived tensor comparison component formula"]
theorem comparison_app (K L : derived R) :
    (comparison σ).app (K, L) = comparisonApp σ K L := rfl

/-- `064M:` The reverse derived tensor comparison from an explicit homotopy tensorator and
source-model certificate. -/
@[stacks 064M "reverse derived tensor comparison from explicit certificates"]
noncomputable def comparisonInvOf
    (τ : (homotopyExtension σ).prod (homotopyExtension σ) ⋙ homotopyTensor S ≅
      homotopyTensor R ⋙ homotopyExtension σ)
    (hSource : SourceIsLeftDerived σ) :
    (extension σ).prod (extension σ) ⋙ derivedTensor S ⟶
      derivedTensor R ⋙ extension σ :=
  Functor.LeftDerived.TensorComparison.comparisonInvOf
    (qh R) (qh S) (homotopyExtension σ) (extension σ)
    (homotopyTensor R) (homotopyTensor S) (derivedTensor R) (derivedTensor S)
    (tensorQis R) (extensionCounit σ) (tensorCounit R) (tensorCounit S) τ hSource

/-- `064M:` The canonical reverse derived tensor comparison for scalar extension. -/
@[stacks 064M "canonical reverse derived tensor comparison for scalar extension"]
noncomputable def comparisonInv :
    (extension σ).prod (extension σ) ⋙ derivedTensor S ⟶
      derivedTensor R ⋙ extension σ :=
  comparisonInvOf σ (homotopyTensorComparison σ) (source_isLeftDerived σ)

/-- `064M:` The component of the reverse derived tensor comparison at `(K,L)`. -/
@[stacks 064M "reverse derived tensor comparison component"]
noncomputable abbrev comparisonInvApp (K L : derived R) :
    ((extension σ).prod (extension σ) ⋙ derivedTensor S).obj (K, L) ⟶
      (derivedTensor R ⋙ extension σ).obj (K, L) :=
  (comparisonInv σ).app (K, L)

/-- `064M:` The named reverse component agrees with the canonical reverse comparison. -/
@[simp, stacks 064M "reverse derived tensor comparison component formula"]
theorem comparisonInv_app (K L : derived R) :
    (comparisonInv σ).app (K, L) = comparisonInvApp σ K L := rfl

/-- `064M:` The reverse explicit scalar-extension comparison satisfies the source-facing counit
equation. -/
@[stacks 064M "explicit reverse scalar-extension tensor comparison counit"]
theorem comparisonInvOf_counit
    (τ : (homotopyExtension σ).prod (homotopyExtension σ) ⋙ homotopyTensor S ≅
      homotopyTensor R ⋙ homotopyExtension σ)
    (hSource : SourceIsLeftDerived σ) :
    Functor.whiskerLeft ((qh R).prod (qh R)) (comparisonInvOf σ τ hSource) ≫
      sourceCounit σ =
        targetCounit σ ≫
          (Functor.LeftDerived.TensorComparison.rawComparisonIso
            (qh S) (homotopyExtension σ) (homotopyTensor R) (homotopyTensor S) τ).hom := by
  exact Functor.LeftDerived.TensorComparison.comparisonInvOf_counit
    (qh R) (qh S) (homotopyExtension σ) (extension σ)
    (homotopyTensor R) (homotopyTensor S) (derivedTensor R) (derivedTensor S)
    (tensorQis R) (extensionCounit σ) (tensorCounit R) (tensorCounit S) τ hSource

/-- `064M:` The canonical reverse scalar-extension comparison satisfies the source-facing counit
equation. -/
@[stacks 064M "canonical reverse scalar-extension tensor comparison counit"]
theorem comparisonInv_counit :
    Functor.whiskerLeft ((qh R).prod (qh R)) (comparisonInv σ) ≫ sourceCounit σ =
      targetCounit σ ≫
        (Functor.LeftDerived.TensorComparison.rawComparisonIso
          (qh S) (homotopyExtension σ) (homotopyTensor R) (homotopyTensor S)
          (homotopyTensorComparison σ)).hom := by
  exact Functor.LeftDerived.TensorComparison.comparisonInv_counit
    (qh R) (qh S) (homotopyExtension σ) (extension σ)
    (homotopyTensor R) (homotopyTensor S) (derivedTensor R) (derivedTensor S)
    (tensorQis R) (extensionCounit σ) (tensorCounit R) (tensorCounit S)
    (homotopyTensorComparison σ)

/-- `064M:` The explicit scalar-extension tensor comparison is invertible when both supplied
iterated models satisfy their left-derived universal properties. -/
@[stacks 064M "explicit scalar-extension tensor comparison criterion"]
theorem comparisonOf_isIso
    (τ : (homotopyExtension σ).prod (homotopyExtension σ) ⋙ homotopyTensor S ≅
      homotopyTensor R ⋙ homotopyExtension σ)
    (hSource : SourceIsLeftDerived σ) (hTarget : TargetIsLeftDerived σ) :
    IsIso (comparisonOf σ τ hTarget) := by
  change IsIso
    (Functor.LeftDerived.TensorComparison.comparisonIsoOf
      (qh R) (qh S) (homotopyExtension σ) (extension σ)
      (homotopyTensor R) (homotopyTensor S) (derivedTensor R) (derivedTensor S)
      (tensorQis R) (extensionCounit σ) (tensorCounit R) (tensorCounit S) τ
      hSource hTarget).hom
  infer_instance

/-- `064M:` The canonical scalar-extension tensor comparison is invertible. -/
@[stacks 064M "canonical scalar-extension tensor comparison isomorphism instance"]
instance comparison_isIso : IsIso (comparison σ) :=
  comparisonOf_isIso σ (homotopyTensorComparison σ)
    (source_isLeftDerived σ) (target_isLeftDerived σ)

/-- `064M:` The derived scalar-extension tensor comparison as an isomorphism with explicit
forward and reverse natural transformations. -/
@[stacks 064M "derived scalar-extension tensor comparison from explicit certificates"]
noncomputable def comparisonIsoOf
    (τ : (homotopyExtension σ).prod (homotopyExtension σ) ⋙ homotopyTensor S ≅
      homotopyTensor R ⋙ homotopyExtension σ)
    (hSource : SourceIsLeftDerived σ) (hTarget : TargetIsLeftDerived σ) :
    derivedTensor R ⋙ extension σ ≅
      (extension σ).prod (extension σ) ⋙ derivedTensor S :=
  Functor.LeftDerived.TensorComparison.comparisonIsoOf
    (qh R) (qh S) (homotopyExtension σ) (extension σ)
    (homotopyTensor R) (homotopyTensor S) (derivedTensor R) (derivedTensor S)
    (tensorQis R) (extensionCounit σ) (tensorCounit R) (tensorCounit S) τ
    hSource hTarget

/-- `064M:` The canonical aligned scalar-extension tensor comparison isomorphism. -/
@[stacks 064M, stacks 068I "canonical aligned scalar-extension tensor comparison isomorphism"]
noncomputable def comparisonIso :
    derivedTensor R ⋙ extension σ ≅
      (extension σ).prod (extension σ) ⋙ derivedTensor S :=
  comparisonIsoOf σ (homotopyTensorComparison σ)
    (source_isLeftDerived σ) (target_isLeftDerived σ)

/-- `064M:` The component isomorphism of the canonical scalar-extension tensor comparison. -/
@[stacks 064M, stacks 068I "canonical derived tensor comparison component isomorphism"]
noncomputable abbrev comparisonIsoApp (K L : derived R) :
    (derivedTensor R ⋙ extension σ).obj (K, L) ≅
      ((extension σ).prod (extension σ) ⋙ derivedTensor S).obj (K, L) :=
  (comparisonIso σ).app (K, L)

/-- `064M:` The component isomorphism is the canonical comparison component. -/
@[simp, stacks 064M "canonical derived tensor comparison component isomorphism formula"]
theorem comparisonIso_app (K L : derived R) :
    (comparisonIso σ).app (K, L) = comparisonIsoApp σ K L := rfl

/-- `064M:` The forward map of the canonical scalar-extension tensor comparison isomorphism. -/
@[simp, stacks 064M "canonical scalar-extension tensor comparison isomorphism hom"]
theorem comparisonIso_hom : (comparisonIso σ).hom = comparison σ := rfl

/-- `064M:` The reverse map of the canonical scalar-extension tensor comparison isomorphism. -/
@[simp, stacks 064M "canonical scalar-extension tensor comparison isomorphism inv"]
theorem comparisonIso_inv : (comparisonIso σ).inv = comparisonInv σ := rfl

/-- `08I3:` Transport a derived scalar-extension tensor comparison to the ambient derived-category
tensor from explicit model isomorphisms. -/
@[stacks 08I3 "ambient tensor comparison from explicit derived models"]
noncomputable def ambientTensorComparisonOf
    (τ : (homotopyExtension σ).prod (homotopyExtension σ) ⋙ homotopyTensor S ≅
      homotopyTensor R ⋙ homotopyExtension σ)
    (hSource : SourceIsLeftDerived σ) (hTarget : TargetIsLeftDerived σ)
    [MonoidalCategory (derived R)] [MonoidalCategory (derived S)]
    (eR : derivedTensor R ≅ MonoidalCategory.tensor (derived R))
    (eS : derivedTensor S ≅ MonoidalCategory.tensor (derived S)) :
    Functor.TensorComparison (extension σ) :=
  Functor.TensorComparison.ofBifunctorIso
    (extension σ) (comparisonIsoOf σ τ hSource hTarget) eR eS

/-- `08I3:` The ambient tensor comparison using the canonical aligned model certificates. -/
@[stacks 08I3 "canonical ambient tensor comparison for scalar extension"]
noncomputable def ambientTensorComparison
    [MonoidalCategory (derived R)] [MonoidalCategory (derived S)]
    (eR : derivedTensor R ≅ MonoidalCategory.tensor (derived R))
    (eS : derivedTensor S ≅ MonoidalCategory.tensor (derived S)) :
    Functor.TensorComparison (extension σ) :=
  Functor.TensorComparison.ofBifunctorIso
    (extension σ) (comparisonIso σ) eR eS

/-- `08I3:` Two-variable naturality of the ambient comparison associated to a fixed-right model
family.  It is explicit because the model family itself is only pointwise in the right factor. -/
@[stacks 08I3 "fixed-right model bifunctor naturality"]
abbrev ModelIsNatural (A : Type u) [CommRing A]
    [MonoidalCategory (derived A)]
    (M : DerivedTensor.Right.Monoidal.Model (C := ModuleCat.{u} A)) : Prop :=
  DerivedTensor.Bifunctor.Monoidal.IsNaturalOf M
    (fun E => ModuleCat.derivedTensorBifunctorRightCompatible A E)

/-- `08I3:` Build the ambient scalar-extension tensor comparison from fixed-right model families
and explicit certificates that their pointwise comparisons are natural in both variables. -/
@[stacks 08I3 "ambient tensor comparison from coherent fixed-right models"]
noncomputable def ambientTensorComparisonOfModels
    [MonoidalCategory (derived R)] [MonoidalCategory (derived S)]
    (MR : DerivedTensor.Right.Monoidal.Model
      (C := ModuleCat.{u} R))
    (MS : DerivedTensor.Right.Monoidal.Model
      (C := ModuleCat.{u} S))
    (hR : ModelIsNatural R MR)
    (hS : ModelIsNatural S MS) :
    Functor.TensorComparison (extension σ) :=
  ambientTensorComparison σ
    (DerivedTensor.Bifunctor.Monoidal.functorIsoTensorOf
      (C := ModuleCat.{u} R) MR
      (fun E => ModuleCat.derivedTensorBifunctorRightCompatible R E) hR)
    (DerivedTensor.Bifunctor.Monoidal.functorIsoTensorOf
      (C := ModuleCat.{u} S) MS
      (fun E => ModuleCat.derivedTensorBifunctorRightCompatible S E) hS)

/-- `064M:` The counit equation characterizing an explicit derived scalar-extension tensor
comparison. -/
@[stacks 064M "explicit scalar-extension tensor comparison counit equation"]
theorem comparisonOf_counit
    (τ : (homotopyExtension σ).prod (homotopyExtension σ) ⋙ homotopyTensor S ≅
      homotopyTensor R ⋙ homotopyExtension σ)
    (hTarget : TargetIsLeftDerived σ) :
    Functor.whiskerLeft ((qh R).prod (qh R)) (comparisonOf σ τ hTarget) ≫ targetCounit σ =
      sourceCounit σ ≫
        (Functor.LeftDerived.TensorComparison.rawComparisonIso
          (qh S) (homotopyExtension σ) (homotopyTensor R) (homotopyTensor S) τ).inv := by
  exact Functor.LeftDerived.TensorComparison.comparisonOf_counit
    (qh R) (qh S) (homotopyExtension σ) (extension σ)
    (homotopyTensor R) (homotopyTensor S) (derivedTensor R) (derivedTensor S)
    (tensorQis R) (extensionCounit σ) (tensorCounit R) (tensorCounit S) τ hTarget

/-- `064M:` The counit equation characterizing the canonical derived scalar-extension tensor
comparison. -/
@[stacks 064M "canonical scalar-extension tensor comparison counit equation"]
theorem comparison_counit :
    Functor.whiskerLeft ((qh R).prod (qh R)) (comparison σ) ≫ targetCounit σ =
      sourceCounit σ ≫
        (Functor.LeftDerived.TensorComparison.rawComparisonIso
          (qh S) (homotopyExtension σ) (homotopyTensor R) (homotopyTensor S)
          (homotopyTensorComparison σ)).inv := by
  exact Functor.LeftDerived.TensorComparison.comparison_counit
    (qh R) (qh S) (homotopyExtension σ) (extension σ)
    (homotopyTensor R) (homotopyTensor S) (derivedTensor R) (derivedTensor S)
    (tensorQis R) (extensionCounit σ) (tensorCounit R) (tensorCounit S)
    (homotopyTensorComparison σ)

/-- `064M:` The generic specification of an explicit scalar-extension tensor comparison. -/
@[stacks 064M "explicit scalar-extension tensor comparison specification"]
theorem comparisonOf_isComparison
    (τ : (homotopyExtension σ).prod (homotopyExtension σ) ⋙ homotopyTensor S ≅
      homotopyTensor R ⋙ homotopyExtension σ)
    (hTarget : TargetIsLeftDerived σ) :
    Functor.LeftDerived.TensorComparison.IsComparison
      (qh R) (qh S) (homotopyExtension σ) (extension σ)
      (homotopyTensor R) (homotopyTensor S) (derivedTensor R) (derivedTensor S)
      (extensionCounit σ) (tensorCounit R) (tensorCounit S) τ
      (comparisonOf σ τ hTarget) := by
  exact Functor.LeftDerived.TensorComparison.comparisonOf_isComparison
    (qh R) (qh S) (homotopyExtension σ) (extension σ)
    (homotopyTensor R) (homotopyTensor S) (derivedTensor R) (derivedTensor S)
    (tensorQis R) (extensionCounit σ) (tensorCounit R) (tensorCounit S) τ hTarget

/-- `064M:` The generic specification of the canonical scalar-extension tensor comparison. -/
@[stacks 064M "canonical scalar-extension tensor comparison specification"]
theorem comparison_isComparison :
    Functor.LeftDerived.TensorComparison.IsComparison
      (qh R) (qh S) (homotopyExtension σ) (extension σ)
      (homotopyTensor R) (homotopyTensor S) (derivedTensor R) (derivedTensor S)
      (extensionCounit σ) (tensorCounit R) (tensorCounit S)
      (homotopyTensorComparison σ) (comparison σ) := by
  exact Functor.LeftDerived.TensorComparison.comparison_isComparison
    (qh R) (qh S) (homotopyExtension σ) (extension σ)
    (homotopyTensor R) (homotopyTensor S) (derivedTensor R) (derivedTensor S)
    (tensorQis R) (extensionCounit σ) (tensorCounit R) (tensorCounit S)
    (homotopyTensorComparison σ)

section CochainCounits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

attribute [local instance] ModuleCat.hasDerivedCategory ModuleCat.monoidalCategory
  ModuleCat.cochainMonoidalCategory ModuleCat.homotopyMonoidalCategory

private theorem tensorCounit_app_eq_bifunctorCounit (A B : homotopy R) :
    (tensorCounit R).app (A, B) =
      (DerivedCategory.DerivedTensor.Bifunctor.counit (C := ModuleCat.{u} R)).app (A, B) := by
  simp [tensorCounit, DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorIso,
    DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorIsoApp]

private theorem tensorCounit_onCochains (A B : CochainComplex (ModuleCat.{u} R) ℤ) :
    DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ A B =
      (tensorCounit R).app
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj A,
          (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj B) ≫
      DerivedCategory.Qh.map (Functor.LaxMonoidal.μ
        (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)) A B) := by
  rw [tensorCounit_app_eq_bifunctorCounit]
  simp [DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ,
    DerivedCategory.DerivedTensor.Bifunctor.counitAppOfComplex,
    DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso,
    DerivedCategory.quotientCompQhIso, HomologicalComplexUpToQuasiIso.quotientCompQhIso]
  change (𝟙 _ ≫ (DerivedCategory.DerivedTensor.Bifunctor.counit (C := ModuleCat.{u} R)).app
    ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj A,
      (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj B) ≫
      DerivedCategory.Qh.map (Functor.LaxMonoidal.μ
        (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)) A B) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

private theorem extensionCounit_onCochains (σ : R →+* S) (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    (ModuleCat.derivedExtensionComplexCounit.{u, u} σ).app A =
      (extensionCounit σ).app ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj A) := by
  simp [ModuleCat.derivedExtensionComplexCounit, Functor.LeftDerived.Homotopy.cochainCounit,
    Functor.Homotopy.cochainIso, DerivedCategory.quotientCompQhIso,
    HomologicalComplexUpToQuasiIso.quotientCompQhIso, Functor.mapHomotopyCategoryFactors]
  change (extension σ).map (𝟙 _) ≫
    (extensionCounit σ).app ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj A) ≫
    𝟙 _ ≫ (qh S).map (𝟙 _) ≫ 𝟙 _ = _
  rw [(extension σ).map_id, (qh S).map_id, Category.id_comp, Category.comp_id]
  let e := (extensionCounit σ).app
    ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj A)
  change e ≫ 𝟙 _ ≫ 𝟙 _ = e
  simp only [Category.comp_id]

private theorem comparisonApp_counit_homotopyTensorComparison (σ : R →+* S) (A B : homotopy R) :
    comparisonApp σ ((qh R).obj A) ((qh R).obj B) ≫
      (derivedTensor S).map (Prod.mkHom ((extensionCounit σ).app A) ((extensionCounit σ).app B)) ≫
      (tensorCounit S).app ((homotopyExtension σ).obj A, (homotopyExtension σ).obj B) ≫
      (qh S).map ((homotopyTensorComparison σ).hom.app (A, B)) =
    (extension σ).map ((tensorCounit R).app (A, B)) ≫
      (extensionCounit σ).app ((homotopyTensor R).obj (A, B)) := by
  have h := congrArg (fun f => f ≫
    (qh S).map ((homotopyTensorComparison σ).hom.app (A, B)))
    (congr_app (comparison_counit σ) (A, B))
  simpa [Functor.LeftDerived.TensorComparison.targetCounit_app,
    Functor.LeftDerived.TensorComparison.sourceCounit_app,
    Functor.LeftDerived.TensorComparison.rawComparisonIso, ← Functor.map_comp,
    Category.assoc] using h

private theorem homotopyTensorComparison_onCochains (σ : R →+* S)
    (A B : CochainComplex (ModuleCat.{u} R) ℤ) :
    let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
    let qS := HomotopyCategory.quotient (ModuleCat.{u} S) (up ℤ)
    let E := (ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)
    (homotopyTensorComparison σ).hom.app (qR.obj A, qR.obj B) ≫
      (homotopyExtension σ).map (Functor.LaxMonoidal.μ qR A B) =
    Functor.LaxMonoidal.μ qS (E.obj A) (E.obj B) ≫
      qS.map (Functor.Cochain.tensorComparison (ModuleCat.extendScalars σ) A B) := by
  dsimp only
  change Functor.Homotopy.Cochain.tensorComparison (ModuleCat.extendScalars σ)
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj A)
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj B) ≫ _ = _
  rw [Functor.Homotopy.Cochain.tensorComparison_quotient]
  simp [Functor.Homotopy.tensorPreFactors, Functor.Homotopy.tensorPostFactors,
    Functor.mapHomotopyCategoryFactors, Category.assoc, ← Functor.map_comp]
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ Functor.LaxMonoidal.μ
      (HomotopyCategory.quotient (ModuleCat.{u} S) (up ℤ))
      (((ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)).obj A)
      (((ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)).obj B) ≫
    (HomotopyCategory.quotient (ModuleCat.{u} S) (up ℤ)).map
      (Functor.Cochain.tensorComparison (ModuleCat.extendScalars σ) A B) ≫ 𝟙 _ = _
  simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- The specified scalar-extension comparison preserves the canonical counit on cochain
complexes. The ordinary tensor comparison here is the descended one used in its construction. -/
@[reassoc]
theorem comparisonApp_cochain_counit (σ : R →+* S) (A B : CochainComplex (ModuleCat.{u} R) ℤ) :
    let E := (ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)
    comparisonApp σ (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) ≫
      (derivedTensor S).map (Prod.mkHom ((ModuleCat.derivedExtensionComplexCounit.{u, u} σ).app A)
        ((ModuleCat.derivedExtensionComplexCounit.{u, u} σ).app B)) ≫
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ (E.obj A) (E.obj B) ≫
      DerivedCategory.Q.map (Functor.Cochain.tensorComparison (ModuleCat.extendScalars σ) A B) =
    (extension σ).map (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ A B) ≫
      (ModuleCat.derivedExtensionComplexCounit.{u, u} σ).app (A ⊗ B) := by
  dsimp only
  let qR := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
  let qS := HomotopyCategory.quotient (ModuleCat.{u} S) (up ℤ)
  let Ec := (ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)
  have ht := congrArg (fun f => (qh S).map f) (homotopyTensorComparison_onCochains σ A B)
  simp only [Functor.map_comp, Functor.mapHomotopyCategory_map] at ht
  change (qh S).map ((homotopyTensorComparison σ).hom.app (qR.obj A, qR.obj B)) ≫
      (qh S).map ((homotopyExtension σ).map (Functor.LaxMonoidal.μ qR A B)) =
    (qh S).map (Functor.LaxMonoidal.μ qS (Ec.obj A) (Ec.obj B)) ≫
      DerivedCategory.Q.map (Functor.Cochain.tensorComparison (ModuleCat.extendScalars σ) A B) at ht
  rw [extensionCounit_onCochains, extensionCounit_onCochains, extensionCounit_onCochains,
    tensorCounit_onCochains, tensorCounit_onCochains, Functor.map_comp]
  simp only [Category.assoc]
  rw [← ht]
  erw [reassoc_of% (comparisonApp_counit_homotopyTensorComparison σ (qR.obj A) (qR.obj B))]
  erw [← (extensionCounit σ).naturality (Functor.LaxMonoidal.μ qR A B)]
  all_goals rfl

end CochainCounits

namespace RestrictionCohomology

open HomologicalComplex

-- Pin the existing module presentations when elaborating the ring-polymorphic comparisons.
attribute [local instance] ModuleCat.monoidalCategory ModuleCat.cochainMonoidalCategory

/-- Restriction of scalars applied termwise to module cochain complexes. -/
abbrev map (σ : R →+* S) := (ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex (up ℤ)

/-- The ordinary tensor bicomplex, before totalization. -/
abbrev bicomplex (K L : CochainComplex (ModuleCat.{u} S) ℤ) :=
  (((curriedTensor (ModuleCat.{u} S)).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L

/-- The ordinary restriction tensorator in each bidegree, assembled using its naturality. -/
def tensorBicomplexMap (σ : R →+* S) (K L : CochainComplex (ModuleCat.{u} S) ℤ) :
    (((curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
      ((map σ).obj K)).obj ((map σ).obj L) ⟶
    ((ModuleCat.restrictScalars σ).mapHomologicalComplex₂ (up ℤ) (up ℤ)).obj (bicomplex K L) where
  f p :=
    { f := fun q => Functor.LaxMonoidal.μ (ModuleCat.restrictScalars σ) (K.X p) (L.X q)
      comm' := by
        intro q q' h
        exact (Functor.LaxMonoidal.μ_natural_right (ModuleCat.restrictScalars σ)
          (K.X p) (L.d q q')).symm }
  comm' := by
    intro p p' h
    apply HomologicalComplex.hom_ext
    intro q
    exact (Functor.LaxMonoidal.μ_natural_left (ModuleCat.restrictScalars σ)
      (K.d p p') (L.X q)).symm

/-- The canonical cochain restriction tensorator. Its components are coproduct descents of
the ordinary lax tensorator; no inverse or monoidal structure on derived modules is used. -/
def tensorator (σ : R →+* S) (K L : CochainComplex (ModuleCat.{u} S) ℤ) :
    (map σ).obj K ⊗ (map σ).obj L ⟶ (map σ).obj (K ⊗ L) :=
  HomologicalComplex₂.total.map (tensorBicomplexMap σ K L) (up ℤ) ≫
    HomologicalComplex₂.Total.Map.Comparison.hom (ModuleCat.restrictScalars σ)
      (bicomplex K L) (up ℤ)

set_option backward.isDefEq.respectTransparency false in
/-- On a total-degree summand the cochain tensorator is the ordinary module tensorator. -/
@[reassoc]
theorem ι_tensorator (σ : R →+* S) (K L : CochainComplex (ModuleCat.{u} S) ℤ)
    (p q n : ℤ) (h : p + q = n) :
    ιTensorObj ((map σ).obj K) ((map σ).obj L) p q n h ≫ (tensorator σ K L).f n =
      Functor.LaxMonoidal.μ (ModuleCat.restrictScalars σ) (K.X p) (L.X q) ≫
        (ModuleCat.restrictScalars σ).map (ιTensorObj K L p q n h) := by
  change _ ≫ ((HomologicalComplex₂.total.map (tensorBicomplexMap σ K L) (up ℤ)).f n ≫
    (HomologicalComplex₂.Total.Map.Comparison.hom (ModuleCat.restrictScalars σ)
      (bicomplex K L) (up ℤ)).f n) = _
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
    HomologicalComplex₂.Total.Map.Comparison.ι_hom]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The exact restriction comparison preserves the actual cycle-to-homology quotient. -/
@[reassoc]
theorem π_homologyIso (σ : R →+* S) (K : CochainComplex (ModuleCat.{u} S) ℤ) (i : ℤ) :
    ((map σ).obj K).homologyπ i ≫ (ModuleCat.restrictScalarsHomologyIso σ K i).hom =
      ((K.sc i).mapCyclesIso (ModuleCat.restrictScalars σ)).hom ≫
        (ModuleCat.restrictScalars σ).map (K.homologyπ i) := by
  let C := K.sc i
  let F := ModuleCat.restrictScalars σ
  let hl := C.homologyData.left
  change (C.map F).homologyπ ≫ (C.mapHomologyIso F).hom =
    (C.mapCyclesIso F).hom ≫ F.map C.homologyπ
  rw [hl.mapHomologyIso_eq F, hl.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
  change (hl.map F).cyclesIso.hom ≫ F.map hl.π ≫ F.map hl.homologyIso.inv = _
  rw [← F.map_comp, hl.π_comp_homologyIso_inv, F.map_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of scalars preserves the product of cycle classes through the cochain tensorator. -/
@[reassoc]
theorem cycles_tensorator (σ : R →+* S) (K L : CochainComplex (ModuleCat.{u} S) ℤ)
    (i j : ℤ) :
    moduleTensorCycles ((map σ).obj K) ((map σ).obj L) i j ≫
        homologyMap (tensorator σ K L) (i + j) ≫
        (ModuleCat.restrictScalarsHomologyIso σ (K ⊗ L) (i + j)).hom =
      (((K.sc i).mapCyclesIso (ModuleCat.restrictScalars σ)).hom ⊗ₘ
        ((L.sc j).mapCyclesIso (ModuleCat.restrictScalars σ)).hom) ≫
      Functor.LaxMonoidal.μ (ModuleCat.restrictScalars σ) (K.cycles i) (L.cycles j) ≫
        (ModuleCat.restrictScalars σ).map (moduleTensorCycles K L i j) := by
  let F := ModuleCat.restrictScalars σ
  let A := (map σ).obj K
  let B := (map σ).obj L
  let cR := (A ⊗ B).liftCycles
    ((A.iCycles i ⊗ₘ B.iCycles j) ≫ ιTensorObj A B i j (i + j) rfl)
    (i + j + 1) (CochainComplex.next ℤ (i + j))
    (cycleTensorToComponent_d_eq_zero A B i j)
  let cS := (K ⊗ L).liftCycles
    ((K.iCycles i ⊗ₘ L.iCycles j) ≫ ιTensorObj K L i j (i + j) rfl)
    (i + j + 1) (CochainComplex.next ℤ (i + j))
    (cycleTensorToComponent_d_eq_zero K L i j)
  let t := (((K.sc i).mapCyclesIso F).hom ⊗ₘ ((L.sc j).mapCyclesIso F).hom) ≫
    Functor.LaxMonoidal.μ F (K.cycles i) (L.cycles j)
  have h : cR ≫ cyclesMap (tensorator σ K L) (i + j) ≫
      (((K ⊗ L).sc (i + j)).mapCyclesIso F).hom = t ≫ F.map cS := by
    rw [← cancel_mono (F.map ((K ⊗ L).iCycles (i + j)))]
    simp only [Category.assoc]
    erw [ShortComplex.mapCyclesIso_hom_iCycles]
    change cR ≫ cyclesMap (tensorator σ K L) (i + j) ≫
      ((map σ).obj (K ⊗ L)).iCycles (i + j) = _
    erw [cyclesMap_i]
    dsimp only [cR]
    erw [liftCycles_i_assoc]
    simp only [← F.map_comp, cS, liftCycles_i]
    simp only [Category.assoc]
    have hι := congrArg (fun a => (A.iCycles i ⊗ₘ B.iCycles j) ≫ a)
      (ι_tensorator σ K L i j (i + j) rfl)
    erw [hι]
    dsimp only [t]
    rw [F.map_comp, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural_assoc F (K.iCycles i) (L.iCycles j),
      tensorHom_comp_tensorHom_assoc]
    erw [(K.sc i).mapCyclesIso_hom_iCycles F, (L.sc j).mapCyclesIso_hom_iCycles F]
    rfl
  simp only [moduleTensorCycles, Category.assoc]
  change cR ≫ (A ⊗ B).homologyπ (i + j) ≫
      homologyMap (tensorator σ K L) (i + j) ≫
      (ModuleCat.restrictScalarsHomologyIso σ (K ⊗ L) (i + j)).hom =
    t ≫ F.map (cS ≫ (K ⊗ L).homologyπ (i + j))
  rw [homologyπ_naturality_assoc, π_homologyIso]
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun a => a ≫ F.map ((K ⊗ L).homologyπ (i + j))) h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of scalars intertwines ordinary cochain cohomology products with its
canonical homology comparison and its ordinary lax tensorator. No flatness is required. -/
@[reassoc]
theorem cochainProduct_tensorator (σ : R →+* S) (K L : CochainComplex (ModuleCat.{u} S) ℤ)
    (i j : ℤ) :
    cochainCohomologyProduct ((map σ).obj K) ((map σ).obj L) i j ≫
        homologyMap (tensorator σ K L) (i + j) ≫
        (ModuleCat.restrictScalarsHomologyIso σ (K ⊗ L) (i + j)).hom =
      ((ModuleCat.restrictScalarsHomologyIso σ K i).hom ⊗ₘ
        (ModuleCat.restrictScalarsHomologyIso σ L j).hom) ≫
      Functor.LaxMonoidal.μ (ModuleCat.restrictScalars σ) (K.homology i) (L.homology j) ≫
        (ModuleCat.restrictScalars σ).map (cochainCohomologyProduct K L i j) := by
  let A := (map σ).obj K
  let B := (map σ).obj L
  haveI : Epi (A.homologyπ i ⊗ₘ B.homologyπ j) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    change Function.Surjective (TensorProduct.map (A.homologyπ i).hom (B.homologyπ j).hom)
    exact TensorProduct.map_surjective
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  rw [← cancel_epi (A.homologyπ i ⊗ₘ B.homologyπ j)]
  simp only [cochainCohomologyProduct,
    tensorHom_comp_tensorHom_assoc]
  erw [moduleCochainProduct_π_assoc]
  rw [π_homologyIso, π_homologyIso, ← tensorHom_comp_tensorHom_assoc]
  rw [Functor.LaxMonoidal.μ_natural_assoc, ← Functor.map_comp]
  rw [moduleCochainProduct_π]
  exact cycles_tensorator σ K L i j

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The cochain restriction tensorator is normalized by the actual extension/restriction
adjunction: after extension and its tensor comparison, its transpose is the tensor of counits. -/
@[reassoc]
theorem tensorator_counit (σ : R →+* S) (K L : CochainComplex (ModuleCat.{u} S) ℤ) :
    let E := (ModuleCat.extendScalars σ).mapHomologicalComplex (up ℤ)
    let adj := Adjunction.mapHomologicalComplexAdjunction
      (ModuleCat.extendRestrictScalarsAdj σ) (up ℤ)
    Functor.Cochain.tensorComparison (ModuleCat.extendScalars σ) ((map σ).obj K) ((map σ).obj L) ≫
      E.map (tensorator σ K L) ≫ adj.counit.app (K ⊗ L) =
      (adj.counit.app K ⊗ₘ adj.counit.app L) := by
  dsimp only
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  simp only [HomologicalComplex.comp_f]
  rw [Functor.Cochain.ι_tensorComparison_assoc]
  change Functor.LaxMonoidal.μ (ModuleCat.extendScalars σ)
      ((ModuleCat.restrictScalars σ).obj (K.X i))
      ((ModuleCat.restrictScalars σ).obj (L.X j)) ≫
      (ModuleCat.extendScalars σ).map (ιTensorObj ((map σ).obj K) ((map σ).obj L) i j n hij) ≫
      (ModuleCat.extendScalars σ).map ((tensorator σ K L).f n) ≫
      (ModuleCat.extendRestrictScalarsAdj σ).counit.app ((K ⊗ L).X n) = _
  rw [← Functor.map_comp_assoc, ι_tensorator, Functor.map_comp]
  simp only [Category.assoc]
  erw [(ModuleCat.extendRestrictScalarsAdj σ).counit_naturality
    (ιTensorObj K L i j n hij)]
  erw [(ModuleCat.extendRestrictScalarsAdj σ).map_μ_comp_counit_app_tensor_assoc (K.X i) (L.X j),
    Functor.Monoidal.μ_δ_assoc]
  symm
  change ιMapBifunctor _ _ (curriedTensor (ModuleCat.{u} S)) (up ℤ) i j n hij ≫
      (mapBifunctorMap
        ((Adjunction.mapHomologicalComplexAdjunction
          (ModuleCat.extendRestrictScalarsAdj σ) (up ℤ)).counit.app K)
        ((Adjunction.mapHomologicalComplexAdjunction
          (ModuleCat.extendRestrictScalarsAdj σ) (up ℤ)).counit.app L)
        (curriedTensor (ModuleCat.{u} S)) (up ℤ)).f n = _
  rw [ι_mapBifunctorMap]
  change (ModuleCat.extendRestrictScalarsAdj σ).counit.app (K.X i) ▷ _ ≫
      _ ◁ (ModuleCat.extendRestrictScalarsAdj σ).counit.app (L.X j) ≫ _ = _
  rw [← Category.assoc, ← MonoidalCategory.tensorHom_def]
  rfl


end RestrictionCohomology

end CategoryTheory.ModuleCat.DerivedExtension.Tensor

namespace CategoryTheory.ModuleCat.DerivedExtension.Tensor.Independent

universe r s v

variable {R : Type r} {S : Type s} [CommRing R] [CommRing S] (σ : R →+* S)

/-- Termwise extension with independent ring and source-carrier universes. -/
abbrev cochainExtension : CochainComplex (ModuleCat.{v} R) ℤ ⥤
    CochainComplex (ModuleCat.{max s v} S) ℤ :=
  _root_.ModuleCat.UniverseTensor.ScalarExtension.map σ

/-- The canonical total-tensor base-change isomorphism, independent of derived existence
certificates and of a tensor unit in the source category. The implementation uses the standard
bicomplex and its direct-sum total complex. -/
def cochainComparisonIso :
    (cochainExtension σ : CochainComplex (ModuleCat.{v} R) ℤ ⥤
      CochainComplex (ModuleCat.{max s v} S) ℤ).prod
        (cochainExtension σ : CochainComplex (ModuleCat.{v} R) ℤ ⥤
          CochainComplex (ModuleCat.{max s v} S) ℤ) ⋙
        _root_.ModuleCat.UniverseTensor.cochain.{max s v} S ≅
      _root_.ModuleCat.UniverseTensor.cochain.{v} R ⋙
        (cochainExtension σ : CochainComplex (ModuleCat.{v} R) ℤ ⥤
          CochainComplex (ModuleCat.{max s v} S) ℤ) :=
  _root_.ModuleCat.UniverseTensor.ScalarExtension.naturalIso σ

/-- Forward total comparison, with `(a ⊗ m) ⊗ (b ⊗ n) ↦ ab ⊗ (m ⊗ n)` on summands. -/
abbrev comparison := (cochainComparisonIso.{r, s, v} σ).hom

/-- Reverse total comparison, with `c ⊗ (m ⊗ n) ↦ (c ⊗ m) ⊗ (1 ⊗ n)` on summands. -/
abbrev comparisonInv := (cochainComparisonIso.{r, s, v} σ).inv

@[reassoc (attr := simp)]
theorem comparison_comparisonInv :
    comparison.{r, s, v} σ ≫ comparisonInv σ = 𝟙 _ :=
  (cochainComparisonIso σ).hom_inv_id

@[reassoc (attr := simp)]
theorem comparisonInv_comparison :
    comparisonInv.{r, s, v} σ ≫ comparison σ = 𝟙 _ :=
  (cochainComparisonIso σ).inv_hom_id

end CategoryTheory.ModuleCat.DerivedExtension.Tensor.Independent

namespace CategoryTheory.ModuleCat.DerivedExtension.Tensor.Independent.Derived

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe r s v wR wS

variable {R : Type r} {S : Type s} [CommRing R] [CommRing S]
variable [hR : HasDerivedCategory.{wR} (ModuleCat.{v} R)]
variable [hS : HasDerivedCategory.{wS} (ModuleCat.{max s v} S)]
variable (σ : R →+* S)
variable (hasLeftDerived :
  (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{r, s, v} σ)).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso (ModuleCat.{v} R) (up ℤ)))

/-- The extension functor for the fixed derived-category instances and existence witness. -/
abbrev E :=
  @Functor.LeftDerived.Homotopy.functor
    (ModuleCat.{v} R) _ _ hR (ModuleCat.{max s v} S) _ _ hS
    (ModuleCat.extendScalars σ) inferInstance hasLeftDerived

/-- The homotopy counit of precisely the witness defining `E`. -/
abbrev homotopyCounit :=
  @Functor.LeftDerived.Homotopy.counit
    (ModuleCat.{v} R) _ _ hR (ModuleCat.{max s v} S) _ _ hS
    (ModuleCat.extendScalars σ) inferInstance hasLeftDerived

/-- The cochain counit of precisely the witness defining `E`. -/
abbrev cochainCounit :=
  @Functor.LeftDerived.Homotopy.cochainCounit
    (ModuleCat.{v} R) _ _ hR (ModuleCat.{max s v} S) _ _ hS
    (ModuleCat.extendScalars σ) inferInstance hasLeftDerived

/-- Tensor the cochain inputs, then extend scalars and localize. -/
abbrev sourceRaw :
    CochainComplex (ModuleCat.{v} R) ℤ × CochainComplex (ModuleCat.{v} R) ℤ ⥤
      DerivedCategory (ModuleCat.{max s v} S) :=
  Functor.LeftDerived.TensorComparison.sourceRaw DerivedCategory.Q
    (cochainExtension σ) (_root_.ModuleCat.UniverseTensor.cochain R)

/-- Extend both cochain inputs, then tensor and localize. -/
abbrev targetRaw :
    CochainComplex (ModuleCat.{v} R) ℤ × CochainComplex (ModuleCat.{v} R) ℤ ⥤
      DerivedCategory (ModuleCat.{max s v} S) :=
  Functor.LeftDerived.TensorComparison.targetRaw DerivedCategory.Q
    (cochainExtension σ) (_root_.ModuleCat.UniverseTensor.cochain S)

section Source

variable [tensorR : _root_.ModuleCat.UniverseTensor.Has.{wR, v} R]

/-- The actual native tensor counit followed by the fixed extension counit. -/
abbrev sourceCounit :
    _root_.ModuleCat.UniverseTensor.localization R ⋙
        (_root_.ModuleCat.UniverseTensor.derived R ⋙ E σ hasLeftDerived) ⟶
      sourceRaw (hS := hS) σ :=
  Functor.LeftDerived.TensorComparison.sourceCounit
    DerivedCategory.Q DerivedCategory.Q (cochainExtension σ) (E σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.cochain R)
    (_root_.ModuleCat.UniverseTensor.derived R) (cochainCounit σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.counit R)

variable [Small.{v} R]

/-- The specified source counit computes on the two displayed cell replacements. -/
theorem sourceCounit_isIso_on_cellReplacements
    (K L : CochainComplex (ModuleCat.{v} R) ℤ) :
    IsIso ((sourceCounit σ hasLeftDerived).app
      (_root_.ModuleCat.CellReplacement.replacement K,
        _root_.ModuleCat.CellReplacement.replacement L)) := by
  haveI := _root_.ModuleCat.UniverseTensor.counit_isIso_on_cellReplacements R K L
  haveI := _root_.CategoryTheory.ModuleCat.DerivedExtension.Independent.cochainCounit_isIso_on_tensor_cellReplacements
    (hR := hR) (hS := hS) σ hasLeftDerived K L
  rw [Functor.LeftDerived.TensorComparison.sourceCounit_app]
  infer_instance

/-- The iterated source model derives its actual counit, using the cell augmentations. -/
theorem source_isLeftDerived :
    (_root_.ModuleCat.UniverseTensor.derived R ⋙ E σ hasLeftDerived).IsLeftDerivedFunctor
      (sourceCounit σ hasLeftDerived) (_root_.ModuleCat.UniverseTensor.qis R) := by
  apply CategoryTheory.ModuleCat.DerivedExtension.Tensor.sourceModel_of_replacement
    (_root_.ModuleCat.UniverseTensor.localization R)
    (_root_.ModuleCat.UniverseTensor.qis R)
    (_root_.ModuleCat.UniverseTensor.CellModel.replacement R)
    (_root_.ModuleCat.UniverseTensor.CellModel.augmentation R)
    (_root_.ModuleCat.UniverseTensor.CellModel.augmentation_mem R)
    (sourceRaw (hS := hS) σ)
    (_root_.ModuleCat.UniverseTensor.derived R ⋙ E σ hasLeftDerived)
    (sourceCounit σ hasLeftDerived)
  intro A
  exact sourceCounit_isIso_on_cellReplacements σ hasLeftDerived A.1 A.2

end Source

section Target

variable [tensorS : _root_.ModuleCat.UniverseTensor.Has.{wS, max s v} S]

/-- The pair of fixed extension counits followed by the actual native target tensor counit. -/
abbrev targetCounit :
    _root_.ModuleCat.UniverseTensor.localization R ⋙
        ((E σ hasLeftDerived).prod (E σ hasLeftDerived) ⋙
          _root_.ModuleCat.UniverseTensor.derived S) ⟶ targetRaw (hS := hS) σ :=
  Functor.LeftDerived.TensorComparison.targetCounit
    DerivedCategory.Q DerivedCategory.Q (cochainExtension σ) (E σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.cochain S)
    (_root_.ModuleCat.UniverseTensor.derived S) (cochainCounit σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.counit S)

variable [Small.{v} R]

/-- The specified target counit computes on the two displayed cell replacements. -/
theorem targetCounit_isIso_on_cellReplacements
    (K L : CochainComplex (ModuleCat.{v} R) ℤ) :
    IsIso ((targetCounit σ hasLeftDerived).app
      (_root_.ModuleCat.CellReplacement.replacement K,
        _root_.ModuleCat.CellReplacement.replacement L)) := by
  haveI := _root_.CategoryTheory.ModuleCat.DerivedExtension.Independent.cochainCounit_isIso_on_cellReplacement
    (hR := hR) (hS := hS) σ hasLeftDerived K
  haveI := _root_.CategoryTheory.ModuleCat.DerivedExtension.Independent.cochainCounit_isIso_on_cellReplacement
    (hR := hR) (hS := hS) σ hasLeftDerived L
  haveI : IsIso ((_root_.ModuleCat.UniverseTensor.counit S).app
      ((cochainExtension σ).obj (_root_.ModuleCat.CellReplacement.replacement K),
        (cochainExtension σ).obj (_root_.ModuleCat.CellReplacement.replacement L))) :=
    _root_.ModuleCat.UniverseTensor.ScalarExtension.counit_isIso_on_extended_cellReplacements
      σ K L
  rw [Functor.LeftDerived.TensorComparison.targetCounit_app]
  exact (((_root_.ModuleCat.UniverseTensor.derived S).mapIso
    ((asIso ((cochainCounit σ hasLeftDerived).app
      (_root_.ModuleCat.CellReplacement.replacement K))).prod
      (asIso ((cochainCounit σ hasLeftDerived).app
        (_root_.ModuleCat.CellReplacement.replacement L))))) ≪≫
    asIso ((_root_.ModuleCat.UniverseTensor.counit S).app
      ((cochainExtension σ).obj (_root_.ModuleCat.CellReplacement.replacement K),
        (cochainExtension σ).obj (_root_.ModuleCat.CellReplacement.replacement L)))).isIso_hom

/-- The iterated target model derives its actual counit, using the cell augmentations. -/
theorem target_isLeftDerived :
    ((E σ hasLeftDerived).prod (E σ hasLeftDerived) ⋙
        _root_.ModuleCat.UniverseTensor.derived S).IsLeftDerivedFunctor
      (targetCounit σ hasLeftDerived) (_root_.ModuleCat.UniverseTensor.qis R) := by
  apply CategoryTheory.ModuleCat.DerivedExtension.Tensor.sourceModel_of_replacement
    (_root_.ModuleCat.UniverseTensor.localization R)
    (_root_.ModuleCat.UniverseTensor.qis R)
    (_root_.ModuleCat.UniverseTensor.CellModel.replacement R)
    (_root_.ModuleCat.UniverseTensor.CellModel.augmentation R)
    (_root_.ModuleCat.UniverseTensor.CellModel.augmentation_mem R)
    (targetRaw (hS := hS) σ)
    ((E σ hasLeftDerived).prod (E σ hasLeftDerived) ⋙
      _root_.ModuleCat.UniverseTensor.derived S)
    (targetCounit σ hasLeftDerived)
  intro A
  exact targetCounit_isIso_on_cellReplacements σ hasLeftDerived A.1 A.2

end Target

section DerivedComparison

variable [tensorR : _root_.ModuleCat.UniverseTensor.Has.{wR, v} R]
variable [tensorS : _root_.ModuleCat.UniverseTensor.Has.{wS, max s v} S]
variable [Small.{v} R]

/-- The derived tensor comparison in independent carrier universes.  This is the direct
  instantiation of the generic left-derived tensor comparison with the native UniverseTensor
  models and the explicit cochain comparison isomorphism. -/
noncomputable def comparison :
    _root_.ModuleCat.UniverseTensor.derived R ⋙ E σ hasLeftDerived ⟶
      (E σ hasLeftDerived).prod (E σ hasLeftDerived) ⋙
        _root_.ModuleCat.UniverseTensor.derived S :=
  Functor.LeftDerived.TensorComparison.comparisonOf
    (DerivedCategory.Q (C := ModuleCat.{v} R))
    (DerivedCategory.Q (C := ModuleCat.{max s v} S))
    (cochainExtension σ)
    (E σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.cochain R)
    (_root_.ModuleCat.UniverseTensor.cochain S)
    (_root_.ModuleCat.UniverseTensor.derived R)
    (_root_.ModuleCat.UniverseTensor.derived S)
    (_root_.ModuleCat.UniverseTensor.qis R)
    (cochainCounit σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.counit R)
    (_root_.ModuleCat.UniverseTensor.counit S)
    (Independent.cochainComparisonIso σ)
    (target_isLeftDerived σ hasLeftDerived)

/-- The reverse derived tensor comparison in independent carrier universes. -/
noncomputable def comparisonInv :
    (E σ hasLeftDerived).prod (E σ hasLeftDerived) ⋙
        _root_.ModuleCat.UniverseTensor.derived S ⟶
      _root_.ModuleCat.UniverseTensor.derived R ⋙ E σ hasLeftDerived :=
  Functor.LeftDerived.TensorComparison.comparisonInvOf
    (DerivedCategory.Q (C := ModuleCat.{v} R))
    (DerivedCategory.Q (C := ModuleCat.{max s v} S))
    (cochainExtension σ)
    (E σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.cochain R)
    (_root_.ModuleCat.UniverseTensor.cochain S)
    (_root_.ModuleCat.UniverseTensor.derived R)
    (_root_.ModuleCat.UniverseTensor.derived S)
    (_root_.ModuleCat.UniverseTensor.qis R)
    (cochainCounit σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.counit R)
    (_root_.ModuleCat.UniverseTensor.counit S)
    (Independent.cochainComparisonIso σ)
    (source_isLeftDerived σ hasLeftDerived)

@[reassoc (attr := simp)]
theorem comparison_comparisonInv :
    comparison σ hasLeftDerived ≫ comparisonInv σ hasLeftDerived = 𝟙 _ :=
  letI := source_isLeftDerived σ hasLeftDerived
  letI := target_isLeftDerived σ hasLeftDerived
  Functor.LeftDerived.TensorComparison.comparison_comp_comparisonInv
    (DerivedCategory.Q (C := ModuleCat.{v} R))
    (DerivedCategory.Q (C := ModuleCat.{max s v} S))
    (cochainExtension σ)
    (E σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.cochain R)
    (_root_.ModuleCat.UniverseTensor.cochain S)
    (_root_.ModuleCat.UniverseTensor.derived R)
    (_root_.ModuleCat.UniverseTensor.derived S)
    (_root_.ModuleCat.UniverseTensor.qis R)
    (cochainCounit σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.counit R)
    (_root_.ModuleCat.UniverseTensor.counit S)
    (Independent.cochainComparisonIso σ)

@[reassoc (attr := simp)]
theorem comparisonInv_comparison :
    comparisonInv σ hasLeftDerived ≫ comparison σ hasLeftDerived = 𝟙 _ :=
  letI := source_isLeftDerived σ hasLeftDerived
  letI := target_isLeftDerived σ hasLeftDerived
  Functor.LeftDerived.TensorComparison.comparisonInv_comp_comparison
    (DerivedCategory.Q (C := ModuleCat.{v} R))
    (DerivedCategory.Q (C := ModuleCat.{max s v} S))
    (cochainExtension σ)
    (E σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.cochain R)
    (_root_.ModuleCat.UniverseTensor.cochain S)
    (_root_.ModuleCat.UniverseTensor.derived R)
    (_root_.ModuleCat.UniverseTensor.derived S)
    (_root_.ModuleCat.UniverseTensor.qis R)
    (cochainCounit σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.counit R)
    (_root_.ModuleCat.UniverseTensor.counit S)
    (Independent.cochainComparisonIso σ)

/-- The independent-universe derived tensor comparison as an isomorphism. -/
noncomputable def comparisonIso :
    _root_.ModuleCat.UniverseTensor.derived R ⋙ E σ hasLeftDerived ≅
      (E σ hasLeftDerived).prod (E σ hasLeftDerived) ⋙
        _root_.ModuleCat.UniverseTensor.derived S where
  hom := comparison σ hasLeftDerived
  inv := comparisonInv σ hasLeftDerived
  hom_inv_id := comparison_comparisonInv σ hasLeftDerived
  inv_hom_id := comparisonInv_comparison σ hasLeftDerived

@[simp] theorem comparisonIso_hom :
    (comparisonIso σ hasLeftDerived).hom = comparison σ hasLeftDerived := rfl

@[simp] theorem comparisonIso_inv :
    (comparisonIso σ hasLeftDerived).inv = comparisonInv σ hasLeftDerived := rfl

theorem comparison_counit :
    Functor.whiskerLeft
        ((DerivedCategory.Q (C := ModuleCat.{v} R)).prod
          (DerivedCategory.Q (C := ModuleCat.{v} R)))
        (comparison σ hasLeftDerived) ≫ targetCounit σ hasLeftDerived =
      sourceCounit σ hasLeftDerived ≫
        (Functor.LeftDerived.TensorComparison.rawComparisonIso
          (DerivedCategory.Q (C := ModuleCat.{max s v} S))
          (cochainExtension σ)
          (_root_.ModuleCat.UniverseTensor.cochain R)
          (_root_.ModuleCat.UniverseTensor.cochain S)
          (Independent.cochainComparisonIso σ)).inv :=
  Functor.LeftDerived.TensorComparison.comparisonOf_counit
    (DerivedCategory.Q (C := ModuleCat.{v} R))
    (DerivedCategory.Q (C := ModuleCat.{max s v} S))
    (cochainExtension σ)
    (E σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.cochain R)
    (_root_.ModuleCat.UniverseTensor.cochain S)
    (_root_.ModuleCat.UniverseTensor.derived R)
    (_root_.ModuleCat.UniverseTensor.derived S)
    (_root_.ModuleCat.UniverseTensor.qis R)
    (cochainCounit σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.counit R)
    (_root_.ModuleCat.UniverseTensor.counit S)
    (Independent.cochainComparisonIso σ) (target_isLeftDerived σ hasLeftDerived)

theorem comparisonInv_counit :
    Functor.whiskerLeft
        ((DerivedCategory.Q (C := ModuleCat.{v} R)).prod
          (DerivedCategory.Q (C := ModuleCat.{v} R)))
        (comparisonInv σ hasLeftDerived) ≫ sourceCounit σ hasLeftDerived =
      targetCounit σ hasLeftDerived ≫
        (Functor.LeftDerived.TensorComparison.rawComparisonIso
          (DerivedCategory.Q (C := ModuleCat.{max s v} S))
          (cochainExtension σ)
          (_root_.ModuleCat.UniverseTensor.cochain R)
          (_root_.ModuleCat.UniverseTensor.cochain S)
          (Independent.cochainComparisonIso σ)).hom :=
  Functor.LeftDerived.TensorComparison.comparisonInvOf_counit
    (DerivedCategory.Q (C := ModuleCat.{v} R))
    (DerivedCategory.Q (C := ModuleCat.{max s v} S))
    (cochainExtension σ)
    (E σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.cochain R)
    (_root_.ModuleCat.UniverseTensor.cochain S)
    (_root_.ModuleCat.UniverseTensor.derived R)
    (_root_.ModuleCat.UniverseTensor.derived S)
    (_root_.ModuleCat.UniverseTensor.qis R)
    (cochainCounit σ hasLeftDerived)
    (_root_.ModuleCat.UniverseTensor.counit R)
    (_root_.ModuleCat.UniverseTensor.counit S)
    (Independent.cochainComparisonIso σ) (source_isLeftDerived σ hasLeftDerived)

end DerivedComparison

end CategoryTheory.ModuleCat.DerivedExtension.Tensor.Independent.Derived

namespace CategoryTheory.ModuleCat.DerivedExtension.Tensor.Independent

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {R S : Type u} [CommRing R] [CommRing S]

/-- In aligned universes the explicit total comparison is the existing cochain tensorator.
Both maps use the base-change tensorator on every direct-sum summand. -/
theorem comparison_eq_cochainTensorComparison (σ : R →+* S)
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    (comparison σ).app (K, L) =
      Functor.Cochain.tensorComparison (ModuleCat.extendScalars σ) K L := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  change _root_.ModuleCat.UniverseTensor.cochainι S _ _ i j n hij ≫
      (_root_.ModuleCat.UniverseTensor.ScalarExtension.comparison σ K L).f n = _
  rw [_root_.ModuleCat.UniverseTensor.ScalarExtension.ι_comparison]
  erw [Functor.Cochain.ι_tensorComparison]
  rfl

end CategoryTheory.ModuleCat.DerivedExtension.Tensor.Independent

namespace CategoryTheory.ModuleCat.DerivedExtension.Tensor.Independent.Derived

variable {R S : Type u} [CommRing R] [CommRing S]
variable (σ : R →+* S)
variable (hasLeftDerived :
  (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} σ)).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)))
variable [Small.{u} R]

/-- Transport the native source model to the old aligned source, with the same extension
existence witness as the independent comparison. -/
def alignedSourceIso :
    _root_.ModuleCat.UniverseTensor.derived R ⋙ E σ hasLeftDerived ≅
      Tensor.derivedTensor R ⋙ Tensor.extension σ :=
  Functor.isoWhiskerRight (_root_.ModuleCat.UniverseTensor.alignedDerivedIso R)
    (Tensor.extension σ)

/-- Transport the native target model to the old aligned target. -/
def alignedTargetIso :
    (E σ hasLeftDerived).prod (E σ hasLeftDerived) ⋙
        _root_.ModuleCat.UniverseTensor.derived S ≅
      (Tensor.extension σ).prod (Tensor.extension σ) ⋙ Tensor.derivedTensor S :=
  Functor.isoWhiskerLeft ((Tensor.extension σ).prod (Tensor.extension σ))
    (_root_.ModuleCat.UniverseTensor.alignedDerivedIso S)

/-- Transport the independent-universe comparison to the aligned derived tensor owners.

The three factors are canonical: the source aligned-model isomorphism, the comparison built
from the same explicit left-derived witness, and the target aligned-model isomorphism. -/
noncomputable def alignedComparisonIso :
    (derivedTensor R ⋙ E σ hasLeftDerived) ≅
      (E σ hasLeftDerived).prod (E σ hasLeftDerived) ⋙
        derivedTensor S :=
  (Functor.isoWhiskerRight
      (_root_.ModuleCat.UniverseTensor.alignedDerivedIso R)
      (E σ hasLeftDerived)).symm ≪≫
    comparisonIso σ hasLeftDerived ≪≫
    Functor.isoWhiskerLeft
      ((E σ hasLeftDerived).prod (E σ hasLeftDerived))
      (_root_.ModuleCat.UniverseTensor.alignedDerivedIso S)

theorem alignedComparisonIso_hom :
    (alignedComparisonIso σ hasLeftDerived).hom =
      (Functor.isoWhiskerRight
        (_root_.ModuleCat.UniverseTensor.alignedDerivedIso R)
        (E σ hasLeftDerived)).inv ≫
      (comparisonIso σ hasLeftDerived).hom ≫
      (Functor.isoWhiskerLeft
        ((E σ hasLeftDerived).prod (E σ hasLeftDerived))
        (_root_.ModuleCat.UniverseTensor.alignedDerivedIso S)).hom := rfl

theorem alignedComparisonIso_inv :
    (alignedComparisonIso σ hasLeftDerived).inv =
      (Functor.isoWhiskerLeft
        ((E σ hasLeftDerived).prod (E σ hasLeftDerived))
        (_root_.ModuleCat.UniverseTensor.alignedDerivedIso S)).inv ≫
      (comparisonIso σ hasLeftDerived).inv ≫
      (Functor.isoWhiskerRight
        (_root_.ModuleCat.UniverseTensor.alignedDerivedIso R)
        (E σ hasLeftDerived)).hom := by
  simp [alignedComparisonIso]

/-- The component of the transported comparison. -/
noncomputable abbrev alignedComparisonIsoApp (K L : DerivedCategory (ModuleCat.{u} R)) :
    (derivedTensor R ⋙ E σ hasLeftDerived).obj (K, L) ≅
      ((E σ hasLeftDerived).prod (E σ hasLeftDerived) ⋙
        derivedTensor S).obj (K, L) :=
  (alignedComparisonIso σ hasLeftDerived).app (K, L)

/-- Ambient tensor comparison obtained from the transported aligned comparison. -/
noncomputable def alignedAmbientTensorComparison
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} R))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} S))]
    (eR : derivedTensor R ≅ MonoidalCategory.tensor (derived R))
    (eS : derivedTensor S ≅ MonoidalCategory.tensor (derived S)) :
    Functor.TensorComparison (E σ hasLeftDerived) :=
  Functor.TensorComparison.ofBifunctorIso
    (E σ hasLeftDerived) (alignedComparisonIso σ hasLeftDerived) eR eS

/-- Ambient comparison from the existing fixed-right model families, transported through the
aligned derived-tensor owners. -/
noncomputable def alignedAmbientTensorComparisonOfModels
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} R))]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} S))]
    (MR : DerivedTensor.Right.Monoidal.Model (C := ModuleCat.{u} R))
    (MS : DerivedTensor.Right.Monoidal.Model (C := ModuleCat.{u} S))
    (hMR : ModuleCat.DerivedExtension.Tensor.ModelIsNatural R MR)
    (hMS : ModuleCat.DerivedExtension.Tensor.ModelIsNatural S MS) :
    Functor.TensorComparison (E σ hasLeftDerived) :=
  alignedAmbientTensorComparison σ hasLeftDerived
    (DerivedTensor.Bifunctor.Monoidal.functorIsoTensorOf
      (C := ModuleCat.{u} R) MR
      (fun E => ModuleCat.derivedTensorBifunctorRightCompatible R E) hMR)
    (DerivedTensor.Bifunctor.Monoidal.functorIsoTensorOf
      (C := ModuleCat.{u} S) MS
      (fun E => ModuleCat.derivedTensorBifunctorRightCompatible S E) hMS)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The old comparison, transported back to the native models, satisfies the native
comparison's actual counit equation. Uniqueness of the target derived model identifies it. -/
theorem comparison_eq_transport :
    (alignedSourceIso σ hasLeftDerived).hom ≫ Tensor.comparison σ ≫
      (alignedTargetIso σ hasLeftDerived).inv = comparison σ hasLeftDerived := by
  letI := target_isLeftDerived σ hasLeftDerived
  apply Functor.leftDerived_ext
    ((E σ hasLeftDerived).prod (E σ hasLeftDerived) ⋙
      _root_.ModuleCat.UniverseTensor.derived S)
    (targetCounit σ hasLeftDerived) (_root_.ModuleCat.UniverseTensor.qis R)
  rw [comparison_counit]
  ext X
  rcases X with ⟨K, L⟩
  rw [← cancel_mono ((Functor.LeftDerived.TensorComparison.rawComparisonIso
    DerivedCategory.Q (cochainExtension σ)
    (_root_.ModuleCat.UniverseTensor.cochain R)
    (_root_.ModuleCat.UniverseTensor.cochain S)
    (Independent.cochainComparisonIso σ)).hom.app (K, L))]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id,
    Functor.LeftDerived.TensorComparison.sourceCounit_app,
    Functor.LeftDerived.TensorComparison.targetCounit_app]
  change
    (Tensor.extension σ).map
        ((_root_.ModuleCat.UniverseTensor.alignedDerivedIso R).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)) ≫
      Tensor.comparisonApp σ (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) ≫
      (_root_.ModuleCat.UniverseTensor.alignedDerivedIso S).inv.app
        ((E σ hasLeftDerived).obj (DerivedCategory.Q.obj K),
          (E σ hasLeftDerived).obj (DerivedCategory.Q.obj L)) ≫
      (_root_.ModuleCat.UniverseTensor.derived S).map
        (Prod.mkHom ((cochainCounit σ hasLeftDerived).app K)
          ((cochainCounit σ hasLeftDerived).app L)) ≫
      (_root_.ModuleCat.UniverseTensor.counit S).app
        ((cochainExtension σ).obj K, (cochainExtension σ).obj L) ≫
      (𝟙 _ ≫ DerivedCategory.Q.map ((Independent.comparison σ).app (K, L)) ≫ 𝟙 _) =
    (Tensor.extension σ).map ((_root_.ModuleCat.UniverseTensor.counit R).app (K, L)) ≫
      (cochainCounit σ hasLeftDerived).app
        ((_root_.ModuleCat.UniverseTensor.cochain R).obj (K, L))
  simp only [Category.id_comp, Category.comp_id]
  erw [← reassoc_of% ((_root_.ModuleCat.UniverseTensor.alignedDerivedIso S).inv.naturality
    (Prod.mkHom ((cochainCounit σ hasLeftDerived).app K)
      ((cochainCounit σ hasLeftDerived).app L)))]
  rw [← _root_.ModuleCat.UniverseTensor.alignedDerivedIso_counit S
    ((cochainExtension σ).obj K) ((cochainExtension σ).obj L)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [comparison_eq_cochainTensorComparison σ K L]
  erw [Tensor.comparisonApp_cochain_counit σ K L]
  erw [← Category.assoc, ← Functor.map_comp,
    _root_.ModuleCat.UniverseTensor.alignedDerivedIso_counit R K L]
  rfl

theorem alignedComparisonIso_eq_legacy :
    alignedComparisonIso σ hasLeftDerived =
      ModuleCat.DerivedExtension.Tensor.comparisonIso σ := by
  apply Iso.ext
  change (alignedSourceIso σ hasLeftDerived).inv ≫ comparison σ hasLeftDerived ≫
    (alignedTargetIso σ hasLeftDerived).hom = Tensor.comparison σ
  rw [← comparison_eq_transport σ hasLeftDerived]
  simp [Category.assoc]

theorem alignedComparisonIsoApp_eq_legacy (K L : derived R) :
    alignedComparisonIsoApp σ hasLeftDerived K L =
      ModuleCat.DerivedExtension.Tensor.comparisonIsoApp σ K L := by
  exact congrArg (fun e => e.app (K, L))
    (alignedComparisonIso_eq_legacy σ hasLeftDerived)

theorem alignedComparisonIso_counit :
    Functor.whiskerLeft ((qh R).prod (qh R))
        (alignedComparisonIso σ hasLeftDerived).hom ≫
          CategoryTheory.ModuleCat.DerivedExtension.Tensor.targetCounit σ =
      CategoryTheory.ModuleCat.DerivedExtension.Tensor.sourceCounit σ ≫
        (Functor.LeftDerived.TensorComparison.rawComparisonIso
          (qh S) (homotopyExtension σ) (homotopyTensor R) (homotopyTensor S)
          (homotopyTensorComparison σ)).inv := by
  rw [alignedComparisonIso_eq_legacy]
  exact ModuleCat.DerivedExtension.Tensor.comparison_counit σ

theorem alignedComparisonIso_inv_counit :
    Functor.whiskerLeft ((qh R).prod (qh R))
        (alignedComparisonIso σ hasLeftDerived).inv ≫
          CategoryTheory.ModuleCat.DerivedExtension.Tensor.sourceCounit σ =
      CategoryTheory.ModuleCat.DerivedExtension.Tensor.targetCounit σ ≫
        (Functor.LeftDerived.TensorComparison.rawComparisonIso
          (qh S) (homotopyExtension σ) (homotopyTensor R) (homotopyTensor S)
          (homotopyTensorComparison σ)).hom := by
  rw [alignedComparisonIso_eq_legacy]
  exact ModuleCat.DerivedExtension.Tensor.comparisonInv_counit σ

end CategoryTheory.ModuleCat.DerivedExtension.Tensor.Independent.Derived

namespace CategoryTheory.ModuleCat.DerivedExtension.Tensor

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)

/-- The native independent comparison in the legacy aligned signature. The preceding
derived compatibility theorem permits existing consumers to use this data directly. -/
abbrev nativeComparisonIso :
    derivedTensor R ⋙ extension σ ≅ (extension σ).prod (extension σ) ⋙ derivedTensor S :=
  Independent.Derived.alignedComparisonIso σ inferInstance

@[simp]
theorem nativeComparisonIso_eq : nativeComparisonIso σ = comparisonIso σ :=
  Independent.Derived.alignedComparisonIso_eq_legacy σ inferInstance

/-- The native comparison component with the legacy aligned type. -/
abbrev nativeComparisonApp (K L : derived R) :
    (derivedTensor R ⋙ extension σ).obj (K, L) ⟶
      ((extension σ).prod (extension σ) ⋙ derivedTensor S).obj (K, L) :=
  (nativeComparisonIso σ).hom.app (K, L)

@[simp]
theorem nativeComparisonApp_eq (K L : derived R) :
    nativeComparisonApp σ K L = comparisonApp σ K L := by
  change (nativeComparisonIso σ).hom.app (K, L) = (comparison σ).app (K, L)
  rw [nativeComparisonIso_eq, comparisonIso_hom]

end CategoryTheory.ModuleCat.DerivedExtension.Tensor
