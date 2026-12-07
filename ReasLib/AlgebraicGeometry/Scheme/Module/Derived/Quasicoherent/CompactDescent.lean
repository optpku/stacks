module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.Coproduct
public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import Mathlib.Topology.QuasiSeparated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.MayerVietoris.Hom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Compact
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Equivalence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.CohomologyDetection
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.Algebra.Category.Grp.Ulift

/-!
# Zariski descent of compactness

The local-to-global input is separated from the compact/perfect criterion: it concerns
compactness of restrictions, without assuming a perfect object or a compact generator.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Pretriangulated

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

open CategoryTheory.Limits Opposite

/-- Pullback along a quasi-compact, quasi-separated morphism preserves compact
quasi-coherent derived objects: its specified right adjoint preserves small
coproducts. In particular this applies to affine open restrictions in the
local-to-global compact/perfect argument. -/
theorem isCompactObject_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    (E : Scheme.ModuleDerived.Quasicoherent Y) (hE : IsCompactObject E) :
    IsCompactObject ((pullback f).obj E) := by
  let adj := pullbackPushforwardAdjunction f
  letI : (pushforwardCohomologyIn f).IsRightAdjoint := adj.isRightAdjoint
  letI : (pushforwardCohomologyIn f).Additive :=
    Functor.additive_of_preserves_binary_products _
  letI : (pullback f).Additive := adj.left_adjoint_additive
  letI : IsCompactObject E := hE
  let e : preadditiveCoyoneda.obj (Opposite.op ((pullback f).obj E)) ≅
      pushforwardCohomologyIn f ⋙ preadditiveCoyoneda.obj (Opposite.op E) :=
    NatIso.ofComponents
      (fun M ↦ (adj.homAddEquiv E M).toAddCommGrpIso)
      (fun g ↦ by
        ext a
        exact adj.homEquiv_naturality_right a g)
  apply IsCompactObject.of_preservesCoproducts_of_locallySmall.{u}
  intro I
  exact CategoryTheory.Limits.preservesColimitsOfShape_of_natIso e.symm

/-- A quasi-compact scheme has a finite cover by affine opens. The empty
scheme is included: the finite family is not required to be nonempty. -/
theorem exists_finite_affine_opens (X : Scheme.{u}) [CompactSpace X] :
    ∃ Us : Set X.Opens, Us ⊆ X.affineOpens ∧ Us.Finite ∧
      (⊤ : X.Opens) = sSup Us := by
  exact X.isBasis_affineOpens.exists_finite_of_isCompact isCompact_univ

/-- Quasi-separatedness supplies the quasi-compact overlaps used in finite
cover descent; neither separatedness nor an affine overlap is asserted. -/
theorem isCompact_affine_overlap {X : Scheme.{u}} [QuasiSeparatedSpace X]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsCompact ((U ⊓ V : X.Opens) : Set X) := by
  exact hU.isCompact.inter_of_isOpen hV.isCompact U.isOpen V.isOpen

/-- Within an affine chart, every quasi-compact open has a finite principal-open
cover. This applies to quasi-compact overlaps after restricting to the chart. -/
theorem exists_finite_basicOpens_of_isCompact (X : Scheme.{u}) [IsAffine X]
    (U : X.Opens) (hU : IsCompact (U : Set X)) :
    ∃ Us : Set X.Opens, Us ⊆ Set.range (X.basicOpen : Γ(X, ⊤) → X.Opens) ∧
      Us.Finite ∧ U = sSup Us := by
  exact (isBasis_basicOpen X).exists_finite_of_isCompact hU

/-- On an affine spectrum a compact quasi-coherent derived object is perfect. The proof
uses the actual derived tilde/global-sections equivalence and the ring-theoretic criterion
07LT, independently of the general qcqs scheme theorem below. -/
theorem isPerfect_of_isCompactObject_spec (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    {E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)}
    (hE : IsCompactObject E) : RingedSpace.ModuleDerived.IsPerfect E.obj := by
  letI : (affineExplicitEquivalence A).symm.functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  have hK : IsCompactObject ((affineAssociatedInverse A).obj E) :=
    (affineExplicitEquivalence A).symm.isCompactObject_obj E hE
  exact (affineAssociatedInverse_isPerfect_iff A E).mp
    ((_root_.DerivedCategory.isPerfect_iff_isCompactObject _).mpr hK)

/-- On an affine spectrum a perfect quasi-coherent derived object is compact. This
uses only the affine equivalence and the ring-theoretic compactness criterion. -/
theorem isCompactObject_of_isPerfect_spec (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    {E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)}
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) : IsCompactObject E := by
  letI : (affineExplicitEquivalence A).symm.functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  exact ((affineExplicitEquivalence A).symm.isCompactObject_obj_iff E).mp
    (_root_.DerivedCategory.IsPerfect.isCompactObject
      ((affineAssociatedInverse_isPerfect_iff A E).mpr hE))

/-- The affine compact/perfect criterion, independent of the general qcqs theorem. -/
theorem isCompactObject_iff_isPerfect_spec (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    IsCompactObject E ↔ RingedSpace.ModuleDerived.IsPerfect E.obj :=
  ⟨isPerfect_of_isCompactObject_spec A, isCompactObject_of_isPerfect_spec A⟩

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open RingedSpace.ModuleDerived

/-- Fixed-right tensor with the actual perfect dual, restricted to quasicoherent
cohomology. The object and map are those of the canonical K-flat tensor. -/
def perfectDualTensor {X : Scheme.{u}} {E : DerivedQCoh X}
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) : DerivedQCoh X ⥤ DerivedQCoh X :=
  (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).lift
    (inclusion X ⋙ CategoryTheory.MonoidalCategory.tensorRight (actualPerfectDual E.obj))
    (actualPerfectDual_tensor_cohomologyIn hE)

/-- Forgetting the property proof retains the specified tensor functor. -/
def perfectDualTensorInclusionIso {X : Scheme.{u}} {E : DerivedQCoh X}
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) :
    perfectDualTensor hE ⋙ inclusion X ≅
      inclusion X ⋙ CategoryTheory.MonoidalCategory.tensorRight (actualPerfectDual E.obj) :=
  Iso.refl _

/-- Tensor preserves coproducts because the actual tensor--RHom adjunction makes
fixed-left tensor a left adjoint; symmetry gives fixed-right tensor. -/
theorem perfectDualTensor_preservesCoproducts {X : Scheme.{u}} {E : DerivedQCoh X}
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (perfectDualTensor hE) := by
  let D := actualPerfectDual E.obj
  letI : (CategoryTheory.MonoidalCategory.tensorLeft D).IsLeftAdjoint :=
    (InternalHom.tensorAdjunction X.toRingedSpace D).isLeftAdjoint
  letI : PreservesColimitsOfShape (Discrete I)
      (CategoryTheory.MonoidalCategory.tensorRight D) :=
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight D)
  letI : PreservesColimitsOfShape (Discrete I) (perfectDualTensor hE ⋙ inclusion X) :=
    preservesColimitsOfShape_of_natIso (perfectDualTensorInclusionIso hE).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (inclusion X)

/-- Top-open derived sections and derived global sections are compared by the
unique isomorphism compatible with their specified cochain units. -/
def topDerivedSectionsIso (X : Scheme.{u}) :
    RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace ⊤ ≅
      RingedSpace.moduleDerivedGlobalSections X.toRingedSpace := by
  letI : (RingedSpace.moduleDerivedGlobalSections X.toRingedSpace).IsRightDerivedFunctor
      (RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace)
      (HomologicalComplex.quasiIso X.toRingedSpace.Modules (ComplexShape.up ℤ)) :=
    RingedSpace.Module.Derived.GlobalSections.isRightDerived X.toRingedSpace
  exact Functor.rightDerivedUnique
    (RF := RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace ⊤)
    (RF' := RingedSpace.moduleDerivedGlobalSections X.toRingedSpace)
    (α := RingedSpace.moduleSectionsAtOpenDerivedUnit X.toRingedSpace ⊤)
    (α'₂ := RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace)
    (W := HomologicalComplex.quasiIso X.toRingedSpace.Modules (ComplexShape.up ℤ))

/-- On an affine spectrum, global sections preserve coproducts: the scalar
restriction in `affineGlobalSections` is an equivalence of module categories. -/
theorem affineGlobalSections_preservesCoproducts (A : CommRingCat.{u}) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (globalSections (Spec A)) := by
  let R := ModuleCat.derivedRestrictionOfScalars (Scheme.ΓSpecIso A).inv.hom
  letI : R.IsEquivalence := by
    change ((ModuleCat.restrictScalars (CategoryTheory.Iso.commRingCatIsoToRingEquiv
      (Scheme.ΓSpecIso A).symm).toRingHom).mapDerivedCategory).IsEquivalence
    exact (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv).mapDerivedCategory.isEquivalence_functor
  exact preservesColimitsOfShape_of_reflects_of_preserves _ R

/-- Derived sections on a qcqs scheme preserve coproducts. Compute them by
pushforward to `Spec Γ(X, 𝒪_X)` and the affine global-sections equivalence. -/
theorem globalSections_preservesCoproducts_qcqs (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (globalSections X) := by
  let f := X.toSpecΓ
  let R := RingedSpace.moduleSectionsRestrictionDerived f.toShHom ⊤
  letI : R.IsEquivalence := by
    change ((ModuleCat.restrictScalars f.appTop.hom).mapDerivedCategory).IsEquivalence
    dsimp only [f]
    rw [Scheme.toSpecΓ_appTop]
    change ((ModuleCat.restrictScalars (CategoryTheory.Iso.commRingCatIsoToRingEquiv
      (Scheme.ΓSpecIso _)).toRingHom).mapDerivedCategory).IsEquivalence
    exact (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv).mapDerivedCategory.isEquivalence_functor
  let e : globalSections X ⋙ R ≅
      pushforwardCohomologyIn f ⋙ globalSections (Spec (Scheme.Γ.obj (Opposite.op X))) :=
    Functor.isoWhiskerLeft (inclusion X)
      (RingedSpace.Module.Derived.GlobalSections.pushforwardIso f.toShHom) ≪≫
    (Functor.isoWhiskerRight (pushforwardCohomologyIn.inclusionIso f)
      (RingedSpace.moduleDerivedGlobalSections _)).symm
  letI : PreservesColimitsOfShape (Discrete I)
      (globalSections (Spec (Scheme.Γ.obj (Opposite.op X)))) :=
    affineGlobalSections_preservesCoproducts (Scheme.Γ.obj (Opposite.op X)) I
  letI : PreservesColimitsOfShape (Discrete I) (pushforwardCohomologyIn f) :=
    pushforwardCohomologyIn.preservesCoproducts f I
  letI : PreservesColimitsOfShape (Discrete I) (globalSections X ⋙ R) :=
    preservesColimitsOfShape_of_natIso e.symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ R

/-- Degree-zero hypercohomology in the Hom universe, using actual derived sections.
The universe lift changes only the carrier's universe. -/
def globalH0ForHom (X : Scheme.{u}) : DerivedQCoh X ⥤ AddCommGrpCat.{u + 1} :=
  inclusion X ⋙ RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace ⊤ ⋙
    DerivedCategory.homologyFunctor _ 0 ⋙ forget₂ _ AddCommGrpCat.{u} ⋙
      AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- Both derived sections and degree-zero homology preserve the specified small
coproducts. Homology preservation uses exact coproducts of modules. -/
theorem globalH0ForHom_preservesCoproducts_qcqs (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (globalH0ForHom X) := by
  letI := globalSections_preservesCoproducts_qcqs X I
  letI : PreservesColimitsOfShape (Discrete I)
      (inclusion X ⋙ RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace ⊤) :=
    preservesColimitsOfShape_of_natIso
      (Functor.isoWhiskerLeft (inclusion X) (topDerivedSectionsIso X)).symm
  letI : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.homologyFunctor
        (ModuleCat (RingedSpace.sectionsRingOnOpen X.toRingedSpace ⊤)) 0) :=
    DerivedCategory.CohomologyIn.homologyFunctor_preservesCoproducts_of_exact 0
  change PreservesColimitsOfShape (Discrete I)
    ((inclusion X ⋙ RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace ⊤) ⋙
      DerivedCategory.homologyFunctor _ 0 ⋙ forget₂ _ AddCommGrpCat.{u} ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u})
  infer_instance

/-- The specified perfect-duality comparison, natural in the quasicoherent target.
Its components are the actual evaluation/global-section equivalences, with the
full-subcategory Hom identification and the harmless universe lift. -/
def perfectHomGlobalH0Iso {X : Scheme.{u}} {E : DerivedQCoh X}
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) :
    perfectDualTensor hE ⋙ globalH0ForHom X ≅
      preadditiveCoyoneda.obj (Opposite.op E) :=
  NatIso.ofComponents
    (fun M ↦ ((AddEquiv.ulift.trans (hE.actualPerfectGlobalH0Equiv M.obj)).trans
      { toFun := fun f ↦ ObjectProperty.homMk f
        invFun := fun f ↦ f.hom
        left_inv := by intro f; rfl
        right_inv := by intro f; rfl
        map_add' := by intro f g; rfl }).toAddCommGrpIso)
    (fun f ↦ by
      ext a
      apply ObjectProperty.hom_ext
      exact hE.actualPerfectGlobalH0Equiv_naturality f.hom a.down)

/-- The order `E∨ ⊗ M` in Stacks 09M1 is obtained from the evaluation-normalized
`M ⊗ E∨` comparison of 08DQ by the canonical symmetry, naturally in `M`. -/
def perfectHomLeftGlobalH0Iso {X : Scheme.{u}} {E : DerivedQCoh X}
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) :
    inclusion X ⋙ CategoryTheory.MonoidalCategory.tensorLeft (actualPerfectDual E.obj) ⋙
        RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace ⊤ ⋙
        DerivedCategory.homologyFunctor _ 0 ⋙ forget₂ _ AddCommGrpCat.{u} ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u} ≅
      preadditiveCoyoneda.obj (Opposite.op E) :=
  Functor.isoWhiskerLeft (inclusion X)
    (Functor.isoWhiskerRight (BraidedCategory.tensorLeftIsoTensorRight (actualPerfectDual E.obj))
      (RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace ⊤ ⋙
        DerivedCategory.homologyFunctor _ 0 ⋙ forget₂ _ AddCommGrpCat.{u} ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u})) ≪≫
    perfectHomGlobalH0Iso hE

/-- The comparison has exactly the existing evaluation-normalized component. -/
@[simp]
theorem perfectHomGlobalH0Iso_hom_app {X : Scheme.{u}} {E : DerivedQCoh X}
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) (M : DerivedQCoh X)
    (a : (perfectDualTensor hE ⋙ globalH0ForHom X).obj M) :
    ((perfectHomGlobalH0Iso hE).hom.app M) a =
      ObjectProperty.homMk (hE.actualPerfectGlobalH0Equiv M.obj a.down) := rfl

/-- Naturality is with respect to the actual tensor, section and Hom maps. -/
theorem perfectHomGlobalH0Iso_naturality {X : Scheme.{u}} {E : DerivedQCoh X}
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) {M N : DerivedQCoh X} (f : M ⟶ N) :
    (perfectDualTensor hE ⋙ globalH0ForHom X).map f ≫
        (perfectHomGlobalH0Iso hE).hom.app N =
      (perfectHomGlobalH0Iso hE).hom.app M ≫
        (preadditiveCoyoneda.obj (Opposite.op E)).map f :=
  (perfectHomGlobalH0Iso hE).hom.naturality f

/-- Hom from a perfect complex preserves coproducts by the tensor, qcqs derived
sections, and exact degree-zero homology calculations. No compact/perfect criterion
or affine-cover compactness descent is used. -/
theorem perfect_preserves_coproducts_qcqs {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] {E : DerivedQCoh X}
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) (I : Type u) :
    PreservesColimitsOfShape (Discrete I)
      (preadditiveCoyoneda.obj (Opposite.op E)) := by
  letI := perfectDualTensor_preservesCoproducts hE I
  letI := globalH0ForHom_preservesCoproducts_qcqs X I
  exact preservesColimitsOfShape_of_natIso (perfectHomGlobalH0Iso hE)

/-- Invertibility concerns the canonical coproduct comparison with its actual
coproduct injections, as opposed to an unspecified isomorphism of Hom groups. -/
theorem perfect_sigmaComparison_isIso_qcqs {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] {E : DerivedQCoh X}
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) {I : Type u}
    (F : I → DerivedQCoh X) :
    IsIso (sigmaComparison (preadditiveCoyoneda.obj (Opposite.op E)) F) := by
  letI := perfect_preserves_coproducts_qcqs hE I
  infer_instance

end

/-- A perfect object of the derived category of quasicoherent modules on a quasi-compact and
quasi-separated scheme is compact. -/
theorem isCompactObject_of_isPerfect {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X]
    {E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)}
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj) : IsCompactObject E := by
  apply IsCompactObject.of_preservesCoproducts_of_locallySmall.{u}
  exact perfect_preserves_coproducts_qcqs hE


/-- Hom from an ambient derived object, tested only on shifted quasicoherent targets.
The source need not have quasicoherent cohomology. -/
noncomputable def relativeHom {X : Scheme.{u}}
    (E : RingedSpace.ModuleDerived X.toRingedSpace) (n : ℤ) :
    DerivedQCoh X ⥤ AddCommGrpCat.{u + 1} :=
  inclusion X ⋙ shiftFunctor _ n ⋙ preadditiveCoyoneda.obj (op E)

/-- Relative compactness for quasicoherent targets, in every integer degree.
Only the target coproducts are taken in `DerivedQCoh X`; in particular this property
can be applied to extension by zero without asserting that it preserves QCoh. -/
def HasQCohCoproductHom {X : Scheme.{u}}
    (E : RingedSpace.ModuleDerived X.toRingedSpace) : Prop :=
  ∀ (n : ℤ) (I : Type u),
    PreservesColimitsOfShape (Discrete I) (relativeHom E n)

/-- The relative condition tests the canonical direct-sum comparison, rather than an
arbitrary isomorphism between Hom groups. -/
theorem hasQCohCoproductHom_iff_comparison {X : Scheme.{u}}
    (E : RingedSpace.ModuleDerived X.toRingedSpace) :
    HasQCohCoproductHom E ↔ ∀ (n : ℤ) (I : Type u) (F : I → DerivedQCoh X),
      IsIso (sigmaComparison (relativeHom E n) F) := by
  constructor
  · intro h n I F
    letI := h n I
    infer_instance
  · intro h n I
    letI (F : I → DerivedQCoh X) :
        IsIso (sigmaComparison (relativeHom E n) F) := h n I F
    letI (F : I → DerivedQCoh X) :
        PreservesColimit (Discrete.functor F) (relativeHom E n) :=
      PreservesCoproduct.of_iso_comparison _ F
    exact preservesColimitsOfShape_of_discrete _

set_option backward.isDefEq.respectTransparency false in
/-- The relative comparison factors through the actual ambient coproduct comparison.
Thus the ambient comparison uses precisely the same coproduct injections. -/
theorem relativeHom_comparison {X : Scheme.{u}}
    (E : RingedSpace.ModuleDerived X.toRingedSpace) (n : ℤ)
    {I : Type u} (F : I → DerivedQCoh X) :
    sigmaComparison (relativeHom E n) F =
      sigmaComparison (shiftFunctor _ n ⋙ preadditiveCoyoneda.obj (op E))
        (fun i ↦ (F i).obj) ≫
      (shiftFunctor _ n ⋙ preadditiveCoyoneda.obj (op E)).map
        (sigmaComparison (inclusion X) F) := by
  apply Sigma.hom_ext
  intro i
  rw [ι_comp_sigmaComparison]
  let G := shiftFunctor (RingedSpace.ModuleDerived X.toRingedSpace) n ⋙
    preadditiveCoyoneda.obj (op E)
  change G.map ((inclusion X).map (Sigma.ι F i)) =
    Sigma.ι (fun i ↦ G.obj ((inclusion X).obj (F i))) i ≫
      sigmaComparison G (fun i ↦ (inclusion X).obj (F i)) ≫
      G.map (sigmaComparison (inclusion X) F)
  rw [ι_comp_sigmaComparison_assoc, ← G.map_comp, ι_comp_sigmaComparison]

set_option backward.isDefEq.respectTransparency false in
/-- One may compute the relative condition using ambient coproducts of QCoh targets.
The inclusion comparison is canonical and invertible by `inclusionPreservesCoproducts`.
No claim about the source being QCoh is used. -/
theorem hasQCohCoproductHom_iff_ambientComparison {X : Scheme.{u}}
    (E : RingedSpace.ModuleDerived X.toRingedSpace) :
    HasQCohCoproductHom E ↔ ∀ (n : ℤ) (I : Type u) (F : I → DerivedQCoh X),
      IsIso (sigmaComparison (shiftFunctor _ n ⋙ preadditiveCoyoneda.obj (op E))
        (fun i ↦ (F i).obj)) := by
  rw [hasQCohCoproductHom_iff_comparison]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro I
  apply forall_congr'
  intro F
  rw [relativeHom_comparison]
  letI : IsIso (sigmaComparison (inclusion X) F) := by infer_instance
  exact isIso_comp_right_iff _ _

/-- Compactness in the ambient category implies the relative property. No geometric
finiteness hypothesis is needed for this implication. -/
theorem hasQCohCoproductHom_of_ambient_compact {X : Scheme.{u}}
    (E : RingedSpace.ModuleDerived X.toRingedSpace) (hE : IsCompactObject E) :
    HasQCohCoproductHom E := by
  intro n I
  letI := hE
  change PreservesColimitsOfShape (Discrete I)
    (inclusion X ⋙ shiftFunctor _ n ⋙ preadditiveCoyoneda.obj (op E))
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The actual extension--restriction adjunction transfers the relative Hom test to
restricted targets. Both sides include all integer shifts of the ambient targets.
The source on the open is arbitrary, and extension by zero is used only in the ambient
category. -/
theorem hasQCohCoproductHom_extensionByZero_iff {X : Scheme.{u}}
    (U : TopologicalSpace.Opens X.carrier)
    [hU : (Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat.{u} RingCat.{u})]
    (E : RingedSpace.moduleDerivedOnOpen X.toRingedSpace U) :
    HasQCohCoproductHom
      ((@RingedSpace.moduleExtensionByZeroFromOpenDerived X.toRingedSpace U hU).obj E) ↔
      ∀ (n : ℤ) (I : Type u), PreservesColimitsOfShape (Discrete I)
        (inclusion X ⋙ shiftFunctor _ n ⋙
          RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U ⋙
          preadditiveCoyoneda.obj (op E)) := by
  let adj := @RingedSpace.OpenSubspace.ExtensionByZero.derivedAdjunction X.toRingedSpace U hU
  letI : (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).IsRightAdjoint :=
    adj.isRightAdjoint
  letI : (@RingedSpace.moduleExtensionByZeroFromOpenDerived X.toRingedSpace U hU).Additive :=
    adj.left_adjoint_additive
  letI : (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).Additive :=
    Functor.additive_of_preserves_binary_products _
  let e (n : ℤ) : relativeHom
      ((@RingedSpace.moduleExtensionByZeroFromOpenDerived X.toRingedSpace U hU).obj E) n ≅
      inclusion X ⋙ shiftFunctor _ n ⋙
        RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U ⋙
        preadditiveCoyoneda.obj (op E) :=
    NatIso.ofComponents
      (fun M ↦ (adj.homAddEquiv E ((shiftFunctor _ n).obj M.obj)).toAddCommGrpIso)
      (fun f ↦ by
        ext a
        exact adj.homEquiv_naturality_right a ((shiftFunctor _ n).map f.hom))
  constructor
  · intro h n I
    letI := h n I
    exact preservesColimitsOfShape_of_natIso (e n)
  · intro h n I
    letI := h n I
    exact preservesColimitsOfShape_of_natIso (e n).symm

set_option backward.isDefEq.respectTransparency false in
/-- Transport the relative condition along an isomorphism of ambient sources. -/
theorem hasQCohCoproductHom_of_iso {X : Scheme.{u}}
    {E F : RingedSpace.ModuleDerived X.toRingedSpace} (e : E ≅ F)
    (hE : HasQCohCoproductHom E) : HasQCohCoproductHom F := by
  intro n I
  letI : PreservesColimitsOfShape (Discrete I)
      ((inclusion X ⋙ shiftFunctor _ n) ⋙ preadditiveCoyoneda.obj (op E)) := by
    simpa only [relativeHom, Functor.assoc] using hE n I
  simpa only [relativeHom, Functor.assoc] using preservesColimitsOfShape_of_natIso
    (Functor.isoWhiskerLeft (inclusion X ⋙ shiftFunctor _ n)
      (preadditiveCoyoneda.mapIso e.symm.op))

set_option backward.isDefEq.respectTransparency false in
/-- Shifting an ambient source only reindexes the integer target tests. -/
theorem hasQCohCoproductHom_shift {X : Scheme.{u}}
    {E : RingedSpace.ModuleDerived X.toRingedSpace}
    (hE : HasQCohCoproductHom E) (m : ℤ) :
    HasQCohCoproductHom (E⟦m⟧) := by
  intro n I
  let adj := (shiftEquiv (RingedSpace.ModuleDerived X.toRingedSpace) m).toAdjunction
  letI : (shiftEquiv (RingedSpace.ModuleDerived X.toRingedSpace) m).functor.Additive :=
    inferInstanceAs (shiftFunctor (RingedSpace.ModuleDerived X.toRingedSpace) m).Additive
  let e₁ : relativeHom (E⟦m⟧) n ≅
      inclusion X ⋙ shiftFunctor _ n ⋙ shiftFunctor _ (-m) ⋙
        preadditiveCoyoneda.obj (op E) :=
    NatIso.ofComponents
      (fun M ↦ (adj.homAddEquiv E (M.obj⟦n⟧)).toAddCommGrpIso)
      (fun f ↦ by
        ext a
        exact adj.homEquiv_naturality_right a (f.hom⟦n⟧'))
  let e : relativeHom (E⟦m⟧) n ≅ relativeHom E (n + -m) := e₁ ≪≫
    Functor.isoWhiskerLeft (inclusion X)
      (Functor.isoWhiskerRight ((shiftFunctorAdd _ n (-m)).symm)
        (preadditiveCoyoneda.obj (op E)))
  letI := hE (n + -m) I
  exact preservesColimitsOfShape_of_natIso e.symm

noncomputable section

/-- Precomposition on the ambient source, leaving the QCoh target test unchanged. -/
def relativeHomPrecomp {X : Scheme.{u}}
    {E F : RingedSpace.ModuleDerived X.toRingedSpace} (f : E ⟶ F) (n : ℤ) :
    relativeHom F n ⟶ relativeHom E n :=
  Functor.whiskerLeft (inclusion X ⋙ shiftFunctor _ n) (preadditiveCoyoneda.map f.op)

set_option backward.isDefEq.respectTransparency false in
/-- The square for the specified coproduct comparison commutes on each injection. -/
theorem relativeHomPrecomp_comparison {X : Scheme.{u}}
    {E G : RingedSpace.ModuleDerived X.toRingedSpace} (f : E ⟶ G)
    (n : ℤ) {I : Type u} (F : I → DerivedQCoh X) :
    Limits.Sigma.map (fun i ↦ (relativeHomPrecomp f n).app (F i)) ≫
        sigmaComparison (relativeHom E n) F =
      sigmaComparison (relativeHom G n) F ≫ (relativeHomPrecomp f n).app (∐ F) := by
  apply Sigma.hom_ext
  intro i
  simp only [Limits.Sigma.ι_map_assoc, ι_comp_sigmaComparison,
    ι_comp_sigmaComparison_assoc]
  exact ((relativeHomPrecomp f n).naturality (Sigma.ι F i)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Direct sums of exact rows of abelian groups are exact. -/
theorem relativeHom_sigma_exact {X : Scheme.{u}}
    {G₁ G₂ G₃ : DerivedQCoh X ⥤ AddCommGrpCat.{u + 1}}
    (α : G₁ ⟶ G₂) (β : G₂ ⟶ G₃) {I : Type u} (F : I → DerivedQCoh X)
    (h : ∀ M, (ComposableArrows.mk₂ (α.app M) (β.app M)).Exact) :
    (ComposableArrows.mk₂ (Limits.Sigma.map (fun i ↦ α.app (F i)))
      (Limits.Sigma.map (fun i ↦ β.app (F i)))).Exact := by
  let D₁ := Discrete.functor (fun i ↦ G₁.obj (F i))
  let D₂ := Discrete.functor (fun i ↦ G₂.obj (F i))
  let D₃ := Discrete.functor (fun i ↦ G₃.obj (F i))
  let a : D₁ ⟶ D₂ := Discrete.natTrans (fun i ↦ α.app (F i.as))
  let b : D₂ ⟶ D₃ := Discrete.natTrans (fun i ↦ β.app (F i.as))
  let S : ShortComplex (Discrete I ⥤ AddCommGrpCat.{u + 1}) :=
    ShortComplex.mk a b (by
      apply NatTrans.ext
      funext i
      exact (h (F i.as)).toIsComplex.zero 0)
  have hS : S.Exact := by
    rw [ShortComplex.exact_iff_isZero_homology]
    apply Functor.isZero
    intro i
    exact ((ShortComplex.exact_iff_isZero_homology _).mp
      ((h (F i.as)).exact 0)).of_iso
        (S.mapHomologyIso ((CategoryTheory.evaluation _ _).obj i)).symm
  letI : HasExactColimitsOfShape (Discrete I) AddCommGrpCat.{u + 1} :=
    HasExactColimitsOfShape.of_domain_equivalence AddCommGrpCat.{u + 1}
      (Discrete.equivalence Equiv.ulift : Discrete (ULift.{u + 1} I) ≌ Discrete I)
  exact (hS.map colim).exact_toComposableArrows

end

/-- Relative QCoh coproduct Hom preservation is closed under the third vertex of a
distinguished triangle, uniformly in all integer target shifts. -/
theorem hasQCohCoproductHom_of_distinguished
    {X : Scheme.{u}} (T : Triangle (RingedSpace.ModuleDerived X.toRingedSpace))
    (hT : T ∈ distTriang (RingedSpace.ModuleDerived X.toRingedSpace))
    (h₁ : HasQCohCoproductHom T.obj₁)
    (h₂ : HasQCohCoproductHom T.obj₂) :
    HasQCohCoproductHom T.obj₃ := by
  rw [hasQCohCoproductHom_iff_comparison]
  intro n I F
  let a := -(T.mor₁⟦(1 : ℤ)⟧')
  let α := relativeHomPrecomp a n
  let β := relativeHomPrecomp T.mor₃ n
  let γ := relativeHomPrecomp T.mor₂ n
  let δ := relativeHomPrecomp T.mor₁ n
  have ex₁ (M : DerivedQCoh X) :
      (ComposableArrows.mk₂ (α.app M) (β.app M)).Exact :=
    (Pretriangulated.preadditiveYoneda_map_distinguished _
      (rot_of_distTriang _ (rot_of_distTriang _ hT)) (M.obj⟦n⟧)).exact_toComposableArrows
  have ex₂ (M : DerivedQCoh X) :
      (ComposableArrows.mk₂ (β.app M) (γ.app M)).Exact :=
    (Pretriangulated.preadditiveYoneda_map_distinguished _
      (rot_of_distTriang _ hT) (M.obj⟦n⟧)).exact_toComposableArrows
  have ex₃ (M : DerivedQCoh X) :
      (ComposableArrows.mk₂ (γ.app M) (δ.app M)).Exact :=
    (Pretriangulated.preadditiveYoneda_map_distinguished T hT
      (M.obj⟦n⟧)).exact_toComposableArrows
  let R₁ := ComposableArrows.mk₄
    (Limits.Sigma.map (fun i ↦ α.app (F i))) (Limits.Sigma.map (fun i ↦ β.app (F i)))
    (Limits.Sigma.map (fun i ↦ γ.app (F i))) (Limits.Sigma.map (fun i ↦ δ.app (F i)))
  let R₂ := ComposableArrows.mk₄ (α.app (∐ F)) (β.app (∐ F))
    (γ.app (∐ F)) (δ.app (∐ F))
  have hx₁ : R₁.Exact := ComposableArrows.exact_of_δ₀
    (relativeHom_sigma_exact α β F ex₁) (ComposableArrows.exact_of_δ₀
      (relativeHom_sigma_exact β γ F ex₂) (relativeHom_sigma_exact γ δ F ex₃))
  have hx₂ : R₂.Exact := ComposableArrows.exact_of_δ₀
    (ex₁ (∐ F)) (ComposableArrows.exact_of_δ₀ (ex₂ (∐ F)) (ex₃ (∐ F)))
  let φ : R₁ ⟶ R₂ := ComposableArrows.homMk₄
    (sigmaComparison (relativeHom (T.obj₂⟦(1 : ℤ)⟧) n) F)
    (sigmaComparison (relativeHom (T.obj₁⟦(1 : ℤ)⟧) n) F)
    (sigmaComparison (relativeHom T.obj₃ n) F)
    (sigmaComparison (relativeHom T.obj₂ n) F)
    (sigmaComparison (relativeHom T.obj₁ n) F)
    (relativeHomPrecomp_comparison a n F) (relativeHomPrecomp_comparison T.mor₃ n F)
    (relativeHomPrecomp_comparison T.mor₂ n F) (relativeHomPrecomp_comparison T.mor₁ n F)
  letI := h₁ n I
  letI := h₂ n I
  letI := hasQCohCoproductHom_shift h₁ 1 n I
  letI := hasQCohCoproductHom_shift h₂ 1 n I
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono hx₁ hx₂ φ
    (by change Epi (sigmaComparison (relativeHom (T.obj₂⟦(1 : ℤ)⟧) n) F); infer_instance)
    (by change IsIso (sigmaComparison (relativeHom (T.obj₁⟦(1 : ℤ)⟧) n) F); infer_instance)
    (by change IsIso (sigmaComparison (relativeHom T.obj₂ n) F); infer_instance)
    (by change Mono (sigmaComparison (relativeHom T.obj₁ n) F); infer_instance)

/-- Relative QCoh coproduct Hom preservation can be recovered from the second and third
vertices of a distinguished triangle. -/
theorem hasQCohCoproductHom_of_distinguished_left
    {X : Scheme.{u}} (T : Triangle (RingedSpace.ModuleDerived X.toRingedSpace))
    (hT : T ∈ distTriang (RingedSpace.ModuleDerived X.toRingedSpace))
    (h₂ : HasQCohCoproductHom T.obj₂)
    (h₃ : HasQCohCoproductHom T.obj₃) :
    HasQCohCoproductHom T.obj₁ := by
  have h := hasQCohCoproductHom_of_distinguished T.rotate
    (rot_of_distTriang _ hT) h₂ h₃
  exact hasQCohCoproductHom_of_iso
    ((shiftEquiv (RingedSpace.ModuleDerived X.toRingedSpace) (1 : ℤ)).unitIso.app
      T.obj₁).symm (hasQCohCoproductHom_shift h (-1))

/-- Relative QCoh coproduct Hom preservation can be recovered from the first and third
vertices of a distinguished triangle. -/
theorem hasQCohCoproductHom_of_distinguished_middle
    {X : Scheme.{u}} (T : Triangle (RingedSpace.ModuleDerived X.toRingedSpace))
    (hT : T ∈ distTriang (RingedSpace.ModuleDerived X.toRingedSpace))
    (h₁ : HasQCohCoproductHom T.obj₁)
    (h₃ : HasQCohCoproductHom T.obj₃) :
    HasQCohCoproductHom T.obj₂ := by
  exact hasQCohCoproductHom_of_distinguished_left T.rotate
    (rot_of_distTriang _ hT) h₃ (hasQCohCoproductHom_shift h₁ 1)

/-- The relative condition is closed under binary biproducts. -/
theorem hasQCohCoproductHom_biprod
    {X : Scheme.{u}} {E F : RingedSpace.ModuleDerived X.toRingedSpace}
    (hE : HasQCohCoproductHom E) (hF : HasQCohCoproductHom F) :
    HasQCohCoproductHom (E ⊞ F) := by
  exact hasQCohCoproductHom_of_distinguished_middle
    (binaryBiproductTriangle E F) (binaryBiproductTriangle_distinguished E F) hE hF

/-- Two-open Mayer--Vietoris gluing is applied to the distinguished triangle supplied by
`ModuleDerived.MayerVietoris.exists_distinguishedTriangle`. The three vertices are kept
explicit here so the statement remains independent of any lower-shriek QCoh instance. -/
theorem hasQCohCoproductHom_of_two_open_cover
    {X : Scheme.{u}} {T : Triangle (RingedSpace.ModuleDerived X.toRingedSpace)}
    (hT : T ∈ distTriang (RingedSpace.ModuleDerived X.toRingedSpace))
    (h₁ : HasQCohCoproductHom T.obj₁)
    (h₂ : HasQCohCoproductHom T.obj₂) :
    HasQCohCoproductHom T.obj₃ := by
  exact hasQCohCoproductHom_of_distinguished T hT h₁ h₂

/-- Apply the previous triangle interface to the canonical lower-shriek triangle for a
two-open cover.  The sheafification hypotheses are explicit data so elaboration does not
silently search for, or manufacture, a QCoh lower-shriek instance. -/
theorem hasQCohCoproductHom_of_two_open_cover_MayerVietoris
    {X : Scheme.{u}} (U V : TopologicalSpace.Opens X.carrier)
    (hUinst : (Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat.{u} RingCat.{u}))
    (hVinst : (Opens.grothendieckTopology (TopCat.of V)).PreservesSheafification
      (forget₂ CommRingCat.{u} RingCat.{u}))
    (hUVinst : (Opens.grothendieckTopology
      (TopCat.of ((U ⊓ V : TopologicalSpace.Opens X.carrier)))).PreservesSheafification
      (forget₂ CommRingCat.{u} RingCat.{u}))
    (hUV : U ⊔ V = ⊤) (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (hUV0 : HasQCohCoproductHom
      ((@RingedSpace.ModuleDerived.MayerVietoris.lowerShriek
        X.toRingedSpace (U ⊓ V) hUVinst).obj E))
    (hU : HasQCohCoproductHom
      ((@RingedSpace.ModuleDerived.MayerVietoris.lowerShriek
        X.toRingedSpace U hUinst).obj E))
    (hV : HasQCohCoproductHom
      ((@RingedSpace.ModuleDerived.MayerVietoris.lowerShriek
        X.toRingedSpace V hVinst).obj E)) :
    HasQCohCoproductHom E := by
  letI := hUinst
  letI := hVinst
  letI := hUVinst
  obtain ⟨δ, hδ⟩ :=
    @RingedSpace.ModuleDerived.MayerVietoris.exists_distinguishedTriangle
      X.toRingedSpace U V hUinst hVinst hUVinst hUV E
  exact hasQCohCoproductHom_of_two_open_cover hδ hUV0
    (hasQCohCoproductHom_biprod hU hV)

set_option backward.isDefEq.respectTransparency false in
/-- Exact open restriction preserves QCoh coproducts, as detected in the ambient category. -/
theorem openPullback_preservesQCohCoproducts {X : Scheme.{u}} (U : X.Opens)
    (I : Type u) : PreservesColimitsOfShape (Discrete I) (OpenImmersion.pullback U.ι) := by
  let R₀ := RingedSpace.OpenSubspace.Restriction.exact X.toRingedSpace U
  letI : PreservesFiniteLimits R₀.obj := R₀.property.1
  letI : PreservesFiniteColimits R₀.obj := R₀.property.2
  letI : PreservesColimitsOfShape (Discrete I) R₀.obj := by
    change PreservesColimitsOfShape (Discrete I)
      (RingedSpace.moduleRestrictionToOpen X.toRingedSpace U)
    infer_instance
  letI : PreservesColimitsOfShape (Discrete I)
      (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U) :=
    DerivedCategory.Coproduct.exactFunctor_preservesCoproductsOfShape (J := I) R₀.obj
  letI : PreservesColimitsOfShape (Discrete I)
      (OpenImmersion.pullback U.ι ⋙ inclusion (Scheme.Opens.toScheme U)) :=
    preservesColimitsOfShape_of_natIso (OpenImmersion.restrictionInclusionIso U).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _
    (inclusion (Scheme.Opens.toScheme U))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual lower-shriek adjunction turns local QCoh Hom preservation into the
ambient relative condition; no QCoh property of extension by zero is asserted. -/
theorem hasQCohCoproductHom_extensionByZero_of_local {X : Scheme.{u}}
    (U : X.Opens)
    (hU : (Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat.{u} RingCat.{u}))
    (E : RingedSpace.ModuleDerived (Scheme.Opens.toScheme U).toRingedSpace)
    (hE : HasQCohCoproductHom E) :
    HasQCohCoproductHom
      ((@RingedSpace.moduleExtensionByZeroFromOpenDerived X.toRingedSpace U hU).obj E) := by
  rw [hasQCohCoproductHom_extensionByZero_iff]
  intro n I
  let R := RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U
  let H := preadditiveCoyoneda.obj (op E)
  let e₁ : inclusion X ⋙ shiftFunctor _ n ⋙ R ⋙ H ≅
      inclusion X ⋙ R ⋙ shiftFunctor _ n ⋙ H := by
    simpa only [Functor.assoc] using
      Functor.isoWhiskerLeft (inclusion X) (Functor.isoWhiskerRight (R.commShiftIso n) H)
  let e₂ : inclusion X ⋙ R ⋙ shiftFunctor _ n ⋙ H ≅
      OpenImmersion.pullback U.ι ⋙ relativeHom E n := by
    exact (Functor.associator (inclusion X) R (shiftFunctor _ n ⋙ H)).symm ≪≫
      Functor.isoWhiskerRight (OpenImmersion.restrictionInclusionIso (X := X) U).symm
        (shiftFunctor _ n ⋙ H) ≪≫
      Functor.associator (OpenImmersion.pullback U.ι)
        (inclusion (Scheme.Opens.toScheme U)) (shiftFunctor _ n ⋙ H)
  letI := hE n I
  letI := openPullback_preservesQCohCoproducts U I
  exact preservesColimitsOfShape_of_natIso (e₁ ≪≫ e₂).symm

/-- Gluing from the three actual open subschemes of a two-open cover. The source is
ambient and the local tests are relative to QCoh target coproducts in every degree. -/
theorem hasQCohCoproductHom_of_two_open_cover_local {X : Scheme.{u}} (U V : X.Opens)
    (hUinst : (Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat.{u} RingCat.{u}))
    (hVinst : (Opens.grothendieckTopology (TopCat.of V)).PreservesSheafification
      (forget₂ CommRingCat.{u} RingCat.{u}))
    (hUVinst : (Opens.grothendieckTopology (TopCat.of (U ⊓ V : X.Opens))).PreservesSheafification
      (forget₂ CommRingCat.{u} RingCat.{u}))
    (hUV : U ⊔ V = ⊤) (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (hU : HasQCohCoproductHom (X := Scheme.Opens.toScheme U)
      ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E))
    (hV : HasQCohCoproductHom (X := Scheme.Opens.toScheme V)
      ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V).obj E))
    (hW : HasQCohCoproductHom (X := Scheme.Opens.toScheme (U ⊓ V : X.Opens))
      ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (U ⊓ V)).obj E)) :
    HasQCohCoproductHom E := by
  exact hasQCohCoproductHom_of_two_open_cover_MayerVietoris U V hUinst hVinst hUVinst hUV E
    (hasQCohCoproductHom_extensionByZero_of_local (U ⊓ V) hUVinst _ hW)
    (hasQCohCoproductHom_extensionByZero_of_local U hUinst _ hU)
    (hasQCohCoproductHom_extensionByZero_of_local V hVinst _ hV)

/-- Compactness descends from the canonical affine open cover of a qcqs scheme.
The geometric proof obligation is finite affine-cover descent for Hom into coproducts,
including the quasi-compact overlaps; preservation of coproducts by open pushforward alone
only proves the opposite (restriction) direction. No assertion about the cohomological
dimension of all module sheaves is needed. -/
theorem isCompactObject_of_affineOpenCover {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (hE : ∀ i : X.affineOpenCover.I₀,
      IsCompactObject ((pullback (X.affineOpenCover.f i)).obj E)) :
    IsCompactObject E := by
  let U := X.affineOpenCover
  have hU : Scheme.FpqcCovering (fun i : U.I₀ ↦ Over.mk (U.f i)) := by
    change Presieve.ofArrows (fun i : U.I₀ ↦ Spec (U.X i)) U.f ∈
      Scheme.fpqcPrecoverage X
    exact Scheme.zariskiPrecoverage_le_fpqcPrecoverage X U.openCover.mem₀
  apply isCompactObject_of_isPerfect
  apply (Scheme.ModuleDerived.isPerfect_iff_fpqcCovering _ hU E.obj).mpr
  intro i
  exact isPerfect_of_isCompactObject_spec (U.X i) (hE i)

end AlgebraicGeometry.Scheme.DerivedQCoh
