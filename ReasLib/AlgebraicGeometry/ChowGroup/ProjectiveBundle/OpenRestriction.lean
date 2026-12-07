module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.Formula
public import ReasLib.AlgebraicGeometry.ChowGroup.Localization

/-!
# Open restriction of a represented projective bundle

The maps here use the actual inverse-image open subscheme and transport only along the
structural triangle. The representation on that specified restriction is supplied as data.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.ProjectiveBundle.Formula

/-! The following constructions keep the inverse-image open itself as the source. -/

/-- The canonical comparison between the pullback of `E` along the inverse-image open and
the pullback of the restricted module along the restricted projective-bundle map. -/
noncomputable def inverseImageSourceIso
    {X P : Scheme.{u}} (E : X.Modules) (π : P ⟶ X) (U : X.Opens) :
    (Scheme.Modules.pullback (π ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback π).obj E) ≅
      (Scheme.Modules.pullback (π.resLE U (π ⁻¹ᵁ U) le_rfl)).obj
        ((Scheme.Modules.pullback U.ι).obj E) :=
  (Scheme.Modules.pullbackComp ((π ⁻¹ᵁ U).ι) π).app E ≪≫
    (Scheme.Modules.pullbackCongr (Scheme.Hom.resLE_comp_ι π le_rfl).symm).app E ≪≫
    ((Scheme.Modules.pullbackComp (π.resLE U (π ⁻¹ᵁ U) le_rfl) U.ι).app E).symm

/-- The tautological quotient on the actual inverse-image open, transported through the
canonical source comparison. -/
noncomputable def openRestrictionQuotient
    {X P : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E)) :
    CategoryTheory.InvertibleQuotient
      ((Scheme.Modules.pullback (π.resLE U (π ⁻¹ᵁ U) le_rfl)).obj
        ((Scheme.Modules.pullback U.ι).obj E)) :=
  CategoryTheory.InvertibleQuotient.precomposeIso
    (inverseImageSourceIso E π U).symm
    (CategoryTheory.InvertibleQuotient.pullback ((π ⁻¹ᵁ U).ι)
      (Scheme.ProjectiveBundle.tautologicalQuotient π hπ))

@[simp]
theorem openRestrictionQuotient_object
    {X P : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E)) :
    (openRestrictionQuotient E π hπ U hπU).object =
      (Scheme.Modules.pullback (π ⁻¹ᵁ U).ι).obj
        (Scheme.ProjectiveBundle.tautologicalSheaf π hπ) := rfl

/-- The quotient map is the actual pullback quotient map after source transport. -/
theorem openRestrictionQuotient_hom
    {X P : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E)) :
    (openRestrictionQuotient E π hπ U hπU).hom =
      (inverseImageSourceIso E π U).inv ≫
        (Scheme.Modules.pullback (π ⁻¹ᵁ U).ι).map
          (Scheme.ProjectiveBundle.tautologicalQuotient π hπ).hom := rfl

/- The lift of the actual pulled-back quotient through the specified restricted
projective-bundle representation. Its underlying morphism is the (possibly nontrivial)
classifying self-map of the inverse-image open. -/
noncomputable def openRestrictionClassifyingLift
    {X P : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E)) :
    Scheme.ProjectiveBundle.Lift (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) :=
  hπU.liftOfQuotientClass (π.resLE U (π ⁻¹ᵁ U) le_rfl)
    (CategoryTheory.InvertibleQuotient.IsoClass.mk
      (openRestrictionQuotient E π hπ U hπU))

/- The classifying lift realizes the quotient class of the actual open restriction. -/
theorem openRestrictionClassifyingLift_class
    {X P : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E)) :
    hπU.liftToQuotientClass (π.resLE U (π ⁻¹ᵁ U) le_rfl)
        (openRestrictionClassifyingLift E π hπ U hπU) =
      CategoryTheory.InvertibleQuotient.IsoClass.mk
        (openRestrictionQuotient E π hπ U hπU) := by
  exact hπU.liftOfQuotientClass_spec _ _

/-- The restricted representation classifies the actual pulled-back quotient at its
identity lift. This records the origin of the polarization, rather than a Chern equality. -/
def IsCompatibleOpenRestriction
    {X P : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E)) : Prop :=
  hπU.liftToQuotientClass (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      (Scheme.ProjectiveBundle.Lift.identity (π.resLE U (π ⁻¹ᵁ U) le_rfl)) =
    CategoryTheory.InvertibleQuotient.IsoClass.mk
      (openRestrictionQuotient E π hπ U hπU)

/-- Only a compatible restricted representation has identity classifying lift. -/
theorem openRestrictionClassifyingLift_eq_identity
    {X P : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E))
    (hcompat : IsCompatibleOpenRestriction E π hπ U hπU) :
    openRestrictionClassifyingLift E π hπ U hπU =
      Scheme.ProjectiveBundle.Lift.identity (π.resLE U (π ⁻¹ᵁ U) le_rfl) := by
  apply hπU.liftToQuotientClass_injective (π.resLE U (π ⁻¹ᵁ U) le_rfl)
  exact (openRestrictionClassifyingLift_class E π hπ U hπU).trans hcompat.symm

/-- Direct comparison with the actual inverse-image restriction. The target isomorphism
is uniquely forced by the compatible quotient class; no arbitrary isomorphism is supplied. -/
noncomputable def openRestrictionTautologicalIdentityIso
    {X P : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E))
    (hcompat : IsCompatibleOpenRestriction E π hπ U hπU) :
    Scheme.ProjectiveBundle.tautologicalSheaf
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU ≅
      (Scheme.Modules.pullback (π ⁻¹ᵁ U).ι).obj
        (Scheme.ProjectiveBundle.tautologicalSheaf π hπ) :=
  ((Scheme.Modules.pullbackId (π ⁻¹ᵁ U).toScheme).app
      (Scheme.ProjectiveBundle.tautologicalSheaf
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU)).symm ≪≫
    hπU.pullbackTautologicalSheafIso _
      (Scheme.ProjectiveBundle.Lift.identity (π.resLE U (π ⁻¹ᵁ U) le_rfl)) ≪≫
    CategoryTheory.InvertibleQuotient.targetIsoOfMkEq hcompat

/-- The direct comparison intertwines the specified tautological quotient maps. -/
theorem openRestrictionTautologicalIdentityIso_hom
    {X P : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E))
    (hcompat : IsCompatibleOpenRestriction E π hπ U hπU) :
    (Scheme.ProjectiveBundle.tautologicalQuotient
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU).hom ≫
      (openRestrictionTautologicalIdentityIso E π hπ U hπU hcompat).hom =
    (inverseImageSourceIso E π U).inv ≫
      (Scheme.Modules.pullback (π ⁻¹ᵁ U).ι).map
        (Scheme.ProjectiveBundle.tautologicalQuotient π hπ).hom := by
  sorry

/- The canonical target comparison on the inverse-image open. The source is the pullback
of the restricted tautological sheaf along the actual classifying self-map. -/
noncomputable def openRestrictionTautologicalIso
    {X P : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E)) :
    (Scheme.Modules.pullback (openRestrictionClassifyingLift E π hπ U hπU).hom).obj
        (Scheme.ProjectiveBundle.tautologicalSheaf
          (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU) ≅
      (openRestrictionQuotient E π hπ U hπU).object := by
  let σ := openRestrictionClassifyingLift E π hπ U hπU
  let q := openRestrictionQuotient E π hπ U hπU
  let qσ := hπU.liftSourceQuotient (π.resLE U (π ⁻¹ᵁ U) le_rfl) σ
  have hclass : CategoryTheory.InvertibleQuotient.IsoClass.mk qσ =
      CategoryTheory.InvertibleQuotient.IsoClass.mk q := by
    change hπU.liftToQuotientClass (π.resLE U (π ⁻¹ᵁ U) le_rfl) σ = _
    exact openRestrictionClassifyingLift_class E π hπ U hπU
  exact hπU.pullbackTautologicalSheafIso _ σ ≪≫
    CategoryTheory.InvertibleQuotient.targetIsoOfMkEq hclass

theorem openRestrictionTautologicalIso_hom
    {X P : Scheme.{u}} (E : X.Modules) (π : P ⟶ X)
    (hπ : Scheme.ProjectiveBundle.Representation π E) (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) ((Scheme.Modules.pullback U.ι).obj E)) :
    (Scheme.ProjectiveBundle.Lift.pullbackSourceIso
        (openRestrictionClassifyingLift E π hπ U hπU)
        ((Scheme.Modules.pullback U.ι).obj E)).inv ≫
      (Scheme.Modules.pullback (openRestrictionClassifyingLift E π hπ U hπU).hom).map
        (Scheme.ProjectiveBundle.tautologicalQuotient
          (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU).hom ≫
        (openRestrictionTautologicalIso E π hπ U hπU).hom =
      (inverseImageSourceIso E π U).inv ≫
        (Scheme.Modules.pullback (π ⁻¹ᵁ U).ι).map
          (Scheme.ProjectiveBundle.tautologicalQuotient π hπ).hom := by
  let σ := openRestrictionClassifyingLift E π hπ U hπU
  let q := openRestrictionQuotient E π hπ U hπU
  let qσ := hπU.liftSourceQuotient (π.resLE U (π ⁻¹ᵁ U) le_rfl) σ
  have hclass : CategoryTheory.InvertibleQuotient.IsoClass.mk qσ =
      CategoryTheory.InvertibleQuotient.IsoClass.mk q :=
    openRestrictionClassifyingLift_class E π hπ U hπU
  change (Scheme.ProjectiveBundle.Lift.pullbackSourceIso σ
      ((Scheme.Modules.pullback U.ι).obj E)).inv ≫
    (Scheme.Modules.pullback σ.hom).map
      (Scheme.ProjectiveBundle.tautologicalQuotient
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU).hom ≫
    ((hπU.pullbackTautologicalSheafIso _ σ).hom ≫
      (CategoryTheory.InvertibleQuotient.targetIsoOfMkEq hclass).hom) = q.hom
  rw [← Category.assoc _ (hπU.pullbackTautologicalSheafIso _ σ).hom,
    hπU.pullbackTautologicalIso_spec]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact CategoryTheory.InvertibleQuotient.targetIsoOfMkEq_spec hclass

/-- On the actual inverse-image open, the tautological first-Chern generator restricts
to the generator for the object of the pulled-back quotient. No comparison with an
independently supplied restricted tautological sheaf is used. -/
theorem firstChernGeneratorCycle_openRestriction_chowClass
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      ((Scheme.Modules.pullback U.ι).obj E)) (k : ℤ) (x : P) :
    letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
    letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (π ≫ p)
    letI : IsLocallyNoetherian (π ⁻¹ᵁ U).toScheme :=
      LocallyOfFiniteType.isLocallyNoetherian ((π ⁻¹ᵁ U).ι ≫ (π ≫ p))
    letI : Scheme.Modules.Invertible (Scheme.ProjectiveBundle.tautologicalSheaf π hπ) :=
      Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ
    letI : Scheme.Modules.Invertible (openRestrictionQuotient E π hπ U hπU).object :=
      Scheme.Modules.pullback_isInvertible (π ⁻¹ᵁ U).ι
        (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
    ∀ (hx : (π ≫ p).relativeDimensionFunction δ x = k + 1)
      (hxU : x ∈ π ⁻¹ᵁ U),
    chowClass (((π ⁻¹ᵁ U).ι ≫ (π ≫ p)).relativeDimensionFunction δ) k
        (CycleGroup.Localization.openPullback (π ≫ p) δ (π ⁻¹ᵁ U) k
          (Scheme.Modules.firstChernGeneratorCycle ((π ≫ p).relativeDimensionFunction δ)
            (Scheme.ProjectiveBundle.tautologicalSheaf π hπ) k x hx)) =
      chowClass (((π ⁻¹ᵁ U).ι ≫ (π ≫ p)).relativeDimensionFunction δ) k
        (Scheme.Modules.firstChernGeneratorCycle
          (((π ⁻¹ᵁ U).ι ≫ (π ≫ p)).relativeDimensionFunction δ)
          (openRestrictionQuotient E π hπ U hπU).object k (⟨x, hxU⟩ : (π ⁻¹ᵁ U).toScheme)
          ((CycleGroup.Localization.relativeDimensionFunction_openInclusion
            (π ≫ p) δ (π ⁻¹ᵁ U) ⟨x, hxU⟩).symm.trans hx)) := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (π ≫ p)
  letI : IsLocallyNoetherian (π ⁻¹ᵁ U).toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian ((π ⁻¹ᵁ U).ι ≫ (π ≫ p))
  letI : Scheme.Modules.Invertible (Scheme.ProjectiveBundle.tautologicalSheaf π hπ) :=
    Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ
  letI : Scheme.Modules.Invertible (openRestrictionQuotient E π hπ U hπU).object :=
    Scheme.Modules.pullback_isInvertible (π ⁻¹ᵁ U).ι
      (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
  intro hx hxU
  exact Scheme.Modules.firstChernGeneratorCycle_openPullback_chowClass
    (π ≫ p) δ (Scheme.ProjectiveBundle.tautologicalSheaf π hπ) (π ⁻¹ᵁ U) k x hx hxU

set_option maxHeartbeats 1600000 in
/-- Any nonzero meromorphic section of the actual restricted tautological quotient on
the restricted point closure gives the Chow class of the ambient generator's open pullback. -/
theorem firstChernGeneratorCycle_openRestriction_nonzeroMeromorphicSection_chowClass
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      ((Scheme.Modules.pullback U.ι).obj E)) (k : ℤ) (x : (π ⁻¹ᵁ U).toScheme) :
    letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
    letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (π ≫ p)
    letI : IsLocallyNoetherian (π ⁻¹ᵁ U).toScheme :=
      LocallyOfFiniteType.isLocallyNoetherian ((π ⁻¹ᵁ U).ι ≫ (π ≫ p))
    letI : Scheme.Modules.Invertible (Scheme.ProjectiveBundle.tautologicalSheaf π hπ) :=
      Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ
    letI : Scheme.Modules.Invertible (openRestrictionQuotient E π hπ U hπU).object :=
      Scheme.Modules.pullback_isInvertible (π ⁻¹ᵁ U).ι
        (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
    ∀ (hx : (π ≫ p).relativeDimensionFunction δ ((π ⁻¹ᵁ U).ι x) = k + 1),
    ∀ (s : (Scheme.PointClosure.scheme x).toLocallyRingedSpace.meromorphicSections
      ((Scheme.Modules.pullback (Scheme.PointClosure.ι x)).obj
        (openRestrictionQuotient E π hπ U hπU).object)) (hs : s ≠ 0),
    chowClass (((π ⁻¹ᵁ U).ι ≫ (π ≫ p)).relativeDimensionFunction δ) k
        (CycleGroup.Localization.openPullback (π ≫ p) δ (π ⁻¹ᵁ U) k
          (Scheme.Modules.firstChernGeneratorCycle ((π ≫ p).relativeDimensionFunction δ)
            (Scheme.ProjectiveBundle.tautologicalSheaf π hπ) k ((π ⁻¹ᵁ U).ι x) hx)) =
      chowClass (((π ⁻¹ᵁ U).ι ≫ (π ≫ p)).relativeDimensionFunction δ) k
        (WeilDivisor.pointClosureCycle
          (((π ⁻¹ᵁ U).ι ≫ (π ≫ p)).relativeDimensionFunction δ) k
          x
          ((CycleGroup.Localization.relativeDimensionFunction_openInclusion
            (π ≫ p) δ (π ⁻¹ᵁ U) x).symm.trans hx)
          (Scheme.nonzeroMeromorphicSectionWeilDivisor
            (Scheme.PointClosure.scheme x)
            ((Scheme.Modules.pullback (Scheme.PointClosure.ι x)).obj
              (openRestrictionQuotient E π hπ U hπU).object) s hs)) := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (π ≫ p)
  letI : IsLocallyNoetherian (π ⁻¹ᵁ U).toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian ((π ⁻¹ᵁ U).ι ≫ (π ≫ p))
  letI : Scheme.Modules.Invertible (Scheme.ProjectiveBundle.tautologicalSheaf π hπ) :=
    Scheme.ProjectiveBundle.tautologicalSheaf_isInvertible π hπ
  letI : Scheme.Modules.Invertible (openRestrictionQuotient E π hπ U hπU).object :=
    Scheme.Modules.pullback_isInvertible (π ⁻¹ᵁ U).ι
      (Scheme.ProjectiveBundle.tautologicalSheaf π hπ)
  dsimp only
  intro hx s hs
  exact Scheme.Modules.firstChernGeneratorCycle_openPullback_nonzeroMeromorphicSection_chowClass_eq_of_mem
    (π ≫ p) δ (Scheme.ProjectiveBundle.tautologicalSheaf π hπ) (π ⁻¹ᵁ U) k x hx s hs

/-- Transport relative Chow groups along an equality of structural morphisms. -/
noncomputable def structuralReindex
    {S T : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (f g : T ⟶ S) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (h : f = g) (n : ℤ) :
    @ChowGroup T (LocallyOfFiniteType.isLocallyNoetherian f)
        (f.relativeDimensionFunction δ) inferInstance n ≃+
      @ChowGroup T (LocallyOfFiniteType.isLocallyNoetherian g)
        (g.relativeDimensionFunction δ) inferInstance n := by
  subst g
  exact AddEquiv.refl _

/-- The structural triangle of open restriction identifies the two relative
Chow gradings. This is transport along `resLE_comp_ι`, not a chosen bundle isomorphism. -/
noncomputable def totalSpaceOpenReindex
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      ((Scheme.Modules.pullback U.ι).obj E)) (n : ℤ) :
    letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
    @ChowGroup (π ⁻¹ᵁ U).toScheme
        (LocallyOfFiniteType.isLocallyNoetherian ((π ⁻¹ᵁ U).ι ≫ (π ≫ p)))
        (((π ⁻¹ᵁ U).ι ≫ (π ≫ p)).relativeDimensionFunction δ) inferInstance n ≃+
      totalSpaceChowGroup δ (U.ι ≫ p) ((Scheme.Modules.pullback U.ι).obj E) r
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU n := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  have h : π.resLE U (π ⁻¹ᵁ U) le_rfl ≫ (U.ι ≫ p) =
      (π ⁻¹ᵁ U).ι ≫ (π ≫ p) := by
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
  letI : LocallyOfFiniteType (π.resLE U (π ⁻¹ᵁ U) le_rfl ≫ (U.ι ≫ p)) :=
    locallyOfFiniteTypeComp hπU (U.ι ≫ p) r
  exact structuralReindex δ ((π ⁻¹ᵁ U).ι ≫ (π ≫ p))
    (π.resLE U (π ⁻¹ᵁ U) le_rfl ≫ (U.ι ≫ p)) h.symm n

/-- Open restriction on the total space followed by the explicit structural
transport. The representation on the restricted projective bundle is supplied;
no representation is chosen from an existence theorem. -/
noncomputable def totalSpaceOpenPullback
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      ((Scheme.Modules.pullback U.ι).obj E)) (n : ℤ) :
    totalSpaceChowGroup δ p E r π hπ n →+
      totalSpaceChowGroup δ (U.ι ≫ p) ((Scheme.Modules.pullback U.ι).obj E) r
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU n := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  exact (totalSpaceOpenReindex δ p E r π hπ U hπU n).toAddMonoidHom.comp
    (Localization.openPullback (π ≫ p) δ (π ⁻¹ᵁ U) n)

/-- Structural transport along reflexivity is the identity. -/
theorem structuralReindex_refl
    {S T : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (f : T ⟶ S) [LocallyOfFiniteType f] (n : ℤ) :
    structuralReindex δ f f rfl n = AddEquiv.refl _ := rfl

/-- Structural transport commutes with transport of the degree. -/
theorem structuralReindex_reindex
    {S T : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (f g : T ⟶ S) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (h : f = g) {a b : ℤ} (hab : a = b)
    (α : @ChowGroup T (LocallyOfFiniteType.isLocallyNoetherian f)
      (f.relativeDimensionFunction δ) inferInstance a) :
    structuralReindex δ f g h b
        (AddEquiv.cast (M := fun n : ℤ ↦ @ChowGroup T
          (LocallyOfFiniteType.isLocallyNoetherian f)
          (f.relativeDimensionFunction δ) inferInstance n) hab α) =
      AddEquiv.cast (M := fun n : ℤ ↦ @ChowGroup T
        (LocallyOfFiniteType.isLocallyNoetherian g)
        (g.relativeDimensionFunction δ) inferInstance n) hab
        (structuralReindex δ f g h a α) := by
  subst g
  subst b
  rfl

/-- The total-space open transport commutes with transport of the degree. -/
theorem totalSpaceOpenReindex_reindex
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      ((Scheme.Modules.pullback U.ι).obj E)) {a b : ℤ} (h : a = b) :
    letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
    ∀ α : @ChowGroup (π ⁻¹ᵁ U).toScheme
      (LocallyOfFiniteType.isLocallyNoetherian ((π ⁻¹ᵁ U).ι ≫ (π ≫ p)))
      (((π ⁻¹ᵁ U).ι ≫ (π ≫ p)).relativeDimensionFunction δ) inferInstance a,
    totalSpaceOpenReindex δ p E r π hπ U hπU b
        (AddEquiv.cast (M := fun n : ℤ ↦ @ChowGroup (π ⁻¹ᵁ U).toScheme
          (LocallyOfFiniteType.isLocallyNoetherian ((π ⁻¹ᵁ U).ι ≫ (π ≫ p)))
          (((π ⁻¹ᵁ U).ι ≫ (π ≫ p)).relativeDimensionFunction δ) inferInstance n) h α) =
      reindex δ (U.ι ≫ p) ((Scheme.Modules.pullback U.ι).obj E) r
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU h
        (totalSpaceOpenReindex δ p E r π hπ U hπU a α) := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  subst b
  try dsimp only
  intro α
  rfl

/-- Open pullback on total-space Chow groups commutes with degree transport. -/
theorem totalSpaceOpenPullback_reindex
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      ((Scheme.Modules.pullback U.ι).obj E)) {a b : ℤ} (h : a = b)
    (α : totalSpaceChowGroup δ p E r π hπ a) :
    totalSpaceOpenPullback δ p E r π hπ U hπU b (reindex δ p E r π hπ h α) =
      reindex δ (U.ι ≫ p) ((Scheme.Modules.pullback U.ι).obj E) r
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU h
        (totalSpaceOpenPullback δ p E r π hπ U hπU a α) := by
  subst b
  rfl

/-- Structural transport descends the corresponding explicit transport of cycles. -/
theorem structuralReindex_chowClass
    {S T : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (f g : T ⟶ S) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (h : f = g) (n : ℤ) (α : CycleGroup T (f.relativeDimensionFunction δ) n) :
    structuralReindex δ f g h n
        (@chowClass T (LocallyOfFiniteType.isLocallyNoetherian f)
          (f.relativeDimensionFunction δ) inferInstance n α) =
      @chowClass T (LocallyOfFiniteType.isLocallyNoetherian g)
        (g.relativeDimensionFunction δ) inferInstance n
        (CycleGroup.Localization.structuralReindex δ f g h n α) := by
  subst g
  rfl

/-- The total-space comparison on a cycle class is its structural cycle transport. -/
theorem totalSpaceOpenReindex_chowClass
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      ((Scheme.Modules.pullback U.ι).obj E)) (n : ℤ) :
    letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
    letI : LocallyOfFiniteType (π.resLE U (π ⁻¹ᵁ U) le_rfl ≫ (U.ι ≫ p)) :=
      locallyOfFiniteTypeComp hπU (U.ι ≫ p) r
    ∀ α : CycleGroup (π ⁻¹ᵁ U).toScheme
      (((π ⁻¹ᵁ U).ι ≫ (π ≫ p)).relativeDimensionFunction δ) n,
    totalSpaceOpenReindex δ p E r π hπ U hπU n
        (@chowClass (π ⁻¹ᵁ U).toScheme
          (LocallyOfFiniteType.isLocallyNoetherian ((π ⁻¹ᵁ U).ι ≫ (π ≫ p)))
          (((π ⁻¹ᵁ U).ι ≫ (π ≫ p)).relativeDimensionFunction δ) inferInstance n α) =
      @chowClass (π ⁻¹ᵁ U).toScheme
        (LocallyOfFiniteType.isLocallyNoetherian (π.resLE U (π ⁻¹ᵁ U) le_rfl ≫ (U.ι ≫ p)))
        ((π.resLE U (π ⁻¹ᵁ U) le_rfl ≫ (U.ι ≫ p)).relativeDimensionFunction δ) inferInstance n
        (CycleGroup.Localization.structuralReindex δ
          ((π ⁻¹ᵁ U).ι ≫ (π ≫ p))
          (π.resLE U (π ⁻¹ᵁ U) le_rfl ≫ (U.ι ≫ p))
          (by simp only [← Category.assoc, Scheme.Hom.resLE_comp_ι]) n α) := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  letI : LocallyOfFiniteType (π.resLE U (π ⁻¹ᵁ U) le_rfl ≫ (U.ι ≫ p)) :=
    locallyOfFiniteTypeComp hπU (U.ι ≫ p) r
  try dsimp only
  intro α
  exact structuralReindex_chowClass δ _ _
    (by simp only [← Category.assoc, Scheme.Hom.resLE_comp_ι]) n α

/-- On a total-space cycle class, open pullback restricts the actual cycle coefficients
and then transports along the structural triangle. -/
theorem totalSpaceOpenPullback_chowClass
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      ((Scheme.Modules.pullback U.ι).obj E)) (n : ℤ) :
    letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
    ∀ α : CycleGroup P ((π ≫ p).relativeDimensionFunction δ) n,
    totalSpaceOpenPullback δ p E r π hπ U hπU n
        (@chowClass P (LocallyOfFiniteType.isLocallyNoetherian (π ≫ p))
          ((π ≫ p).relativeDimensionFunction δ) inferInstance n α) =
      totalSpaceOpenReindex δ p E r π hπ U hπU n
        (@chowClass (π ⁻¹ᵁ U).toScheme
          (LocallyOfFiniteType.isLocallyNoetherian ((π ⁻¹ᵁ U).ι ≫ (π ≫ p)))
          (((π ⁻¹ᵁ U).ι ≫ (π ≫ p)).relativeDimensionFunction δ) inferInstance n
          (CycleGroup.Localization.openPullback (π ≫ p) δ (π ⁻¹ᵁ U) n α)) := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  try dsimp only
  intro α
  rfl

/-! The cycle-level comparison used for the quotient descent below.  The comparison is
formulated on an actual cycle representative: after coefficientwise `openPullback`, the
generator on every point closure is represented by any nonzero meromorphic section of the
restricted tautological module.  The named generator comparison in `FirstChern.lean` is the
geometric input; keeping this statement separate makes the passage through the Chow quotient
explicit and prevents an anonymous proof obligation from being hidden in the final theorem. -/
theorem totalSpaceOpenPullback_firstChernClassCap_cycle
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      ((Scheme.Modules.pullback U.ι).obj E))
    (hcompat : IsCompatibleOpenRestriction E π hπ U hπU) (k : ℤ) :
    letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
    ∀ α : CycleGroup P ((π ≫ p).relativeDimensionFunction δ) k,
      totalSpaceOpenPullback δ p E r π hπ U hπU (k - 1)
          (firstChernClassCap δ p E r π hπ k
            (@chowClass P (LocallyOfFiniteType.isLocallyNoetherian (π ≫ p))
              ((π ≫ p).relativeDimensionFunction δ) inferInstance k α)) =
        firstChernClassCap δ (U.ι ≫ p) ((Scheme.Modules.pullback U.ι).obj E) r
          (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU k
          (totalSpaceOpenPullback δ p E r π hπ U hπU k
            (@chowClass P (LocallyOfFiniteType.isLocallyNoetherian (π ≫ p))
              ((π ≫ p).relativeDimensionFunction δ) inferInstance k α)) := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  intro α
  sorry

/-! The first-Chern cap is compatible with restriction to the inverse-image open.

The degree on both sides is written explicitly: capping a degree-`k` class lowers the
degree to `k - 1`, and `totalSpaceOpenPullback` is then applied at that degree.  The
compatibility hypothesis identifies the restricted tautological module with the original
module pulled back along `(π ⁻¹ᵁ U).ι`. The total-space open map is the actual `openPullback` on `(π ⁻¹ᵁ U).toScheme`, followed by the structural
reindexing above.
-/
theorem totalSpaceOpenPullback_firstChernClassCap
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      ((Scheme.Modules.pullback U.ι).obj E))
    (hcompat : IsCompatibleOpenRestriction E π hπ U hπU) (k : ℤ)
    (α : totalSpaceChowGroup δ p E r π hπ k) :
    totalSpaceOpenPullback δ p E r π hπ U hπU (k - 1)
        (firstChernClassCap δ p E r π hπ k α) =
      firstChernClassCap δ (U.ι ≫ p) ((Scheme.Modules.pullback U.ι).obj E) r
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU k
        (totalSpaceOpenPullback δ p E r π hπ U hπU k α) := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p r
  refine QuotientAddGroup.induction_on α ?_
  intro a
  exact totalSpaceOpenPullback_firstChernClassCap_cycle δ p E r π hπ U hπU hcompat k a

/-! Iterated tautological first-Chern caps commute with restriction.  The only geometric
input is the preceding one-step compatibility; all other steps are degree transports. -/
theorem totalSpaceOpenPullback_c1PowerCap
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      ((Scheme.Modules.pullback U.ι).obj E))
    (hcompat : IsCompatibleOpenRestriction E π hπ U hπU) (k : ℤ) (s : ℕ)
    (α : totalSpaceChowGroup δ p E r π hπ k) :
    totalSpaceOpenPullback δ p E r π hπ U hπU (k - (s : ℤ))
        (c1PowerCap δ p E r π hπ k s α) =
      c1PowerCap δ (U.ι ≫ p) ((Scheme.Modules.pullback U.ι).obj E) r
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU k s
        (totalSpaceOpenPullback δ p E r π hπ U hπU k α) := by
  induction s with
  | zero =>
      rw [c1PowerCap_zero, c1PowerCap_zero]
      exact totalSpaceOpenPullback_reindex δ p E r π hπ U hπU
        (sub_zero k).symm α
  | succ s ih =>
      rw [c1PowerCap_succ, c1PowerCap_succ]
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
      have htransport := totalSpaceOpenPullback_reindex δ p E r π hπ U hπU
        (c1PowerCap_succ_grade k s)
        (firstChernClassCap δ p E r π hπ (k - (s : ℤ))
          (c1PowerCap δ p E r π hπ k s α))
      change totalSpaceOpenPullback δ p E r π hπ U hπU
        (k - ((s + 1 : ℕ) : ℤ))
        ((reindex δ p E r π hπ (c1PowerCap_succ_grade k s))
          (firstChernClassCap δ p E r π hπ (k - (s : ℤ))
            (c1PowerCap δ p E r π hπ k s α))) = _
      rw [htransport]
      rw [totalSpaceOpenPullback_firstChernClassCap δ p E r π hπ U hπU hcompat]
      rw [ih]
      rfl

/-- Projective-bundle flat pullback commutes with restriction to any open of its base,
on the actual inverse-image open of the total space. The proof descends the cycle-level
comparison through the quotient maps defining the two Chow pullbacks. -/
theorem totalSpaceOpenPullback_flatPullback
    {S X P : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] (E : X.Modules) (q : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank (q + 1) E]
    (π : P ⟶ X) (hπ : Scheme.ProjectiveBundle.Representation π E)
    (U : X.Opens)
    (hπU : Scheme.ProjectiveBundle.Representation (π.resLE U (π ⁻¹ᵁ U) le_rfl)
      ((Scheme.Modules.pullback U.ι).obj E)) (k : ℤ)
    (α : @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance k) :
    totalSpaceOpenPullback δ p E (q + 1) π hπ U hπU (k + (q : ℤ))
        (flatPullback δ p E q π hπ k α) =
      flatPullback δ (U.ι ≫ p) ((Scheme.Modules.pullback U.ι).obj E) q
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU k
        (Localization.openPullback p δ U k α) := by
  letI : LocallyOfFiniteType (π ≫ p) := locallyOfFiniteTypeComp hπ p (q + 1)
  letI : LocallyOfFiniteType (π.resLE U (π ⁻¹ᵁ U) le_rfl ≫ (U.ι ≫ p)) :=
    locallyOfFiniteTypeComp hπU (U.ι ≫ p) (q + 1)
  letI : Flat π := flat hπ q
  letI : Scheme.Hom.RelativeDimension π q := relativeDimension hπ q
  letI : Flat (π.resLE U (π ⁻¹ᵁ U) le_rfl) := flat hπU q
  letI : Scheme.Hom.RelativeDimension (π.resLE U (π ⁻¹ᵁ U) le_rfl) q :=
    relativeDimension hπU q
  have hstruct : (π ⁻¹ᵁ U).ι ≫ (π ≫ p) =
      π.resLE U (π ⁻¹ᵁ U) le_rfl ≫ (U.ι ≫ p) := by
    simp only [← Category.assoc, Scheme.Hom.resLE_comp_ι]
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective α
  change totalSpaceOpenPullback δ p E (q + 1) π hπ U hπU (k + (q : ℤ))
      (flatPullback δ p E q π hπ k
        (@chowClass X (LocallyOfFiniteType.isLocallyNoetherian p)
          (p.relativeDimensionFunction δ) inferInstance k α)) =
    flatPullback δ (U.ι ≫ p) ((Scheme.Modules.pullback U.ι).obj E) q
      (π.resLE U (π ⁻¹ᵁ U) le_rfl) hπU k
      (Localization.openPullback p δ U k
        (@chowClass X (LocallyOfFiniteType.isLocallyNoetherian p)
          (p.relativeDimensionFunction δ) inferInstance k α))
  rw [flatPullback_chowClass, totalSpaceOpenPullback_chowClass,
    totalSpaceOpenReindex_chowClass, Localization.openPullback_chowClass,
    flatPullback_chowClass]
  apply congrArg (@chowClass (π ⁻¹ᵁ U).toScheme
    (LocallyOfFiniteType.isLocallyNoetherian (π.resLE U (π ⁻¹ᵁ U) le_rfl ≫ (U.ι ≫ p)))
    ((π.resLE U (π ⁻¹ᵁ U) le_rfl ≫ (U.ι ≫ p)).relativeDimensionFunction δ)
    inferInstance (k + (q : ℤ)))
  have hcycle := @CycleGroup.Localization.openPullback_flatPullback S inferInstance δ
    inferInstance (Over.mk (π ≫ p)) (Over.mk p)
    (inferInstanceAs (LocallyOfFiniteType (π ≫ p)))
    (inferInstanceAs (LocallyOfFiniteType p)) (Over.homMk π rfl) q
    (inferInstanceAs (Flat π)) (inferInstanceAs (Scheme.Hom.RelativeDimension π q)) U k α
  exact (congrArg
    (CycleGroup.Localization.structuralReindex δ _ _ hstruct (k + (q : ℤ))) hcycle).trans
      (CycleGroup.Localization.structuralReindex_flatPullback δ _ _ hstruct (U.ι ≫ p)
        (π.resLE U (π ⁻¹ᵁ U) le_rfl) hstruct.symm q k
        (CycleGroup.Localization.openPullback p δ U k α))

end AlgebraicGeometry.ChowGroup.ProjectiveBundle.Formula
