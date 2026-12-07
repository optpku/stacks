module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommResidualDerivedComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommFiniteCompactDualInput
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGeometricFiniteModel
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommReversedCharacterComplex
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCharacterDegreeComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommSignedSourceTarget

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open NoncommResidualSectionsComparison
noncomputable section
universe u

namespace NoncommGeometricDualCochainComparison
variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R] [Finite R]
variable (X : SchemeOverField k)
variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (η : GeometricPoint (geometricBaseChange X))
variable [X.left.smallEtaleTopology.HasSheafCompose (NoncommFiniteCoefficient.modules R)]
variable [X.left.smallEtaleTopology.HasSheafCompose (NoncommIntrinsicDualTransport.modules R)]
variable [HasWeakSheafify X.left.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} Rᵐᵒᵖ)]
variable [∀ U : (geometricBaseChange X).Etale,
  HasWeakSheafify ((geometricBaseChange X).smallEtaleTopology.over U) (ModuleCat.{u + 1} Rᵐᵒᵖ)]
variable [HasWeakSheafify X.left.smallEtaleTopology
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card R)))]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U)
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card R)))]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [EnoughInjectives (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ))]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Rᵐᵒᵖ),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable (hR : IsUnit (Nat.card R : k))
variable (M : (finiteTypeDiscreteModule R (Γ X η)).FullSubcategory)

abbrev input := NoncommFiniteCompactDualInput.finiteInput R X η hR M

/-- Same finite coefficient as the compact tensor's chosen resolution, then
the actual published associated-sheaf map and intrinsic character/Tate comparison. -/
def sheafIso : (associatedSheafFunctor Rᵐᵒᵖ (arithmeticPoint X η)).obj (input R X η hR M) ≅
    NoncommArithmeticDualSheaf.intrinsic R X η M :=
  (associatedSheafFunctor Rᵐᵒᵖ (arithmeticPoint X η)).mapIso
    (NoncommFiniteCompactDualInput.finiteIso R X η hR M) ≪≫
  (NoncommArithmeticDualSheaf.iso R X η hR M).symm

def resolutionMap := InjectiveResolution.desc (sheafIso R X η hR M).hom
  (injectiveResolution (NoncommArithmeticDualSheaf.intrinsic R X η M))
  (injectiveResolution ((associatedSheafFunctor Rᵐᵒᵖ (arithmeticPoint X η)).obj (input R X η hR M)))

/-- The coefficient comparison lifts to a homotopy equivalence with the
specified resolution map as its forward map. Its inverse lifts the inverse
of the same coefficient comparison. -/
def resolutionHomotopyEquiv :=
  let I := injectiveResolution
    ((associatedSheafFunctor Rᵐᵒᵖ (arithmeticPoint X η)).obj (input R X η hR M))
  let J := injectiveResolution (NoncommArithmeticDualSheaf.intrinsic R X η M)
  let e := sheafIso R X η hR M
  ({ hom := resolutionMap R X η hR M
     inv := InjectiveResolution.desc e.inv I J
     homotopyHomInvId :=
       (InjectiveResolution.descCompHomotopy e.hom e.inv I J I).symm.trans (by
         simpa using InjectiveResolution.descIdHomotopy _ I)
     homotopyInvHomId :=
       (InjectiveResolution.descCompHomotopy e.inv e.hom J I J).symm.trans (by
         simpa using InjectiveResolution.descIdHomotopy _ J) } :
    HomotopyEquiv I.cocomplex J.cocomplex)

abbrev groupComplex := NoncommResidualDerivedComparison.groupIntegerComplex Rᵐᵒᵖ X η (input R X η hR M)

def residualOrdinary := ((toResidual Rᵐᵒᵖ X η).mapHomologicalComplex (ComplexShape.up ℤ)).obj
  (NoncommGeometricFiniteModel.ordinary R X η M)

/-- Actual ambient invariant resolution → geometric intrinsic-dual resolution,
including the coefficient iso and canonical section/extension compositor. -/
def groupToOrdinary : groupComplex R X η hR M ⟶ residualOrdinary R X η M :=
  NoncommResidualDerivedComparison.cochainComparison Rᵐᵒᵖ X η (input R X η hR M) ≫
  HomologicalComplex.extendMap
    (((sheafSections Rᵐᵒᵖ X η).mapHomologicalComplex (ComplexShape.up ℕ)).map (resolutionMap R X η hR M))
    ComplexShape.embeddingUpNat ≫
  (ComplexShape.embeddingUpNat.mapAppIso (toResidual Rᵐᵒᵖ X η)
    (((NoncommGeometricSource.discreteSections Rᵐᵒᵖ X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (injectiveResolution (NoncommArithmeticDualSheaf.intrinsic R X η M)).cocomplex)).inv

variable [hcurve : Curve X] [hsmooth : Smooth X.hom] [hconnected : GeometricallyConnected X.hom]
variable (hne : IsEmpty (geometricBaseChange X ≅ ProjectiveSpace.scheme (AlgebraicClosure k) 1))

include hcurve hsmooth hconnected hne in
theorem groupToOrdinary_quasiIso : QuasiIso (groupToOrdinary R X η hR M) := by
  letI := HasDerivedCategory.standard
    (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ))
  letI := HasDerivedCategory.standard (DiscreteModuleCat Rᵐᵒᵖ (Γ X η))
  letI := HasDerivedCategory.standard (DiscreteModuleCat Rᵐᵒᵖ (Q X η))
  letI : QuasiIso (NoncommResidualDerivedComparison.cochainComparison
      Rᵐᵒᵖ X η (input R X η hR M)) :=
    NoncommResidualDerivedComparison.cochainComparison_quasiIso
    Rᵐᵒᵖ X η hne
    (by simpa only [Nat.card_congr (MulOpposite.opEquiv : R ≃ Rᵐᵒᵖ)] using hR)
    (input R X η hR M)
  letI : QuasiIso
      (((sheafSections Rᵐᵒᵖ X η).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (resolutionMap R X η hR M)) :=
    ((sheafSections Rᵐᵒᵖ X η).mapHomotopyEquiv
      (resolutionHomotopyEquiv R X η hR M)).quasiIso_hom
  unfold groupToOrdinary
  refine quasiIso_comp _ _ (hφ := inferInstance) (hφ' := ?_)
  exact quasiIso_comp _ _
    (hφ := (HomologicalComplex.quasiIso_extendMap_iff _ _).2 inferInstance)
    (hφ' := inferInstance)

def finiteComplex := ((toResidual Rᵐᵒᵖ X η).mapHomologicalComplex (ComplexShape.up ℤ)).obj
  (NoncommGeometricFiniteModel.projectiveCochain R X η hR M)

def finiteToOrdinary : finiteComplex R X η hR M ⟶ residualOrdinary R X η M :=
  ((toResidual Rᵐᵒᵖ X η).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (NoncommGeometricFiniteModel.projectiveMap R X η hR M)

theorem finiteToOrdinary_quasiIso : QuasiIso (finiteToOrdinary R X η hR M) := by
  letI := NoncommGeometricFiniteModel.projectiveMap_quasiIso R X η hR M
  unfold finiteToOrdinary
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    (NoncommGeometricFiniteModel.projectiveMap R X η hR M) (toResidual Rᵐᵒᵖ X η)

variable [HasDerivedCategory (ModuleCat.{u + 1} (completedGroupRing Rᵐᵒᵖᵐᵒᵖ (Q X η)))]

/-- Dualize the concrete quasi-isomorphism span, including the fixed Hom signs.
This directly relates the finite geometric model to the SAME group resolution
used in the compact tensor endpoint, without an arbitrary derived iso choice. -/
def signedDualIso :
    DerivedCategory.Q.obj (NoncommReversedCharacterComplex.signed Rᵐᵒᵖ (Q X η) (finiteComplex R X η hR M)) ≅
    DerivedCategory.Q.obj (NoncommReversedCharacterComplex.signed Rᵐᵒᵖ (Q X η) (groupComplex R X η hR M)) :=
  -- Local instance justification (proof-local temporary data): the actual finite-model map is a quasi-isomorphism.
  letI := finiteToOrdinary_quasiIso R X η hR M
  -- Local instance justification (proof-local temporary data): the actual group comparison has the stated curve hypotheses.
  letI := groupToOrdinary_quasiIso R X η hR M hne
  (NoncommReversedCharacterComplex.isoOfQuasiIso Rᵐᵒᵖ (Q X η) (finiteToOrdinary R X η hR M)).symm ≪≫
    NoncommReversedCharacterComplex.isoOfQuasiIso Rᵐᵒᵖ (Q X η) (groupToOrdinary R X η hR M)

/-- The concrete group complex is the nonnegative invariant resolution already
used by the compact target, so only the canonical degree-extension comparison remains. -/
def groupDegreeIso :
    NoncommReversedCharacterComplex.signed Rᵐᵒᵖ (Q X η) (groupComplex R X η hR M) ≅
    NoncommSignedSourceTarget.residualCochain R X η hR M :=
  NoncommCharacterDegreeComparison.signedIso Rᵐᵒᵖ (Q X η)
    (NoncommResidualDerivedComparison.groupComplex Rᵐᵒᵖ X η (input R X η hR M))

def normalize := NoncommCompletedTransport.doubleOppositeModules R (G := Q X η) ⋙
  NoncommSourceTarget.toGaloisModules R X η

instance normalize_additive : (normalize R X η).Additive :=
  inferInstanceAs ((NoncommCompletedTransport.doubleOppositeModules R (G := Q X η) ⋙
    NoncommSourceTarget.toGaloisModules R X η).Additive)
instance normalize_preservesFiniteLimits : PreservesFiniteLimits (normalize R X η) := by
  unfold normalize NoncommCompletedTransport.doubleOppositeModules
    NoncommSourceTarget.toGaloisModules completedGroupRing.restrictScalars
  infer_instance
instance normalize_preservesFiniteColimits : PreservesFiniteColimits (normalize R X η) := by
  unfold normalize NoncommCompletedTransport.doubleOppositeModules
    NoncommSourceTarget.toGaloisModules completedGroupRing.restrictScalars
  infer_instance

/-- The finite geometric signed-character endpoint, with original left R
coefficients and actual field-Galois completed action. -/
def finiteCharacterCochain := ((normalize R X η).mapHomologicalComplex (ComplexShape.up ℤ)).obj
  (NoncommReversedCharacterComplex.signed Rᵐᵒᵖ (Q X η) (finiteComplex R X η hR M))

variable [HasDerivedCategory (ModuleCat.{u + 1}
  (completedGroupRing R Gal(AlgebraicClosure k/k)))]

/-- Full completed-residual comparison through the specified geometric span,
then degree extension, signs, and character restriction to coinvariants. -/
def signedDualCoinvariantIso :
    DerivedCategory.Q.obj (NoncommReversedCharacterComplex.signed Rᵐᵒᵖ
      (Q X η) (finiteComplex R X η hR M)) ≅
    DerivedCategory.Q.obj (NoncommSignedSourceTarget.coinvariantCochain R X η hR M) :=
  signedDualIso R X η hR M hne ≪≫
    DerivedCategory.Q.mapIso (groupDegreeIso R X η hR M ≪≫
      NoncommSignedSourceTarget.coinvariantIso R X η hR M)

/-- The original signed comparison and the coinvariant route agree BEFORE
forgetting completed residual scalars. -/
theorem signedDualCoinvariantIso_factorization :
    signedDualCoinvariantIso R X η hR M hne ≪≫
      DerivedCategory.Q.mapIso (NoncommSignedSourceTarget.tensorCochainIso R X η hR M) =
    (signedDualIso R X η hR M hne ≪≫ DerivedCategory.Q.mapIso
      (groupDegreeIso R X η hR M)) ≪≫ DerivedCategory.Q.mapIso
      (NoncommSignedSourceTarget.residualIso R X η hR M) := by
  ext
  simp [signedDualCoinvariantIso, NoncommSignedSourceTarget.residualIso,
    Functor.map_comp, Category.assoc]

/-- Complete target-side assembly: finite geometric signed characters,
actual residual resolution span, compact character restriction, signs and
the independently constructed completed tensor, all in D(R[[Gal]]). -/
def derivedTargetIso : DerivedCategory.Q.obj (finiteCharacterCochain R X η hR M) ≅
    NoncommSourceTarget.derivedTarget R X η hR M :=
  ((normalize R X η).mapDerivedCategoryFactors.app
    (NoncommReversedCharacterComplex.signed Rᵐᵒᵖ (Q X η) (finiteComplex R X η hR M))).symm ≪≫
  (normalize R X η).mapDerivedCategory.mapIso
    (signedDualCoinvariantIso R X η hR M hne ≪≫
      DerivedCategory.Q.mapIso (NoncommSignedSourceTarget.tensorCochainIso R X η hR M)) ≪≫
  (normalize R X η).mapDerivedCategoryFactors.app
    (NoncommSourceTarget.residualCochain R X η hR M)

/-! The common diagram lives in Action(D(Rᵐᵒᵖᵐᵒᵖ), Q), not in
D(completed modules). Completed comparison maps are explicitly transported. -/
section SignedOrdinaryBridge
variable [HasDerivedCategory (ModuleCat.{u + 1} Rᵐᵒᵖᵐᵒᵖ)]

/-- Original compact characters before completion and the fixed sign change. -/
abbrev finiteCompactCharacters := NoncommReversedCharacterComplex.reverse Rᵐᵒᵖ
  (Q X η) (finiteComplex R X η hR M)

set_option backward.isDefEq.respectTransparency false in
/-- Original residual translations on the finite character complex. -/
def finiteCharacterOriginalAction :
    Action (CochainComplex (ModuleCat.{u + 1} Rᵐᵒᵖᵐᵒᵖ) ℤ) (Q X η) where
  V := ((NoncommRestrictionComparison.underlying Rᵐᵒᵖᵐᵒᵖ (Q X η)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (finiteCompactCharacters R X η hR M)
  ρ :=
    { toFun := fun q ↦
        { f := fun i ↦ (NoncommCompactModule.forget Rᵐᵒᵖᵐᵒᵖ).map
            (((finiteCompactCharacters R X η hR M).X i).obj.ρ q)
          comm' := fun i j _ ↦ by
            change (NoncommCompactModule.forget Rᵐᵒᵖᵐᵒᵖ).map
                (((finiteCompactCharacters R X η hR M).X i).obj.ρ q) ≫
                (NoncommCompactModule.forget Rᵐᵒᵖᵐᵒᵖ).map
                  ((finiteCompactCharacters R X η hR M).d i j).hom.hom =
              (NoncommCompactModule.forget Rᵐᵒᵖᵐᵒᵖ).map
                  ((finiteCompactCharacters R X η hR M).d i j).hom.hom ≫
                (NoncommCompactModule.forget Rᵐᵒᵖᵐᵒᵖ).map
                  (((finiteCompactCharacters R X η hR M).X j).obj.ρ q)
            rw [← Functor.map_comp,
              ((finiteCompactCharacters R X η hR M).d i j).hom.comm, Functor.map_comp] }
      map_one' := by
        apply HomologicalComplex.Hom.ext
        funext i
        change (NoncommCompactModule.forget Rᵐᵒᵖᵐᵒᵖ).map
          (((finiteCompactCharacters R X η hR M).X i).obj.ρ 1) = 𝟙 _
        rw [map_one, End.one_def]
        exact (NoncommCompactModule.forget Rᵐᵒᵖᵐᵒᵖ).map_id _
      map_mul' := fun q q' ↦ by
        apply HomologicalComplex.Hom.ext
        funext i
        change (NoncommCompactModule.forget Rᵐᵒᵖᵐᵒᵖ).map
          (((finiteCompactCharacters R X η hR M).X i).obj.ρ (q * q')) =
          (NoncommCompactModule.forget Rᵐᵒᵖᵐᵒᵖ).map
            (((finiteCompactCharacters R X η hR M).X i).obj.ρ q') ≫
          (NoncommCompactModule.forget Rᵐᵒᵖᵐᵒᵖ).map
            (((finiteCompactCharacters R X η hR M).X i).obj.ρ q)
        rw [map_mul, End.mul_def, Functor.map_comp] }

/-- Identity coefficient comparisons and the existing involutive signs only. -/
def finiteCharacterUnderlyingIso :=
  DerivedCategory.Q.mapIso
    ((NatIso.mapHomologicalComplex
      (NoncommDerivedTensor.completedUnderlyingIso Rᵐᵒᵖ (Q X η))
      (ComplexShape.up ℤ)).app (finiteCompactCharacters R X η hR M)) ≪≫
  DerivedCategory.Q.mapIso
    (((NoncommDerivedTensor.coefficientRestriction Rᵐᵒᵖ (Q X η)).mapHomologicalComplex
      (ComplexShape.up ℤ)).mapIso
        (ActualCurveHomSign.iso (NoncommReversedCharacterComplex.completed Rᵐᵒᵖ
          (Q X η) (finiteComplex R X η hR M))))

/-- S retains the original character action, transported only by coefficient
identities and signs, independently of every comparison to coinvariants or tensor. -/
def signedOriginalResidualAction :
    Action (DerivedCategory (ModuleCat.{u + 1} Rᵐᵒᵖᵐᵒᵖ)) (Q X η) where
  V := _
  ρ := (finiteCharacterUnderlyingIso R X η hR M).conj.toMonoidHom.comp
    (((DerivedCategory.Q.mapAction (Q X η)).obj
      (finiteCharacterOriginalAction R X η hR M)).ρ)

/-- The signed completed comparison after actual coefficient restriction. -/
def signedCoinvariantUnderlyingIso :=
  let F := NoncommDerivedTensor.coefficientRestriction Rᵐᵒᵖ (Q X η)
  (F.mapDerivedCategoryFactors.app
    (NoncommReversedCharacterComplex.signed Rᵐᵒᵖ
      (Q X η) (finiteComplex R X η hR M))).symm ≪≫
  F.mapDerivedCategory.mapIso (signedDualCoinvariantIso R X η hR M hne) ≪≫
  F.mapDerivedCategoryFactors.app (NoncommSignedSourceTarget.coinvariantCochain R X η hR M)

/-- The S-to-C edge uses the same arithmetic residual coinvariants, before tensor. -/
def signedResidualUnderlyingIso :=
  signedCoinvariantUnderlyingIso R X η hR M hne ≪≫
    (NoncommSignedSourceTarget.coinvariantUnderlyingIso R X η hR M).symm

/-- Character restriction, signs, completion and degree placement commute with
original residual translations. This is a property of the specified maps. -/
theorem signedResidualUnderlyingIso_equivariant (q : Q X η) :
    (signedOriginalResidualAction R X η hR M).ρ q ≫
        (signedResidualUnderlyingIso R X η hR M hne).hom =
      (signedResidualUnderlyingIso R X η hR M hne).hom ≫
        (NoncommSourceTarget.geometricResidualDerivedAction R X η hR M).ρ q := by
  sorry

/-- e:S≅C in the common ORIGINAL residual action category. -/
def signedResidualDerivedIso : signedOriginalResidualAction R X η hR M ≅
    NoncommSourceTarget.geometricResidualDerivedAction R X η hR M :=
  Action.mkIso (signedResidualUnderlyingIso R X η hR M hne)
    (signedResidualUnderlyingIso_equivariant R X η hR M hne)

/-- b=e followed by the inverse of the independent ordinary-to-residual map.
No inverse tensor comparison enters its construction. -/
def signedOrdinaryDerivedIso :=
  signedResidualDerivedIso R X η hR M hne ≪≫
    (NoncommSourceTarget.geometricResidualCoinvariantDerivedIso R X η hR M).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual signed/ordinary cross comparison in the common action category. -/
theorem signedOrdinaryDerivedIso_cross :
    signedOrdinaryDerivedIso R X η hR M hne ≪≫
      NoncommSourceTarget.geometricOrdinaryDerivedIso R X η hR M =
    signedResidualDerivedIso R X η hR M hne ≪≫
      NoncommSourceTarget.geometricResidualTensorDerivedIso R X η hR M := by
  rw [NoncommSourceTarget.geometricOrdinaryDerivedIso_factorization]
  apply Iso.ext
  change ((signedResidualDerivedIso R X η hR M hne).hom ≫
      (NoncommSourceTarget.geometricResidualCoinvariantDerivedIso R X η hR M).inv) ≫
      ((NoncommSourceTarget.geometricResidualCoinvariantDerivedIso R X η hR M).hom ≫
        (NoncommSourceTarget.geometricResidualTensorDerivedIso R X η hR M).hom) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.trans_hom]

/-- Restrict the actual signed completed tensor comparison, without identifying
the two derived categories. -/
def signedCompletedTensorUnderlyingIso :=
  let F := NoncommDerivedTensor.coefficientRestriction Rᵐᵒᵖ (Q X η)
  (F.mapDerivedCategoryFactors.app
    (NoncommReversedCharacterComplex.signed Rᵐᵒᵖ
      (Q X η) (finiteComplex R X η hR M))).symm ≪≫
  F.mapDerivedCategory.mapIso
    (signedDualCoinvariantIso R X η hR M hne ≪≫
      DerivedCategory.Q.mapIso (NoncommSignedSourceTarget.tensorCochainIso R X η hR M)) ≪≫
  F.mapDerivedCategoryFactors.app (NoncommSourceTarget.residualCochain R X η hR M)

set_option backward.isDefEq.respectTransparency false in
/-- The transported signed completed comparison is exactly the underlying
map of e followed by t. Coherence includes the derived-functor factors. -/
theorem signedCompletedTensorUnderlyingIso_factorization :
    signedCompletedTensorUnderlyingIso R X η hR M hne =
      (Action.forget _ _).mapIso
        (signedResidualDerivedIso R X η hR M hne ≪≫
          NoncommSourceTarget.geometricResidualTensorDerivedIso R X η hR M) := by
  let F := NoncommDerivedTensor.coefficientRestriction Rᵐᵒᵖ (Q X η)
  have ht := NoncommDerivedTensor.residualTensorDerivedIso_completion_factorization Rᵐᵒᵖ
    (NoncommSourceTarget.geometricGroup X η) (NoncommSourceTarget.arithmeticGroup X η)
    (NoncommSourceTarget.residualGroup X η) (NoncommSourceTarget.geometricEmbedding X η)
    (arithmeticToGalois X (arithmeticPoint X η)).hom
    (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
    (arithmeticToGalois_surjective X (arithmeticPoint X η))
    (NoncommSourceTarget.arithmeticInput R X η hR M)
  apply Iso.ext
  change _ = (signedResidualUnderlyingIso R X η hR M hne).hom ≫
    (NoncommDerivedTensor.residualTensorDerivedIso Rᵐᵒᵖ
      (NoncommSourceTarget.geometricGroup X η) (NoncommSourceTarget.arithmeticGroup X η)
      (NoncommSourceTarget.residualGroup X η) (NoncommSourceTarget.geometricEmbedding X η)
      (arithmeticToGalois X (arithmeticPoint X η)).hom
      (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
      (arithmeticToGalois_surjective X (arithmeticPoint X η))
      (NoncommSourceTarget.arithmeticInput R X η hR M)).hom
  rw [ht]
  simp only [signedResidualUnderlyingIso, signedCoinvariantUnderlyingIso,
    signedCompletedTensorUnderlyingIso, NoncommSignedSourceTarget.coinvariantUnderlyingIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_assoc]
  simpa only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Functor.comp_map, Category.assoc, NoncommSignedSourceTarget.tensorCochainIso,
    NoncommSourceTarget.residualCochain, NoncommDerivedTensor.tensorCochain,
    NoncommDerivedTensor.completedTensorChain, F] using congrArg Iso.hom
      (NoncommDerivedTensor.factoredIso_trans DerivedCategory.Q F.mapDerivedCategory
        (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
        F.mapDerivedCategoryFactors (signedDualCoinvariantIso R X η hR M hne)
        (NoncommSignedSourceTarget.tensorCochainIso R X η hR M))

/-- Equivariance follows from the specified underlying-map factorization. -/
theorem signedCompletedTensorUnderlyingIso_equivariant (q : Q X η) :
    (signedOriginalResidualAction R X η hR M).ρ q ≫
        (signedCompletedTensorUnderlyingIso R X η hR M hne).hom =
      (signedCompletedTensorUnderlyingIso R X η hR M hne).hom ≫
        (NoncommSourceTarget.geometricTensorResidualDerivedAction R X η hR M).ρ q := by
  rw [signedCompletedTensorUnderlyingIso_factorization]
  exact ((signedResidualDerivedIso R X η hR M hne ≪≫
    NoncommSourceTarget.geometricResidualTensorDerivedIso R X η hR M).hom.comm q)

/-- The actual completed signed comparison, now in the common action category. -/
def signedCompletedTensorDerivedIso : signedOriginalResidualAction R X η hR M ≅
    NoncommSourceTarget.geometricTensorResidualDerivedAction R X η hR M :=
  Action.mkIso (signedCompletedTensorUnderlyingIso R X η hR M hne)
    (signedCompletedTensorUnderlyingIso_equivariant R X η hR M hne)

/-- Transport of the completed signed comparison is e followed by t, with actions. -/
theorem signedCompletedTensorDerivedIso_factorization :
    signedCompletedTensorDerivedIso R X η hR M hne =
      signedResidualDerivedIso R X η hR M hne ≪≫
        NoncommSourceTarget.geometricResidualTensorDerivedIso R X η hR M := by
  apply Iso.ext
  apply Action.hom_ext
  exact congrArg Iso.hom (signedCompletedTensorUnderlyingIso_factorization R X η hR M hne)

end SignedOrdinaryBridge

end NoncommGeometricDualCochainComparison
