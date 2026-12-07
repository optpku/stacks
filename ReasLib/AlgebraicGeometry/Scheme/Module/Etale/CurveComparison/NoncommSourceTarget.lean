module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommArithmeticTate
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompletedTransport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ResidualCompletedTarget
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.GeometricArithmetic

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace NoncommSourceTarget
variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R] [Finite R]
variable (X : SchemeOverField k)
variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (η : GeometricPoint (geometricBaseChange X))
variable (hR : IsUnit (Nat.card R : k))
variable (M : (finiteTypeDiscreteModule R
  (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X η)))).FullSubcategory)

/-- The actual residual fiber group in the common fundamental-group universe. -/
abbrev residualGroup := ActualResidualCompletedTarget.residualGroup X η

/-- The two actual fibre automorphism groups used by the curve comparison. -/
abbrev geometricGroup :=
  Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber η)

abbrev arithmeticGroup :=
  Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X η))

/-- The actual geometric-to-arithmetic map shared by the curve tensor and
signed-character models. Underived constructions only use the map itself. -/
abbrev geometricEmbedding := (geometricToArithmetic X η).hom

/-- The curve specialization supplies the geometric embedding certificate;
no injectivity assumption is imposed on the general underived interfaces. -/
theorem geometricEmbedding_injective : Function.Injective (geometricEmbedding X η) :=
  geometricToArithmetic_injective X η

/-- The finite coefficient fed to the specified continuous-character
resolution.  This is shared by the tensor and signed endpoints. -/
abbrev arithmeticInput := NoncommArithmeticTate.compactInput R X η hR M

/-- The actual arithmetic projective resolution: it is the character dual of
the fixed functorial arithmetic injective resolution. -/
abbrev arithmeticResolution := NoncommDualResolution.chosen Rᵐᵒᵖ
  (arithmeticGroup X η) (arithmeticInput R X η hR M)

/-- Restriction along the actual geometric subgroup embedding.  The generic
underived interfaces remain free of an injectivity hypothesis; this named
functor is the curve instance used by the derived comparison. -/
abbrev geometricRestriction := NoncommResidualCoinvariants.restriction Rᵐᵒᵖᵐᵒᵖ
  (geometricGroup X η) (arithmeticGroup X η) (geometricEmbedding X η)

/-- A canonical independent geometric resolution of the restricted input. -/
abbrev geometricResolution : ProjectiveResolution
    ((geometricRestriction R X η).obj (arithmeticInput R X η hR M)) :=
  NoncommDualResolution.chosen Rᵐᵒᵖ (geometricGroup X η)
    ((geometricRestriction R X η).obj (arithmeticInput R X η hR M))

/-- Restriction keeps the finite quotient layers and their induced exact
sequences.  The statement is a property of the displayed actual functor;
it does not assert that an arbitrary restriction preserves projectives. -/
theorem geometricRestriction_preservesFiniteLimits :
    PreservesFiniteLimits (geometricRestriction R X η) := by
  sorry

theorem geometricRestriction_preservesFiniteColimits :
    PreservesFiniteColimits (geometricRestriction R X η) := by
  sorry

/-- Character duality turns the acyclicity of an arithmetic injective after
restriction to the closed geometric subgroup into acyclicity of its compact
dual.  The map in this statement is the actual `geometricEmbedding`; the
injectivity certificate is supplied explicitly so the finite-quotient
argument cannot be reused for an arbitrary homomorphism. -/
theorem geometricRestriction_dual_acyclic
    (hφ : Function.Injective (geometricEmbedding X η))
    (I : DiscreteModuleCat Rᵐᵒᵖ (arithmeticGroup X η)) [Injective I] (n : ℕ) :
    IsZero (((NoncommRestrictionComparison.coinvariants Rᵐᵒᵖᵐᵒᵖ
      (geometricGroup X η)).leftDerived (n + 1)).obj
      ((geometricRestriction R X η).obj
        (NoncommRepresentationDuality.dual Rᵐᵒᵖ (arithmeticGroup X η) I))) := by
  sorry

/-- Every projective term of the chosen arithmetic resolution is the compact
bidual of an injective discrete representation.  Apply the named restriction
acyclicity statement to that representation and transport along the actual
evaluation isomorphism.  This uses the public projectivity interface and does
not depend on how the chosen injective resolution is implemented. -/
theorem arithmeticResolution_restrictedAcyclic :
    NoncommRestrictionComparison.RestrictedAcyclic Rᵐᵒᵖ
      (geometricGroup X η) (arithmeticGroup X η) (geometricEmbedding X η)
      (arithmeticResolution R X η hR M) := by
  intro i n
  let P := (arithmeticResolution R X η hR M).complex.X i
  let e := NoncommRepresentationDuality.equivalence Rᵐᵒᵖ (arithmeticGroup X η)
  letI : Projective P := (arithmeticResolution R X η hR M).projective i
  letI : Projective (e.inverse.obj P) := (e.symm.map_projective_iff P).2 inferInstance
  letI : Injective (NoncommRepresentationDuality.inverseDiscrete Rᵐᵒᵖ
      (arithmeticGroup X η) P) :=
    inferInstanceAs (Injective (Opposite.unop (e.inverse.obj P)))
  exact (geometricRestriction_dual_acyclic R X η
    (geometricEmbedding_injective X η)
    (NoncommRepresentationDuality.inverseDiscrete Rᵐᵒᵖ
      (arithmeticGroup X η) P) n).of_iso
    (((NoncommRestrictionComparison.coinvariants Rᵐᵒᵖᵐᵒᵖ
      (geometricGroup X η)).leftDerived (n + 1)).mapIso
      ((geometricRestriction R X η).mapIso
        (NoncommRepresentationDuality.compactEvaluationIso Rᵐᵒᵖ
          (arithmeticGroup X η) P)))

/-- The ordinary-G comparison specialized to the actual curve fibre groups.
The independent resolution is the canonical `geometricResolution`; the
arithmetic side is the same chosen resolution used by the tensor endpoint. -/
def ordinaryGComparison
    (J : ProjectiveResolution
      ((geometricRestriction R X η).obj (arithmeticInput R X η hR M))) :=
  letI := geometricRestriction_preservesFiniteLimits R X η
  letI := geometricRestriction_preservesFiniteColimits R X η
  NoncommDerivedTensor.ordinaryGComparison Rᵐᵒᵖ
    (geometricGroup X η) (arithmeticGroup X η) (residualGroup X η)
    (geometricEmbedding X η) (arithmeticToGalois X
      (arithmeticPoint X η)).hom
    (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
    (arithmeticToGalois_surjective X (arithmeticPoint X η))
    (arithmeticInput R X η hR M) J

theorem ordinaryGComparison_quasiIso
    (J : ProjectiveResolution
      ((geometricRestriction R X η).obj (arithmeticInput R X η hR M))) :
    QuasiIso (ordinaryGComparison R X η hR M J) := by
  letI := geometricRestriction_preservesFiniteLimits R X η
  letI := geometricRestriction_preservesFiniteColimits R X η
  exact NoncommDerivedTensor.ordinaryGComparison_quasiIso Rᵐᵒᵖ
    (geometricGroup X η) (arithmeticGroup X η) (residualGroup X η)
    (geometricEmbedding X η) (arithmeticToGalois X
      (arithmeticPoint X η)).hom
    (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
    (arithmeticToGalois_surjective X (arithmeticPoint X η))
    (arithmeticInput R X η hR M) J (arithmeticResolution_restrictedAcyclic
      R X η hR M)

/-- Canonical actual-curve specialization used by all endpoint consumers. -/
def geometricOrdinaryGComparison := ordinaryGComparison R X η hR M
  (geometricResolution R X η hR M)

theorem geometricOrdinaryGComparison_quasiIso :
    QuasiIso (geometricOrdinaryGComparison R X η hR M) :=
  ordinaryGComparison_quasiIso R X η hR M
    (geometricResolution R X η hR M)

/-- The corrected noncommutative compact inverse-Tate tensor cochain over the
independently defined residual quotient group. -/
def residualCochain := NoncommDerivedTensor.tensorCochain Rᵐᵒᵖ
  (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber η))
  (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X η))) (residualGroup X η)
  (geometricEmbedding X η) (arithmeticToGalois X (arithmeticPoint X η)).hom
  (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
  (arithmeticToGalois_surjective X (arithmeticPoint X η))
  (NoncommArithmeticTate.compactInput R X η hR M)

/-- Canonical scalar normalization removes the double opposite on every coefficient. -/
def coefficientNormalizedCochain :=
  ((NoncommCompletedTransport.doubleOppositeModules R (G := residualGroup X η)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (residualCochain R X η hR M)

/-- Residual-group naming transport uses the actual continuous finite-fiber
Galois comparison in both directions. -/
def toGaloisModules := completedGroupRing.restrictScalars R
  (ActualResidualCompletedTarget.residualEquiv X η)
  (ActualResidualCompletedTarget.residualEquiv_continuous X η)
  (ActualResidualCompletedTarget.residualEquiv_inverse_continuous X η)

instance toGaloisModules_additive : (toGaloisModules R X η).Additive :=
  inferInstanceAs ((completedGroupRing.restrictScalars R
    (ActualResidualCompletedTarget.residualEquiv X η)
    (ActualResidualCompletedTarget.residualEquiv_continuous X η)
    (ActualResidualCompletedTarget.residualEquiv_inverse_continuous X η)).Additive)

/-- Full noncommutative group-side target over the original general field. -/
def galoisCochain := ((toGaloisModules R X η).mapHomologicalComplex (ComplexShape.up ℤ)).obj
  (coefficientNormalizedCochain R X η hR M)

/-- The independent ordinary geometric coinvariant chain, in curve degrees. -/
def geometricOrdinaryCochain :=
  (((NoncommRestrictionComparison.coinvariants Rᵐᵒᵖᵐᵒᵖ
    (geometricGroup X η)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (geometricResolution R X η hR M).complex).extend
        CompactRepresentation.curveDegreeEmbedding

/-- The specified bridge reaches the existing residual completed-tensor
endpoint. Only scalars are forgotten; no residual object is replaced. -/
def geometricOrdinaryTensorCochainComparison :
    geometricOrdinaryCochain R X η hR M ⟶
      ((NoncommDerivedTensor.coefficientRestriction Rᵐᵒᵖ (residualGroup X η)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (residualCochain R X η hR M) :=
  letI := geometricRestriction_preservesFiniteLimits R X η
  letI := geometricRestriction_preservesFiniteColimits R X η
  NoncommDerivedTensor.ordinaryTensorCochainComparison Rᵐᵒᵖ
    (geometricGroup X η) (arithmeticGroup X η) (residualGroup X η)
    (geometricEmbedding X η) (arithmeticToGalois X (arithmeticPoint X η)).hom
    (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
    (arithmeticToGalois_surjective X (arithmeticPoint X η))
    (arithmeticInput R X η hR M) (geometricResolution R X η hR M)

theorem geometricOrdinaryTensorCochainComparison_quasiIso :
    QuasiIso (geometricOrdinaryTensorCochainComparison R X η hR M) := by
  letI := geometricRestriction_preservesFiniteLimits R X η
  letI := geometricRestriction_preservesFiniteColimits R X η
  exact NoncommDerivedTensor.ordinaryTensorCochainComparison_quasiIso Rᵐᵒᵖ
    (geometricGroup X η) (arithmeticGroup X η) (residualGroup X η)
    (geometricEmbedding X η) (arithmeticToGalois X (arithmeticPoint X η)).hom
    (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
    (arithmeticToGalois_surjective X (arithmeticPoint X η))
    (arithmeticInput R X η hR M) (geometricResolution R X η hR M)
    (arithmeticResolution_restrictedAcyclic R X η hR M)

section OrdinaryLocalization
variable [HasDerivedCategory (ModuleCat.{u + 1} Rᵐᵒᵖᵐᵒᵖ)]

set_option backward.isDefEq.respectTransparency false in
/-- Invertibility of the actual curve bridge after localization. -/
theorem geometricOrdinaryTensorCochainComparison_isIso :
    IsIso (DerivedCategory.Q.map
      (geometricOrdinaryTensorCochainComparison R X η hR M)) := by
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{u + 1} Rᵐᵒᵖᵐᵒᵖ) _).2
    (geometricOrdinaryTensorCochainComparison_quasiIso R X η hR M)

/-- The actual curve's ordinary-to-tensor comparison WITH the original
residual action. Its definition uses the direct residual coinvariant bridge. -/
def geometricOrdinaryDerivedIso :=
  letI := geometricRestriction_preservesFiniteLimits R X η
  letI := geometricRestriction_preservesFiniteColimits R X η
  NoncommDerivedTensor.ordinaryDerivedIso Rᵐᵒᵖ
    (geometricGroup X η) (arithmeticGroup X η) (residualGroup X η)
    (geometricEmbedding X η) (arithmeticToGalois X (arithmeticPoint X η)).hom
    (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
    (arithmeticToGalois_surjective X (arithmeticPoint X η))
    (arithmeticInput R X η hR M) (geometricResolution R X η hR M)
    (arithmeticResolution_restrictedAcyclic R X η hR M)

set_option backward.isDefEq.respectTransparency false in
/-- D1: invert exactly the displayed geometric comparison after localization. -/
def geometricOrdinaryTensorDerivedIso :
    DerivedCategory.Q.obj (geometricOrdinaryCochain R X η hR M) ≅
    DerivedCategory.Q.obj
      (((NoncommDerivedTensor.coefficientRestriction Rᵐᵒᵖ (residualGroup X η)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (residualCochain R X η hR M)) := by
  exact (Action.forget _ _).mapIso (geometricOrdinaryDerivedIso R X η hR M)

/-- Residual action on the localized independent G-model, transported along
the specified ordinary/residual bridge, rather than chosen on its terms. -/
def geometricOrdinaryResidualAction :=
  letI := geometricRestriction_preservesFiniteLimits R X η
  letI := geometricRestriction_preservesFiniteColimits R X η
  NoncommDerivedTensor.ordinaryResidualAction Rᵐᵒᵖ
    (geometricGroup X η) (arithmeticGroup X η) (residualGroup X η)
    (geometricEmbedding X η) (arithmeticToGalois X (arithmeticPoint X η)).hom
    (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
    (arithmeticToGalois_surjective X (arithmeticPoint X η))
    (arithmeticInput R X η hR M) (geometricResolution R X η hR M)
    (arithmeticResolution_restrictedAcyclic R X η hR M)

/-- Actual-curve specialization of the independent ordinary-to-residual
isomorphism in the category of residual actions. -/
def geometricResidualCoinvariantDerivedIso :=
  letI := geometricRestriction_preservesFiniteLimits R X η
  letI := geometricRestriction_preservesFiniteColimits R X η
  NoncommDerivedTensor.residualCoinvariantDerivedIso Rᵐᵒᵖ
    (geometricGroup X η) (arithmeticGroup X η) (residualGroup X η)
    (geometricEmbedding X η) (arithmeticToGalois X (arithmeticPoint X η)).hom
    (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
    (arithmeticToGalois_surjective X (arithmeticPoint X η))
    (arithmeticInput R X η hR M) (geometricResolution R X η hR M)
    (arithmeticResolution_restrictedAcyclic R X η hR M)

/-- C is the localized original arithmetic residual coinvariant model. -/
def geometricResidualDerivedAction :=
  letI := geometricRestriction_preservesFiniteLimits R X η
  letI := geometricRestriction_preservesFiniteColimits R X η
  NoncommDerivedTensor.residualDerivedAction Rᵐᵒᵖ
    (geometricGroup X η) (arithmeticGroup X η) (residualGroup X η)
    (geometricEmbedding X η) (arithmeticToGalois X (arithmeticPoint X η)).hom
    (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
    (arithmeticToGalois_surjective X (arithmeticPoint X η))
    (arithmeticInput R X η hR M)

/-- T uses the tensor's original residual translations, independently of e and o. -/
def geometricTensorResidualDerivedAction :=
  letI := geometricRestriction_preservesFiniteLimits R X η
  letI := geometricRestriction_preservesFiniteColimits R X η
  NoncommDerivedTensor.tensorResidualDerivedAction Rᵐᵒᵖ
    (geometricGroup X η) (arithmeticGroup X η) (residualGroup X η)
    (geometricEmbedding X η) (arithmeticToGalois X (arithmeticPoint X η)).hom
    (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
    (arithmeticToGalois_surjective X (arithmeticPoint X η))
    (arithmeticInput R X η hR M)

/-- The fixed C-to-T edge, with the independently defined original tensor action. -/
def geometricResidualTensorDerivedIso :=
  letI := geometricRestriction_preservesFiniteLimits R X η
  letI := geometricRestriction_preservesFiniteColimits R X η
  NoncommDerivedTensor.coinvariantIso Rᵐᵒᵖ
    (geometricGroup X η) (arithmeticGroup X η) (residualGroup X η)
    (geometricEmbedding X η) (arithmeticToGalois X (arithmeticPoint X η)).hom
    (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
    (arithmeticToGalois_surjective X (arithmeticPoint X η))
    (arithmeticInput R X η hR M)

/-- The ordinary edge is exactly o followed by t in the original action category. -/
theorem geometricOrdinaryDerivedIso_factorization :
    geometricOrdinaryDerivedIso R X η hR M =
      geometricResidualCoinvariantDerivedIso R X η hR M ≪≫
        geometricResidualTensorDerivedIso R X η hR M := rfl

end OrdinaryLocalization

variable [HasDerivedCategory (ModuleCat.{u + 1}
  (completedGroupRing R Gal(AlgebraicClosure k/k)))]

/-- The target object of the approved general-field 03VM signature. The
geometric source and the map to this object must still be assembled explicitly. -/
def derivedTarget := DerivedCategory.Q.obj (galoisCochain R X η hR M)

end NoncommSourceTarget
