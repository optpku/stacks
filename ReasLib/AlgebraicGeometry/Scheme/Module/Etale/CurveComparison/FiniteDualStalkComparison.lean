module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.IntrinsicDualStalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CharacterRootsCoefficient

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace ActualFiniteDualComparison
variable {k : Type u} [Field k]
variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
variable (X : SchemeOverField k) [ConnectedSpace (geometricBaseChange X)]
variable (ηbar : GeometricPoint (geometricBaseChange X))

abbrev geometricCurve : SchemeOverField (AlgebraicClosure k) :=
  Over.mk (FieldExtension.toBase k (AlgebraicClosure k) X.hom)

instance geometricCurve_connected : ConnectedSpace (geometricCurve X).left :=
  inferInstanceAs (ConnectedSpace (geometricBaseChange X))

variable [(geometricBaseChange X).smallEtaleTopology.HasSheafCompose (ActualFiniteCoefficient.modules Λ)]
variable [HasWeakSheafify (geometricBaseChange X).smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : (geometricBaseChange X).Etale,
    HasWeakSheafify ((geometricBaseChange X).smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify (geometricBaseChange X).smallEtaleTopology
    (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]
variable [∀ U : (geometricBaseChange X).Etale,
    HasWeakSheafify ((geometricBaseChange X).smallEtaleTopology.over U)
      (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]
variable [HasSheafify (geometricBaseChange X).smallEtaleTopology AddCommGrpCat.{u + 1}]
variable (hΛ : IsUnit (Nat.card Λ : k))
variable (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))).FullSubcategory)

abbrev sourceSheaf := (associatedSheafFunctor Λ ηbar).obj M

instance sourceSheaf_finite : Sheaf.IsFiniteTypeLocallyConstantModule (sourceSheaf Λ X ηbar M) :=
  ((finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules Λ ηbar).inverse.obj M).property

abbrev dualSheaf := ActualFiniteCoefficient.dual Λ (geometricBaseChange X) (sourceSheaf Λ X ηbar M)

/-- Evaluate the intrinsic dual stalk, use the published source stalk counit,
then convert the resulting root-valued function into its rational character. -/
def stalkToCharacter :
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) ηbar).obj
      (dualSheaf Λ X ηbar M) →+ CharacterModule M.obj.obj.V where
  toFun α := ActualCharacterRoots.rootsToCharacter Λ hΛ M.obj.obj.V
    ((ActualIntrinsicDualStalk.map (geometricCurve X) ηbar Λ (sourceSheaf Λ X ηbar M) α).comp
      (ModuleSheafInverse.counitLinearEquiv ηbar Λ M).symm.toAddEquiv.toAddMonoidHom)
  map_zero' := sorry
  map_add' := sorry

/-- Transport root-valued homomorphisms through the specified source counit.
The inverse is precomposition with the forward counit, not a chosen preimage. -/
def rootHomCounitEquiv :
    ((StalkRepresentation.stalk Λ ηbar).obj (sourceSheaf Λ X ηbar M) →+
      ActualCharacterRoots.RootValues (k := k) Λ) ≃+
    (M.obj.obj.V →+ ActualCharacterRoots.RootValues (k := k) Λ) where
  toFun f := f.comp (ModuleSheafInverse.counitLinearEquiv ηbar Λ M).symm.toAddEquiv.toAddMonoidHom
  invFun f := f.comp (ModuleSheafInverse.counitLinearEquiv ηbar Λ M).toAddEquiv.toAddMonoidHom
  left_inv f := by
    apply AddMonoidHom.ext
    intro x
    exact congrArg f ((ModuleSheafInverse.counitLinearEquiv ηbar Λ M).symm_apply_apply x)
  right_inv f := by
    apply AddMonoidHom.ext
    intro x
    exact congrArg f ((ModuleSheafInverse.counitLinearEquiv ηbar Λ M).apply_symm_apply x)
  map_add' f g := by
    ext x
    rfl

def stalkCharacterEquiv
    (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
    (X : SchemeOverField k) [ConnectedSpace (geometricBaseChange X)]
    (ηbar : GeometricPoint (geometricBaseChange X))
    [(geometricBaseChange X).smallEtaleTopology.HasSheafCompose (ActualFiniteCoefficient.modules Λ)]
    [HasWeakSheafify (geometricBaseChange X).smallEtaleTopology (ModuleCat.{u + 1} Λ)]
    [∀ U : (geometricBaseChange X).Etale,
      HasWeakSheafify ((geometricBaseChange X).smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
    [HasWeakSheafify (geometricBaseChange X).smallEtaleTopology
      (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]
    [∀ U : (geometricBaseChange X).Etale,
      HasWeakSheafify ((geometricBaseChange X).smallEtaleTopology.over U)
        (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card Λ)))]
    [HasSheafify (geometricBaseChange X).smallEtaleTopology AddCommGrpCat.{u + 1}]
    (hΛ : IsUnit (Nat.card Λ : k))
    (M : (finiteTypeDiscreteModule Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))).FullSubcategory) :
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) ηbar).obj
      (dualSheaf Λ X ηbar M) ≃+ CharacterModule M.obj.obj.V :=
  ((ActualIntrinsicDualStalk.equiv (geometricCurve X) ηbar Λ
    (by simpa using hΛ.map (algebraMap k (AlgebraicClosure k))) (sourceSheaf Λ X ηbar M)
    (hF := sourceSheaf_finite Λ X ηbar M)).trans
      (rootHomCounitEquiv Λ X ηbar M)).trans
        (ActualCharacterRoots.coefficientEquiv Λ hΛ M.obj.obj.V).symm

/-- The reverse composite uses explicit character exponents, precomposition
with the forward source counit, and the native finite-chart Hom inverse.
Each constituent equivalence above already supplies that inverse as data. -/
def characterToStalk (χ : CharacterModule M.obj.obj.V) :
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) ηbar).obj
      (dualSheaf Λ X ηbar M) :=
  (stalkCharacterEquiv Λ X ηbar hΛ M).symm χ

@[simp]
theorem stalkCharacterEquiv_apply
    (α : (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) ηbar).obj
      (dualSheaf Λ X ηbar M)) :
    stalkCharacterEquiv Λ X ηbar hΛ M α = stalkToCharacter Λ X ηbar hΛ M α := rfl

@[simp]
theorem stalkCharacterEquiv_symm_apply (χ : CharacterModule M.obj.obj.V) :
    (stalkCharacterEquiv Λ X ηbar hΛ M).symm χ = characterToStalk Λ X ηbar hΛ M χ := rfl

/-- This is bijectivity of the actual germ/evaluation/counit map. -/
theorem stalkToCharacter_bijective : Function.Bijective (stalkToCharacter Λ X ηbar hΛ M) :=
  (stalkCharacterEquiv Λ X ηbar hΛ M).bijective

@[simp]
theorem stalkToCharacter_characterToStalk (χ : CharacterModule M.obj.obj.V) :
    stalkToCharacter Λ X ηbar hΛ M (characterToStalk Λ X ηbar hΛ M χ) = χ := by
  rw [← stalkCharacterEquiv_apply]
  exact (stalkCharacterEquiv Λ X ηbar hΛ M).apply_symm_apply χ

@[simp]
theorem characterToStalk_stalkToCharacter
    (α : (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) ηbar).obj
      (dualSheaf Λ X ηbar M)) :
    characterToStalk Λ X ηbar hΛ M (stalkToCharacter Λ X ηbar hΛ M α) = α := by
  rw [← stalkCharacterEquiv_apply]
  exact (stalkCharacterEquiv Λ X ηbar hΛ M).symm_apply_apply α

/-- The comparison respects the original Lambda scalar action, represented
on the intrinsic dual by precomposition and on characters by evaluation. -/
theorem stalkToCharacter_scalar (a : Λ)
    (α : (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) ηbar).obj
      (dualSheaf Λ X ηbar M)) :
    stalkToCharacter Λ X ηbar hΛ M
      ((StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card Λ)) ηbar).map
        (ActualFiniteCoefficient.dualScalarEnd Λ (geometricBaseChange X)
          (sourceSheaf Λ X ηbar M) a) α) =
      a • stalkToCharacter Λ X ηbar hΛ M α := sorry

end ActualFiniteDualComparison
