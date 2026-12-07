module
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.Equivalence
public import Mathlib.Algebra.Ring.ULift
@[expose] public section
open CategoryTheory AlgebraicGeometry
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme
variable {X : Scheme.{u}} (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [ConnectedSpace X]
def associatedSheafFunctor (xbar : GeometricPoint X) :
    (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  (finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules Λ xbar).inverse ⋙ (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).ι
def associatedSheaf (xbar : GeometricPoint X) (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory) : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) := (associatedSheafFunctor Λ xbar).obj M
theorem associatedSheaf_obj (xbar : GeometricPoint X) (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory) : associatedSheaf Λ xbar M = ((finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules Λ xbar).inverse.obj M).obj := sorry
theorem associatedSheaf_spec (xbar : GeometricPoint X) (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory) : Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ (associatedSheaf Λ xbar M) := sorry
end AlgebraicGeometry.Scheme
end

noncomputable section
namespace AlgebraicGeometry.Scheme
open CategoryTheory.Action.ModuleCat

variable {X : Scheme.{u}} [ConnectedSpace X] (Λ : Type) [Ring Λ] [Finite Λ]
variable (xbar : GeometricPoint X)

/-- Regard a finite coefficient representation as a representation over `ULift Λ`.
The vectors and monodromy are unchanged; lifted scalars act through `ULift.down`. -/
def uliftFiniteCoefficientFunctor :
    (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory ⥤
      (finiteTypeDiscreteModule (ULift.{u + 1} Λ)
        (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory where
  obj M :=
    ⟨⟨((ModuleCat.restrictScalars.{u + 1}
        (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).toRingHom).mapAction
          (Aut (GeometricPoint.finiteFiber xbar))).obj M.obj.obj, M.obj.property⟩, by
      letI : Finite (((ModuleCat.restrictScalars.{u + 1}
          (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).toRingHom).mapAction
            (Aut (GeometricPoint.finiteFiber xbar))).obj M.obj.obj).V :=
        ModuleSheafInverse.finiteCarrier Λ xbar M
      exact Module.Finite.of_finite⟩
  map f := ObjectProperty.homMk (ObjectProperty.homMk
    (((ModuleCat.restrictScalars.{u + 1}
      (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).toRingHom).mapAction
        (Aut (GeometricPoint.finiteFiber xbar))).map f.hom.hom))
  map_id := by intros; rfl
  map_comp := by intros; rfl

variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} Λ))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U)
  (ModuleCat.{u + 1} (ULift.{u + 1} Λ))]
variable [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars.{u + 1}
  (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).symm.toRingHom)]

/-- The published associated-sheaf construction for small coefficients, transported
through the canonical coefficient equivalence. This uses the same finite Galois
inverse and changes only the scalar action on each section. -/
def smallAssociatedSheafFunctor :
    (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  uliftFiniteCoefficientFunctor Λ xbar ⋙ associatedSheafFunctor (ULift.{u + 1} Λ) xbar ⋙
    sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{u + 1}
      (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).symm.toRingHom)

/-- The small associated sheaf has exactly the published lifted sections and
restriction maps, with scalars returned along `ULift.up`. -/
theorem smallAssociatedSheafFunctor_obj
    (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    (smallAssociatedSheafFunctor Λ xbar).obj M =
      (sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{u + 1}
        (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).symm.toRingHom)).obj
        ((associatedSheafFunctor (ULift.{u + 1} Λ) xbar).obj
          ((uliftFiniteCoefficientFunctor Λ xbar).obj M)) := rfl

variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

/-- The transported associated sheaf has the original coefficient module as
its actual geometric stalk. The map is the scalar/stalk compositor followed by
the published germ counit and the coefficient-equivalence unit. -/
def smallAssociatedSheafStalkIso
    (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    (StalkRepresentation.stalk Λ xbar).obj ((smallAssociatedSheafFunctor Λ xbar).obj M) ≅
      M.obj.obj.V := by
  let E : ModuleCat.{u + 1} (ULift.{u + 1} Λ) ≌ ModuleCat.{u + 1} Λ :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).symm
  letI : (ModuleCat.restrictScalars.{u + 1}
      (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).symm.toRingHom).IsLeftAdjoint :=
    E.toAdjunction.isLeftAdjoint
  letI : CategoryTheory.Limits.PreservesColimitsOfSize.{u, u}
      (ModuleCat.restrictScalars.{u + 1}
        (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).symm.toRingHom) :=
    E.toAdjunction.leftAdjoint_preservesColimits
  letI : CategoryTheory.Limits.PreservesFilteredColimitsOfSize.{u, u}
      (ModuleCat.restrictScalars.{u + 1}
        (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).symm.toRingHom) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  exact ((GeometricPoint.toSmallEtalePoint xbar).presheafFiberCompIso
    (ModuleCat.restrictScalars.{u + 1}
      (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).symm.toRingHom :
        ModuleCat.{u + 1} (ULift.{u + 1} Λ) ⥤ ModuleCat.{u + 1} Λ)).app
        ((associatedSheafFunctor (ULift.{u + 1} Λ) xbar).obj
          ((uliftFiniteCoefficientFunctor Λ xbar).obj M)).obj ≪≫
  (ModuleCat.restrictScalars.{u + 1}
    (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ).symm.toRingHom).mapIso
      (ModuleSheafInverse.counitLinearEquiv xbar (ULift.{u + 1} Λ)
        ((uliftFiniteCoefficientFunctor Λ xbar).obj M)).toModuleIso ≪≫
  ((show ModuleCat.{u + 1} Λ ≌ ModuleCat.{u + 1} (ULift.{u + 1} Λ) from
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (ULift.ringEquiv : ULift.{u + 1} Λ ≃+* Λ)).unitIso.app M.obj.obj.V).symm

end AlgebraicGeometry.Scheme
end
