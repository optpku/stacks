module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme

/-- Extension by zero along an étale morphism is additive for the native
preadditive structures on sheaves of modules. -/
instance moduleExtensionByZero_additive_native {U X : Scheme.{u}}
    (j : U ⟶ X) [Etale j] (Λ : Type u) [CommRing Λ]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (etaleRestriction j).op.HasLeftKanExtension F] :
    (etaleExtensionByZero j (ModuleCat.{u} Λ)).Additive := by
  letI : (etaleRestrictionSheaf j (ModuleCat.{u} Λ)).Additive :=
    { map_add := by intros; rfl }
  exact (etaleExtensionByZero_adjunction j (ModuleCat.{u} Λ)).left_adjoint_additive

variable {U X : Scheme.{u}} {Λ : Type v} [CommRing Λ]
variable (j : U ⟶ X) [Etale j]
variable [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [Abelian (Sheaf U.smallEtaleTopology (ModuleCat.{v} Λ))]

/-- Restriction along an étale morphism is additive on sheaves of modules. -/
instance etaleRestrictionSheaf_module_additive :
    @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive
      (etaleRestrictionSheaf j (ModuleCat.{v} Λ)) := by
  letI : Preadditive (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :=
    Abelian.toPreadditive
  letI : Preadditive (Sheaf U.smallEtaleTopology (ModuleCat.{v} Λ)) :=
    Abelian.toPreadditive
  let a : etaleRestriction j ⊣ smallEtalePullback j :=
    MorphismProperty.Over.mapPullbackAdj @Etale ⊤ j (inferInstance : Etale j) trivial
  let adj := a.sheafPushforwardContinuous
    (E := ModuleCat.{v} Λ) U.smallEtaleTopology X.smallEtaleTopology
  letI : PreservesFiniteColimits (etaleRestrictionSheaf j (ModuleCat.{v} Λ)) :=
    @PreservesColimitsOfSize.preservesFiniteColimits _ _ _ _
      (etaleRestrictionSheaf j (ModuleCat.{v} Λ))
      (adj.leftAdjoint_preservesColimits : PreservesColimitsOfSize.{v + 1, v + 1}
        (etaleRestrictionSheaf j (ModuleCat.{v} Λ)))
  letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (etaleRestrictionSheaf j (ModuleCat.{v} Λ))
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Restriction along an étale morphism preserves finite colimits of module sheaves. -/
instance etaleRestrictionSheaf_module_preservesFiniteColimits :
    PreservesFiniteColimits (etaleRestrictionSheaf j (ModuleCat.{v} Λ)) := by
  let a : etaleRestriction j ⊣ smallEtalePullback j :=
    MorphismProperty.Over.mapPullbackAdj @Etale ⊤ j (inferInstance : Etale j) trivial
  let adj := a.sheafPushforwardContinuous
    (E := ModuleCat.{v} Λ) U.smallEtaleTopology X.smallEtaleTopology
  exact @PreservesColimitsOfSize.preservesFiniteColimits _ _ _ _
    (etaleRestrictionSheaf j (ModuleCat.{v} Λ))
    (adj.leftAdjoint_preservesColimits : PreservesColimitsOfSize.{v + 1, v + 1}
      (etaleRestrictionSheaf j (ModuleCat.{v} Λ)))

variable [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]

/-- Extension by zero along an étale morphism is additive on sheaves of modules. -/
instance moduleExtensionByZero_additive :
    @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive
      (moduleExtensionByZero (Λ := Λ) j) := by
  letI : Preadditive (Sheaf U.smallEtaleTopology (ModuleCat.{v} Λ)) :=
    Abelian.toPreadditive
  letI : Preadditive (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :=
    Abelian.toPreadditive
  letI : PreservesFiniteColimits (moduleExtensionByZero (Λ := Λ) j) :=
    @PreservesColimitsOfSize.preservesFiniteColimits _ _ _ _
      (moduleExtensionByZero (Λ := Λ) j)
      (Adjunction.leftAdjoint_preservesColimits (moduleExtensionByZero_adjunction j) :
        PreservesColimitsOfSize.{v + 1, v + 1}
          (moduleExtensionByZero (Λ := Λ) j))
  letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (moduleExtensionByZero (Λ := Λ) j)
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Extension by zero for étale module sheaves is left adjoint to restriction. -/
instance moduleExtensionByZero_isLeftAdjoint :
    (moduleExtensionByZero (Λ := Λ) j).IsLeftAdjoint :=
  (moduleExtensionByZero_adjunction j).isLeftAdjoint

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {U X : Scheme.{u}} {Λ : Type v} [Ring Λ]
variable (j : U ⟶ X) [Etale j]
variable [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]

/-- Extension by zero along an étale morphism preserves finite limits of module sheaves. -/
instance moduleExtensionByZero_preservesFiniteLimits :
    PreservesFiniteLimits (moduleExtensionByZero (Λ := Λ) j) := sorry

end AlgebraicGeometry.Scheme
