module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.MeromorphicSection
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction.FiniteComponents
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.BaseChange
public import ReasLib.CategoryTheory.Limits.CoproductToProduct
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Meromorphic sections on schemes with locally finite components

Meromorphic sections of a quasi-coherent module can be described as a locally finite sum, or
equivalently a product, of direct images of the module stalks at generic points.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- The meromorphic section sheaf regarded as an `𝒪_X`-module by restriction of scalars. -/
noncomputable abbrev meromorphicSectionUnderlyingModule
    (ℱ : X.Modules) : X.Modules :=
  (restrictionAlong X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).obj
    (X.toLocallyRingedSpace.meromorphicSectionSheaf ℱ)

/-- The direct image on `X` of the affine module sheaf associated to the stalk of a module at a
generic point. -/
noncomputable abbrev genericPointStalkPushforwardModule
    (ℱ : X.Modules) (η : genericPoints X) : X.Modules :=
  (Scheme.Modules.pushforward (genericPointStalkMap X η)).obj
    (tilde (RingedSpace.stalkModuleCat ℱ η.1))

/-- The coproduct of the direct images of a module's generic-point stalks. -/
noncomputable abbrev genericPointStalkPushforwardCoproductModule
    (ℱ : X.Modules) : X.Modules :=
  ∐ fun η : genericPoints X ↦ genericPointStalkPushforwardModule X ℱ η

/-- The product of the direct images of a module's generic-point stalks. -/
noncomputable abbrev genericPointStalkPushforwardProductModule
    (ℱ : X.Modules) : X.Modules :=
  ∏ᶜ fun η : genericPoints X ↦ genericPointStalkPushforwardModule X ℱ η

/- The generic stalk map of a meromorphic section module, bundled over the original local ring. -/
theorem genericPointMeromorphicSectionStalkMap_add
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (η : genericPoints X)
    (m n : RingedSpace.stalkModuleCat ℱ η.1) :
    X.toLocallyRingedSpace.meromorphicSectionStalkMap ℱ η.1 (m + n) =
      X.toLocallyRingedSpace.meromorphicSectionStalkMap ℱ η.1 m +
        X.toLocallyRingedSpace.meromorphicSectionStalkMap ℱ η.1 n := sorry

/-- The generic stalk map is scalar-linear after restricting scalars to the structure-sheaf
stalk. -/
theorem genericPointMeromorphicSectionStalkMap_smul
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (η : genericPoints X)
    (r : X.presheaf.stalk η.1) (m : RingedSpace.stalkModuleCat ℱ η.1) :
    X.toLocallyRingedSpace.meromorphicSectionStalkMap ℱ η.1 (r • m) =
      (r • (show
        ((ModuleCat.restrictScalars
          (algebraMap (X.presheaf.stalk η.1)
            (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk η.1))).obj
          ((SheafOfModules.stalkFunctorOfCommRing
            X.toLocallyRingedSpace.meromorphicFunctionSheaf η.1).obj
            (X.toLocallyRingedSpace.meromorphicSectionSheaf ℱ))) from
          X.toLocallyRingedSpace.meromorphicSectionStalkMap ℱ η.1 m)) := sorry

/-- The fixed generic stalk map as a module morphism. -/
noncomputable def genericPointMeromorphicSectionStalkMap
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (η : genericPoints X) :
    RingedSpace.stalkModuleCat ℱ η.1 ⟶
      (ModuleCat.restrictScalars
        (algebraMap (X.presheaf.stalk η.1)
          (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk η.1))).obj
        ((SheafOfModules.stalkFunctorOfCommRing
          X.toLocallyRingedSpace.meromorphicFunctionSheaf η.1).obj
          (X.toLocallyRingedSpace.meromorphicSectionSheaf ℱ)) :=
  ConcreteCategory.ofHom (C := ModuleCat (X.presheaf.stalk η.1))
    { toFun := X.toLocallyRingedSpace.meromorphicSectionStalkMap ℱ η.1
      map_add' := genericPointMeromorphicSectionStalkMap_add X hweak ℱ η
      map_smul' := genericPointMeromorphicSectionStalkMap_smul X hweak ℱ η }

/-- The canonical generic stalk map is invertible. -/
theorem genericPointMeromorphicSectionStalkMap_isIso
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (η : genericPoints X) :
    IsIso (genericPointMeromorphicSectionStalkMap X hweak ℱ η) := sorry

/-- The canonical generic stalk comparison together with its unique inverse. -/
noncomputable def genericPointMeromorphicSectionStalkIso
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (η : genericPoints X) :
    RingedSpace.stalkModuleCat ℱ η.1 ≅
      (ModuleCat.restrictScalars
        (algebraMap (X.presheaf.stalk η.1)
          (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk η.1))).obj
        ((SheafOfModules.stalkFunctorOfCommRing
          X.toLocallyRingedSpace.meromorphicFunctionSheaf η.1).obj
          (X.toLocallyRingedSpace.meromorphicSectionSheaf ℱ)) :=
  @asIso _ _ _ _ (genericPointMeromorphicSectionStalkMap X hweak ℱ η)
    (genericPointMeromorphicSectionStalkMap_isIso X hweak ℱ η)

/-- The explicit componentwise germ map from meromorphic sections to the pushforward of one
generic stalk.  Away from the component's generic point the target section is zero; on an open
containing it, the formula is the germ followed by the canonical stalk inverse and `tilde.toOpen`.
-/
noncomputable def genericPointStalkPushforwardComponentSectionMap
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (η : genericPoints X) (U : X.Opens) :
    Γ(meromorphicSectionUnderlyingModule X ℱ, U) →
      Γ(genericPointStalkPushforwardModule X ℱ η, U) := by
  let p := X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom
  let H := meromorphicSectionUnderlyingModule X ℱ
  let f := genericPointStalkMap X η
  let M := RingedSpace.stalkModuleCat ℱ η.1
  let d := TopCat.Presheaf.stalkModuleMapToRestrict p.hom (𝟙 H.val) η.1
  let e := genericPointMeromorphicSectionStalkIso X hweak ℱ η
  by_cases hU : η.1 ∈ U
  · exact fun s ↦
      (AlgebraicGeometry.tilde.toOpen M (f ⁻¹ᵁ U)).hom
        (ConcreteCategory.hom e.inv (ConcreteCategory.hom d
          (ConcreteCategory.hom
            (PresheafOfModules.germToStalk H.val η.1 U hU) s)))
  · exact 0

/-- Additivity of the displayed generic-point component formula. -/
theorem genericPointStalkPushforwardComponentSectionMap_add
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (η : genericPoints X) (U : X.Opens)
    (a b : Γ(meromorphicSectionUnderlyingModule X ℱ, U)) :
    genericPointStalkPushforwardComponentSectionMap X hweak ℱ η U (a + b) =
      genericPointStalkPushforwardComponentSectionMap X hweak ℱ η U a +
        genericPointStalkPushforwardComponentSectionMap X hweak ℱ η U b := sorry

/-- Scalar compatibility of the displayed generic-point component formula. -/
theorem genericPointStalkPushforwardComponentSectionMap_smul
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (η : genericPoints X) (U : X.Opens)
    (r : Γ(X, U)) (a : Γ(meromorphicSectionUnderlyingModule X ℱ, U)) :
    genericPointStalkPushforwardComponentSectionMap X hweak ℱ η U (r • a) =
      r • genericPointStalkPushforwardComponentSectionMap X hweak ℱ η U a := sorry

/-- The module morphism induced by the canonical component formula. -/
noncomputable def genericPointStalkPushforwardComponentHom
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (η : genericPoints X) (U : X.Opens) :
    (meromorphicSectionUnderlyingModule X ℱ).val.obj (op U) ⟶
      (genericPointStalkPushforwardModule X ℱ η).val.obj (op U) :=
  ConcreteCategory.ofHom (C := ModuleCat (X.sheaf.presheaf.obj (op U)))
    { toFun := genericPointStalkPushforwardComponentSectionMap X hweak ℱ η U
      map_add' := genericPointStalkPushforwardComponentSectionMap_add X hweak ℱ η U
      map_smul' := genericPointStalkPushforwardComponentSectionMap_smul X hweak ℱ η U }

/-- Restrictions commute with the canonical component formula. -/
theorem genericPointStalkPushforwardComponentHom_naturality
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (η : genericPoints X)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    (meromorphicSectionUnderlyingModule X ℱ).val.map i ≫
        (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).map
          (genericPointStalkPushforwardComponentHom X hweak ℱ η V.unop) =
      genericPointStalkPushforwardComponentHom X hweak ℱ η U.unop ≫
        (genericPointStalkPushforwardModule X ℱ η).val.map i := sorry

/-- The canonical morphism from meromorphic sections to one generic stalk pushforward. -/
noncomputable def genericPointStalkPushforwardComponent
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (η : genericPoints X) :
    meromorphicSectionUnderlyingModule X ℱ ⟶
      genericPointStalkPushforwardModule X ℱ η :=
  let appAll : ∀ U : (Opens X)ᵒᵖ,
      (meromorphicSectionUnderlyingModule X ℱ).val.obj U ⟶
        (genericPointStalkPushforwardModule X ℱ η).val.obj U :=
    fun U ↦ genericPointStalkPushforwardComponentHom X hweak ℱ η U.unop
  ⟨{ app := appAll
     naturality := genericPointStalkPushforwardComponentHom_naturality X hweak ℱ η }⟩

/-- The canonical comparison from meromorphic sections to the product of generic stalk
pushforwards. -/
noncomputable def meromorphicSectionSheafGenericPointStalkPushforwardComparison
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    meromorphicSectionUnderlyingModule X ℱ ⟶
      genericPointStalkPushforwardProductModule X ℱ :=
  Limits.Pi.lift (f := fun η : genericPoints X ↦
    genericPointStalkPushforwardModule X ℱ η)
    (fun η ↦ genericPointStalkPushforwardComponent X hweak ℱ η)

/-- The canonical module comparison is invertible. -/
theorem meromorphicSectionSheafGenericPointStalkPushforwardComparison_isIso
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIso (meromorphicSectionSheafGenericPointStalkPushforwardComparison X hweak ℱ) := sorry

/-- The canonical module comparison together with its unique inverse. -/
noncomputable def meromorphicSectionSheafGenericPointStalkPushforwardComparisonIso
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    meromorphicSectionUnderlyingModule X ℱ ≅
      genericPointStalkPushforwardProductModule X ℱ :=
  @asIso _ _ _ _ (meromorphicSectionSheafGenericPointStalkPushforwardComparison X hweak ℱ)
    (meromorphicSectionSheafGenericPointStalkPushforwardComparison_isIso X hweak ℱ)

/-- For a scheme with finitely many components on quasi-compact opens, the canonical
diagonal map from the coproduct of the generic stalk pushforwards to their product is
invertible. No weak-association or quasi-coherence hypothesis is needed here. -/
theorem genericPointStalkPushforwardCoproductToProduct_isIso
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] (ℱ : X.Modules) :
    IsIso (Limits.coproductToProduct
      (fun η : genericPoints X ↦ genericPointStalkPushforwardModule X ℱ η)) := sorry

/-- The canonical coproduct-to-product comparison isomorphism. -/
noncomputable def genericPointStalkPushforwardCoproductToProductIso
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] (ℱ : X.Modules) :
    genericPointStalkPushforwardCoproductModule X ℱ ≅
      genericPointStalkPushforwardProductModule X ℱ :=
  @asIso _ _ _ _ (Limits.coproductToProduct
    (fun η : genericPoints X ↦ genericPointStalkPushforwardModule X ℱ η))
    (genericPointStalkPushforwardCoproductToProduct_isIso X ℱ)

/-- The canonical comparison from meromorphic sections to the coproduct of generic stalk
pushforwards.  It is obtained from the componentwise comparison and the canonical
coproduct-to-product map, so it carries no auxiliary choice of an isomorphism. -/
noncomputable def meromorphicSectionSheafGenericPointStalkPushforwardCoproductComparisonIso
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    meromorphicSectionUnderlyingModule X ℱ ≅
      genericPointStalkPushforwardCoproductModule X ℱ :=
  meromorphicSectionSheafGenericPointStalkPushforwardComparisonIso X hweak ℱ ≪≫
    (genericPointStalkPushforwardCoproductToProductIso X ℱ).symm

/-- For a scheme with finitely many components on quasi-compact opens, the coproduct and product
of the direct images of any module's generic-point stalks are isomorphic. -/
theorem genericPointStalkPushforwardCoproduct_isIsomorphic_product
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] (ℱ : X.Modules) :
    IsIsomorphic (genericPointStalkPushforwardCoproductModule X ℱ)
      (genericPointStalkPushforwardProductModule X ℱ) := by
  exact ⟨genericPointStalkPushforwardCoproductToProductIso X ℱ⟩

/-- Under finite-component and weak-association hypotheses, the underlying structure-sheaf
module of the meromorphic sections of a quasi-coherent module is isomorphic to the product of
the direct images of its generic-point stalks. -/
theorem meromorphicSectionSheaf_isIsomorphic_genericPointStalkPushforwardProduct
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIsomorphic
      ((restrictionAlong X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).obj
        (X.toLocallyRingedSpace.meromorphicSectionSheaf ℱ))
      (genericPointStalkPushforwardProductModule X ℱ) := by
  exact ⟨meromorphicSectionSheafGenericPointStalkPushforwardComparisonIso X hweak ℱ⟩

/-- Under finite-component and weak-association hypotheses, the underlying structure-sheaf
module of the meromorphic sections of a quasi-coherent module is quasi-coherent. -/
theorem meromorphicSectionSheaf_isQuasicoherent
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ genericPoints X)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    ((restrictionAlong X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).obj
      (X.toLocallyRingedSpace.meromorphicSectionSheaf ℱ)).IsQuasicoherent := sorry

end AlgebraicGeometry
