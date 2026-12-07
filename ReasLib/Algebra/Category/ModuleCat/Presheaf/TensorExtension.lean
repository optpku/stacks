module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Actual tensor data for same-site scalar extension

Compatibility API for the canonical pointwise tensor construction in
`PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse`.
Objects, restrictions, morphisms, Hom correspondence, and adjunction all forward
to that owner, including for mixed coefficient and section universes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Presheaf
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v w z

namespace AlgebraicGeometry.AlgebraicSpace.PullbackFactory.PresheafTensorExtension

variable {C : Type u} [Category.{v} C]
    {R R' : Cᵒᵖ ⥤ CommRingCat.{w}} (α : R ⟶ R')

/-- The coefficient restriction is the actual ring-presheaf restriction. -/
def coefficientRestriction {U V : Cᵒᵖ} (i : U ⟶ V) :
    -- Local instance justification (defeq pin): Use the scalar action induced by the supplied coefficient map α at U in this tensor product and its generator formula.
    letI := (α.app U).hom.toAlgebra
    -- Local instance justification (defeq pin): Use the scalar action induced by the supplied coefficient map α at V, the target of the semilinear restriction map.
    letI := (α.app V).hom.toAlgebra
    R'.obj U →ₛₗ[(R.map i).hom] R'.obj V := by
  -- Local instance justification (defeq pin): Use the scalar action induced by the supplied coefficient map α at U in this tensor product and its generator formula.
  letI := (α.app U).hom.toAlgebra
  -- Local instance justification (defeq pin): Use the scalar action induced by the supplied coefficient map α at V, the target of the semilinear restriction map.
  letI := (α.app V).hom.toAlgebra
  refine
    { toFun := (R'.map i).hom
      map_add' := map_add (R'.map i).hom
      map_smul' := ?_ }
  intro r s
  change (R'.map i).hom ((α.app U).hom r * s) =
    (α.app V).hom ((R.map i).hom r) * (R'.map i).hom s
  rw [map_mul]
  exact congrArg (fun a : R'.obj V ↦ a * (R'.map i).hom s)
    ((NatTrans.naturality_apply α i r).symm)

variable (M : PresheafOfModules.{max w z} (ringPresheafOfComm R))

/-- Actual scalar extension at an object is the algebraic tensor product. -/
abbrev value (U : Cᵒᵖ) : ModuleCat.{max w z} (R'.obj U) :=
  (ModuleCat.extendScalars (α.app U).hom).obj (M.obj U)

/-- The additive restriction underlying the canonical module restriction. -/
abbrev restrictionAdd {U V : Cᵒᵖ} (i : U ⟶ V) : value α M U →+ value α M V :=
  (PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.restriction α M i).hom.toAddMonoidHom

theorem restriction_tmul {U V : Cᵒᵖ} (i : U ⟶ V)
    (r : R'.obj U) (m : M.obj U) :
    letI := (α.app U).hom.toAlgebra
    letI := (α.app V).hom.toAlgebra
    restrictionAdd α M i (r ⊗ₜ[R.obj U] m) =
      (R'.map i).hom r ⊗ₜ[R.obj V] (show M.obj V from M.map i m) :=
  PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.restriction_tmul α M i r m

/-- Semilinearity of the canonical restriction map. -/
theorem restriction_smul {U V : Cᵒᵖ} (i : U ⟶ V) (r : R'.obj U) (m : value α M U) :
    restrictionAdd α M i (r • m) = (R'.map i).hom r • restrictionAdd α M i m :=
  (PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.restriction α M i).hom.map_smul r m

/-- Compatibility name for the canonical tensor restriction. -/
abbrev restriction {U V : Cᵒᵖ} (i : U ⟶ V) :
    value α M U ⟶ (ModuleCat.restrictScalars (R'.map i).hom).obj (value α M V) :=
  PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.restriction α M i

/-- Compatibility name for the canonical tensor presheaf. -/
abbrev presheaf : PresheafOfModules.{max w z} (ringPresheafOfComm R') :=
  PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.obj α M

/-- Evaluation of the canonical tensor map at an object. -/
abbrev mapApp {M N : PresheafOfModules.{max w z} (ringPresheafOfComm R)} (f : M ⟶ N)
    (U : Cᵒᵖ) : (value α M U) ⟶ (value α N U) :=
  (PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.map α f).app U

abbrev map {M N : PresheafOfModules.{max w z} (ringPresheafOfComm R)} (f : M ⟶ N) :
    presheaf α M ⟶ presheaf α N :=
  PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.map α f

/-- Compatibility name for the canonical tensor scalar-extension functor. -/
abbrev functor : PresheafOfModules.{max w z} (ringPresheafOfComm R) ⥤
    PresheafOfModules.{max w z} (ringPresheafOfComm R') :=
  PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.functor α

/-- Evaluation on `1 tensor m` is the actual forward Hom correspondence. -/
def toRestrictionApp {M : PresheafOfModules.{max w z} (ringPresheafOfComm R)}
    {N : PresheafOfModules.{max w z} (ringPresheafOfComm R')}
    (f : presheaf α M ⟶ N) (U : Cᵒᵖ) :
    M.obj U ⟶ (ModuleCat.restrictScalars (α.app U).hom).obj (N.obj U) :=
  ((PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.homEquiv α M N) f).app U

def fromRestrictionApp {M : PresheafOfModules.{max w z} (ringPresheafOfComm R)}
    {N : PresheafOfModules.{max w z} (ringPresheafOfComm R')}
    (f : M ⟶ (PresheafOfModules.restrictScalars
      (PresheafOfModules.presheafStructureMap α)).obj N) (U : Cᵒᵖ) :
    (presheaf α M).obj U ⟶ N.obj U :=
  ((PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.homEquiv α M N).symm f).app U

/-- The forward Hom correspondence evaluates the supplied map on `1 tensor m`. -/
theorem toRestrictionApp_apply {M : PresheafOfModules.{max w z} (ringPresheafOfComm R)}
    {N : PresheafOfModules.{max w z} (ringPresheafOfComm R')}
    (f : presheaf α M ⟶ N) (U : Cᵒᵖ) (m : M.obj U) :
    -- Local instance justification (defeq pin): Use the scalar action induced by the supplied coefficient map α at U in this tensor product and its generator formula.
    letI := (α.app U).hom.toAlgebra
    toRestrictionApp α f U m = f.app U ((1 : R'.obj U) ⊗ₜ[R.obj U] m) := rfl

/-- The inverse Hom correspondence applies the coefficient to the supplied numerator map. -/
theorem fromRestrictionApp_tmul {M : PresheafOfModules.{max w z} (ringPresheafOfComm R)}
    {N : PresheafOfModules.{max w z} (ringPresheafOfComm R')}
    (f : M ⟶ (PresheafOfModules.restrictScalars
      (PresheafOfModules.presheafStructureMap α)).obj N)
    (U : Cᵒᵖ) (r : R'.obj U) (m : M.obj U) :
    -- Local instance justification (defeq pin): Use the scalar action induced by the supplied coefficient map α at U in this tensor product and its generator formula.
    letI := (α.app U).hom.toAlgebra
    fromRestrictionApp α f U (r ⊗ₜ[R.obj U] m) = r • (show N.obj U from f.app U m) := rfl

/-- The canonical forward Hom correspondence. -/
abbrev toRestriction {M : PresheafOfModules.{max w z} (ringPresheafOfComm R)}
    {N : PresheafOfModules.{max w z} (ringPresheafOfComm R')}
    (f : presheaf α M ⟶ N) :
    M ⟶ (PresheafOfModules.restrictScalars (PresheafOfModules.presheafStructureMap α)).obj N :=
  (PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.homEquiv α M N) f

/-- The canonical inverse Hom correspondence. -/
abbrev fromRestriction {M : PresheafOfModules.{max w z} (ringPresheafOfComm R)}
    {N : PresheafOfModules.{max w z} (ringPresheafOfComm R')}
    (f : M ⟶ (PresheafOfModules.restrictScalars (PresheafOfModules.presheafStructureMap α)).obj N) :
    presheaf α M ⟶ N :=
  (PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.homEquiv α M N).symm f

/-- Compatibility name for the canonical tensor Hom equivalence. -/
abbrev homEquiv (M : PresheafOfModules.{max w z} (ringPresheafOfComm R))
    (N : PresheafOfModules.{max w z} (ringPresheafOfComm R')) :
    (presheaf α M ⟶ N) ≃
      (M ⟶ (PresheafOfModules.restrictScalars (PresheafOfModules.presheafStructureMap α)).obj N) :=
  PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.homEquiv α M N

/-- Compatibility name for the canonical tensor/restriction adjunction. -/
abbrev adjunction : functor α ⊣
    PresheafOfModules.restrictScalars.{max w z} (PresheafOfModules.presheafStructureMap α) :=
  PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.adjunction α

/-- Compatibility comparison between two specializations of the same canonical owner. -/
def sameUniverseComparison :
    PresheafOfModules.SameSiteTensorExtension.functor α ≅ functor.{u, v, w, w} α :=
  Adjunction.leftAdjointUniq
    (PresheafOfModules.SameSiteTensorExtension.adjunction α) (adjunction α)

/-- The comparison identifies the two specified tensor-adjunction units. -/
theorem sameUniverseComparison_unit
    (M : PresheafOfModules.{w} (ringPresheafOfComm R)) :
    (PresheafOfModules.SameSiteTensorExtension.adjunction α).unit.app M ≫
        (PresheafOfModules.restrictScalars
          (PresheafOfModules.SameSiteTensorExtension.ringMap α)).map
            ((sameUniverseComparison α).hom.app M) =
      (adjunction α).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app
    (PresheafOfModules.SameSiteTensorExtension.adjunction α) (adjunction α) M

set_option backward.isDefEq.respectTransparency false in
/-- On each section, the canonical comparison is the identity tensor map. -/
@[simp]
theorem sameUniverseComparison_hom_app_app
    (M : PresheafOfModules.{w} (ringPresheafOfComm R)) (U : Cᵒᵖ) :
    ((sameUniverseComparison α).hom.app M).app U =
      𝟙 ((ModuleCat.extendScalars (α.app U).hom).obj (M.obj U)) := by
  letI := (α.app U).hom.toAlgebra
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  have h := congrArg (fun f ↦ f.app U m) (sameUniverseComparison_unit α M)
  change ((sameUniverseComparison α).hom.app M).app U
    ((1 : R'.obj U) ⊗ₜ[R.obj U] m) = (1 : R'.obj U) ⊗ₜ[R.obj U] m at h
  exact h

/-- The comparison preserves every tensor element, not only pure tensors. -/
@[simp]
theorem sameUniverseComparison_app_apply
    (M : PresheafOfModules.{w} (ringPresheafOfComm R)) (U : Cᵒᵖ)
    (m : (ModuleCat.extendScalars (α.app U).hom).obj (M.obj U)) :
    (((sameUniverseComparison α).hom.app M).app U) m = m :=
  congrArg (fun f ↦ f m) (sameUniverseComparison_hom_app_app α M U)

/-- The inverse comparison also preserves every tensor element. -/
@[simp]
theorem sameUniverseComparison_inv_app_apply
    (M : PresheafOfModules.{w} (ringPresheafOfComm R)) (U : Cᵒᵖ)
    (m : (ModuleCat.extendScalars (α.app U).hom).obj (M.obj U)) :
    (((sameUniverseComparison α).inv.app M).app U) m = m := by
  have h := congrArg (fun f ↦ f.app U m) ((sameUniverseComparison α).hom_inv_id_app M)
  change ((sameUniverseComparison α).inv.app M).app U
    (((sameUniverseComparison α).hom.app M).app U m) = m at h
  simpa only [sameUniverseComparison_app_apply] using h

/-- A concrete witness now supplies this presheaf-level right-adjoint certificate. -/
theorem restrictScalars_isRightAdjoint :
    (PresheafOfModules.restrictScalars.{max w z}
      (PresheafOfModules.presheafStructureMap α)).IsRightAdjoint :=
  (adjunction α).isRightAdjoint

end AlgebraicGeometry.AlgebraicSpace.PullbackFactory.PresheafTensorExtension
