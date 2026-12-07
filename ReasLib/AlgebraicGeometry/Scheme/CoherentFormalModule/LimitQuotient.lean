module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.QuotientComparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.PowerQuotient.Module
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Sheaf.AffineBasis
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Basis.Morphisms
public import ReasLib.CategoryTheory.InverseSystem.Positive.ModuleCat.Limits

/-!
# An explicit inverse to the formal-module quotient comparison

On an affine open, lift a section recursively through the surjective transitions,
then take its class modulo the ideal power. The lift itself need not be linear;
its quotient is linear and independent of the lifts. Extend these maps from the
affine basis. In particular, no inverse is extracted from an admitted `IsIso`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {X : Scheme.{u}} {I : X.IdealSheafData}

namespace LimitQuotient

/-- A compatible lift of an affine stage section. In degree zero it is zero;
in positive degree it is the existing recursive section of the limit projection. -/
def affineLift (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ) :
    (F.obj.obj (op n)).obj.val.obj (op U.1) → (limitModule F).val.obj (op U.1) :=
  match n with
  | 0 => fun _ => 0
  | n + 1 => fun x => (toLimitSections F U).hom
      ((positiveSystem F U).limitProjectionSection
        (positive_step_surjective F U) (Nat.succPNat n) x)

/-- The recursive lift has its prescribed coordinate, also at the zero stage. -/
theorem affineLift_projection (F : CoherentFormalModules X I)
    (U : X.affineOpens) (n : ℕ) (x : (F.obj.obj (op n)).obj.val.obj (op U.1)) :
    (stageProjection F n).val.app (op U.1) (affineLift F U n x) = x := by
  cases n with
  | zero =>
      have hx : x = 0 := by
        have hmem : x ∈ I.ideal U ^ 0 •
            (⊤ : Submodule Γ(X, U.1) ((F.obj.obj (op 0)).obj.val.obj (op U.1))) := by
          simp
        rw [F.property.1 0 U] at hmem
        exact hmem
      simp [affineLift, hx]
  | succ n =>
      change (toLimitSections F U ≫ (stageProjection F (n + 1)).val.app (op U.1)).hom _ = x
      rw [toLimitSections_projection]
      exact (positiveSystem F U).limitProjectionLinearMap_section
        (positive_step_surjective F U) (Nat.succPNat n) x

/-- Lift a positive-stage section through the transitions and take its quotient class.
The recursion is the existing `limitProjectionSection` construction, applied only to the
proved surjectivity above; the zero-stage map is zero. -/
def affineInvFun (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ) :
    (F.obj.obj (op n)).obj.val.obj (op U.1) →
      (PowerQuotientModule.stage.{u, u, u} I.toSubobject (limitModule F) n).val.obj (op U.1) :=
  match n with
  | 0 => fun _ => 0
  | n + 1 => fun x =>
      (PowerQuotientModule.projection.{u, u, u} I.toSubobject (limitModule F)
        (n + 1)).val.app (op U.1)
        ((toLimitSections F U).hom
          ((positiveSystem F U).limitProjectionSection
            (positive_step_surjective F U) (Nat.succPNat n) x))

/-- The degree-zero inverse is the zero map.  This is the boundary case of the
recursive construction, where the zeroth quotient is by the unit ideal action.
It is recorded separately so downstream calculations do not unfold the
successor recursion when `n = 0`. -/
@[simp]
theorem affineInvFun_zero (F : CoherentFormalModules X I) (U : X.affineOpens)
    (x : (F.obj.obj (op 0)).obj.val.obj (op U.1)) :
    affineInvFun F U 0 x = 0 := by
  rfl

/-- The inverse class is the image of the compatible lift under the actual
sheaf quotient projection. -/
theorem affineInvFun_eq_projection_lift (F : CoherentFormalModules X I)
    (U : X.affineOpens) (n : ℕ) (x : (F.obj.obj (op n)).obj.val.obj (op U.1)) :
    affineInvFun F U n x =
      (PowerQuotientModule.projection.{u, u, u} I.toSubobject
        (limitModule F) n).val.app (op U.1) (affineLift F U n x) := by
  cases n with
  | zero => simp [affineInvFun, affineLift]
  | succ n => rfl

/-- The recursive choices disappear after quotienting: any lift of the
specified stage section gives the same class. -/
theorem affineInvFun_eq_of_lift [IsNoetherian X]
    (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ)
    (x : (F.obj.obj (op n)).obj.val.obj (op U.1))
    (y : (limitModule F).val.obj (op U.1))
    (hy : (stageProjection F n).val.app (op U.1) y = x) :
    affineInvFun F U n x =
      (PowerQuotientModule.projection.{u, u, u} I.toSubobject
        (limitModule F) n).val.app (op U.1) y := by
  rw [affineInvFun_eq_projection_lift]
  apply quotientProjection_eq_of_stageProjection_eq
  rw [affineLift_projection, hy]

/-- Modulo the affine ideal power, any compatible lift gives the same
algebraic quotient class. -/
theorem affineLift_mk_eq_of_lift [IsNoetherian X]
    (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ)
    (x : (F.obj.obj (op n)).obj.val.obj (op U.1))
    (y : (limitModule F).val.obj (op U.1))
    (hy : (stageProjection F n).val.app (op U.1) y = x) :
    Submodule.Quotient.mk (affineLift F U n x) =
      (Submodule.Quotient.mk y : (limitModule F).val.obj (op U.1) ⧸
        I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1)
          ((limitModule F).val.obj (op U.1)))) := by
  apply (Submodule.Quotient.eq _).mpr
  rw [← stageProjection_kernel F U n, LinearMap.mem_ker, map_sub,
    affineLift_projection, hy, sub_self]

/-- The canonical algebraic quotient map to the stage, induced by its
actual limit projection. -/
def affineQuotientToStage [IsNoetherian X]
    (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ) :
    ((limitModule F).val.obj (op U.1) ⧸
      I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1)
        ((limitModule F).val.obj (op U.1)))) →ₗ[Γ(X, U.1)]
      (F.obj.obj (op n)).obj.val.obj (op U.1) :=
  Submodule.liftQ _ ((stageProjection F n).val.app (op U.1)).hom
    (by rw [stageProjection_kernel F U n])

/-- The inverse algebraic quotient map is the class of the recursive lift.
Its linearity follows from lift independence, not from choosing a linear
section of a surjection. -/
def affineStageToQuotient [IsNoetherian X]
    (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ) :
    (F.obj.obj (op n)).obj.val.obj (op U.1) →ₗ[Γ(X, U.1)]
      ((limitModule F).val.obj (op U.1) ⧸
        I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1)
          ((limitModule F).val.obj (op U.1)))) where
  toFun x := Submodule.Quotient.mk (affineLift F U n x)
  map_add' x y := by
    change Submodule.Quotient.mk (affineLift F U n (x + y)) =
      Submodule.Quotient.mk (affineLift F U n x + affineLift F U n y)
    apply affineLift_mk_eq_of_lift
    rw [map_add, affineLift_projection, affineLift_projection]
  map_smul' r x := by
    change Submodule.Quotient.mk (affineLift F U n (r • x)) =
      Submodule.Quotient.mk (r • affineLift F U n x)
    apply affineLift_mk_eq_of_lift
    rw [map_smul, affineLift_projection]

/-- The affine limit quotient is the prescribed stage, with both directions
specified by formulas rather than an inverse extracted from bijectivity. -/
def affineQuotientStageEquiv [IsNoetherian X]
    (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ) :
    ((limitModule F).val.obj (op U.1) ⧸
      I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1)
        ((limitModule F).val.obj (op U.1)))) ≃ₗ[Γ(X, U.1)]
      (F.obj.obj (op n)).obj.val.obj (op U.1) where
  __ := affineQuotientToStage F U n
  invFun := affineStageToQuotient F U n
  left_inv x := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact affineLift_mk_eq_of_lift F U n _ y rfl
  right_inv x := affineLift_projection F U n x

/-- The algebraic equivalence is induced by the actual stage projection. -/
@[simp]
theorem affineQuotientStageEquiv_mk [IsNoetherian X]
    (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ)
    (x : (limitModule F).val.obj (op U.1)) :
    affineQuotientStageEquiv F U n (Submodule.Quotient.mk x) =
      (stageProjection F n).val.app (op U.1) x := rfl

/-- Its inverse has the recursive-lift representative. -/
theorem affineQuotientStageEquiv_symm_apply [IsNoetherian X]
    (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ)
    (x : (F.obj.obj (op n)).obj.val.obj (op U.1)) :
    (affineQuotientStageEquiv F U n).symm x =
      Submodule.Quotient.mk (affineLift F U n x) := rfl

/-- Passing to the quotient makes the recursive lift additive. -/
theorem affineInvFun_add [IsNoetherian X] (F : CoherentFormalModules X I)
    (U : X.affineOpens) (n : ℕ) (x y : (F.obj.obj (op n)).obj.val.obj (op U.1)) :
    affineInvFun F U n (x + y) = affineInvFun F U n x + affineInvFun F U n y := by
  let q := ((PowerQuotientModule.projection.{u, u, u} I.toSubobject
    (limitModule F) n).val.app (op U.1)).hom
  change affineInvFun F U n (x + y) = _
  rw [affineInvFun_eq_of_lift F U n (x + y)
    (affineLift F U n x + affineLift F U n y)
    (by rw [map_add, affineLift_projection, affineLift_projection])]
  exact q.map_add _ _ |>.trans
    (congrArg₂ (· + ·) (affineInvFun_eq_projection_lift F U n x).symm
      (affineInvFun_eq_projection_lift F U n y).symm)

/-- Passing to the quotient makes the recursive lift linear. -/
theorem affineInvFun_smul [IsNoetherian X] (F : CoherentFormalModules X I)
    (U : X.affineOpens) (n : ℕ) (r : Γ(X, U.1))
    (x : (F.obj.obj (op n)).obj.val.obj (op U.1)) :
    affineInvFun F U n (r • x) = r • affineInvFun F U n x := by
  rw [affineInvFun_eq_of_lift F U n (r • x) (r • affineLift F U n x)
    (by rw [map_smul, affineLift_projection]), map_smul,
    ← affineInvFun_eq_projection_lift]

/-- The affine inverse, with its actual recursive formula. -/
def affineInv [IsNoetherian X] (F : CoherentFormalModules X I)
    (U : X.affineOpens) (n : ℕ) :
    (F.obj.obj (op n)).obj.val.obj (op U.1) →ₗ[Γ(X, U.1)]
      (PowerQuotientModule.stage.{u, u, u} I.toSubobject (limitModule F) n).val.obj (op U.1) where
  toFun := affineInvFun F U n
  map_add' := affineInvFun_add F U n
  map_smul' := affineInvFun_smul F U n

/-- The affine inverse classes commute with restrictions. -/
theorem affineInv_naturality [IsNoetherian X] (F : CoherentFormalModules X I)
    (n : ℕ) {U V : InducedCategory X.Opens (fun U : X.affineOpens => U.1)} (f : U ⟶ V) :
    ((F.obj.obj (op n)).obj.val.presheaf.map
      ((Scheme.AffineSheaf.affineInclusion X).map f).op) ≫
        AddCommGrpCat.ofHom (affineInv F U n).toAddMonoidHom =
      AddCommGrpCat.ofHom (affineInv F V n).toAddMonoidHom ≫
        (PowerQuotientModule.stage.{u, u, u} I.toSubobject
          (limitModule F) n).val.presheaf.map
            ((Scheme.AffineSheaf.affineInclusion X).map f).op := by
  ext x
  change affineInvFun F U n
    ((F.obj.obj (op n)).obj.val.map (((Scheme.AffineSheaf.affineInclusion X).map f).op) x) =
      (PowerQuotientModule.stage.{u, u, u} I.toSubobject (limitModule F) n).val.map
        (((Scheme.AffineSheaf.affineInclusion X).map f).op) (affineInvFun F V n x)
  rw (config := { transparency := .all }) [affineInvFun_eq_projection_lift F V n x,
    ← PresheafOfModules.naturality_apply]
  apply affineInvFun_eq_of_lift
  rw (config := { transparency := .all })
    [PresheafOfModules.naturality_apply, affineLift_projection]
  rfl

/-- The additive inverse map on the affine basis. -/
def affineInvNatTrans [IsNoetherian X] (F : CoherentFormalModules X I) (n : ℕ) :
    (Scheme.AffineSheaf.affineInclusion X).op ⋙ (F.obj.obj (op n)).obj.val.presheaf ⟶
      (Scheme.AffineSheaf.affineInclusion X).op ⋙
        (PowerQuotientModule.stage.{u, u, u} I.toSubobject (limitModule F) n).val.presheaf where
  app U := AddCommGrpCat.ofHom (affineInv F U.unop n).toAddMonoidHom
  naturality := by
    intro U V f
    exact affineInv_naturality F n f.unop

/-- Extend the affine maps using the sheaf condition. -/
def inversePresheafMap [IsNoetherian X] (F : CoherentFormalModules X I) (n : ℕ) :
    (F.obj.obj (op n)).obj.val.presheaf ⟶
      (PowerQuotientModule.stage.{u, u, u} I.toSubobject (limitModule F) n).val.presheaf :=
  TopCat.Sheaf.restrictHomEquivHom _
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj
      (PowerQuotientModule.stage.{u, u, u} I.toSubobject (limitModule F) n))
    (Scheme.AffineSheaf.affineBasis X) (affineInvNatTrans F n)

/-- The extended map is linear on the affine basis. -/
theorem inversePresheafMap_linear [IsNoetherian X] (F : CoherentFormalModules X I)
    (n : ℕ) :
    SheafOfModules.IsLinearOnBasis ((F.obj.obj (op n)).obj)
      (PowerQuotientModule.stage.{u, u, u} I.toSubobject (limitModule F) n)
      (Set.range (fun U : X.affineOpens => U.1)) (inversePresheafMap F n) := by
  rintro U ⟨V, rfl⟩ r x
  simp only [inversePresheafMap, TopCat.Sheaf.extend_hom_app]
  exact (affineInv F V n).map_smul r x

end LimitQuotient

/-- The inverse quotient comparison, constructed on affine opens by recursive lifting and
quotienting, then extended by the sheaf condition. -/
def quotientComparisonInv [IsNoetherian X] (F : CoherentFormalModules X I) (n : ℕ) :
    (F.obj.obj (op n)).obj ⟶
      PowerQuotientModule.stage.{u, u, u} I.toSubobject (limitModule F) n :=
  SheafOfModules.homOfLinearOnBasis _ _ (LimitQuotient.inversePresheafMap F n)
    (Scheme.AffineSheaf.affineBasis X) (LimitQuotient.inversePresheafMap_linear F n)

/-- On affine sections the inverse is exactly the quotient of the recursive lift. -/
@[simp]
theorem quotientComparisonInv_affine_apply [IsNoetherian X]
    (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ)
    (x : (F.obj.obj (op n)).obj.val.obj (op U.1)) :
    (quotientComparisonInv F n).val.app (op U.1) x = LimitQuotient.affineInvFun F U n x := by
  change (LimitQuotient.inversePresheafMap F n).app (op U.1) x = _
  simp only [LimitQuotient.inversePresheafMap, TopCat.Sheaf.extend_hom_app]
  rfl

end AlgebraicGeometry.Scheme.CoherentFormalModules
