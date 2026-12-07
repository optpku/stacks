module

public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.IsTensorProduct
public import ReasLib.Algebra.Module.Graded.Left.Category
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.GradedEquivariant
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra

/-!
# Graded global sections of equivariant affine modules

This module constructs the weight decomposition on the global sections of a quasi-coherent
module equivariant for the multiplicative-group action associated to an integral grading.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry Algebra.TensorProduct.Right ChangeOfRings DirectSum MonObj
  MonoidalLeftAction TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.GradedSpec.EquivariantSections

private theorem map_int_smul_of_add {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M → N) (hf : ∀ x y, f (x + y) = f x + f y) (r : ℤ) (m : M) :
    f (r • m) = r • f m := by
  simpa only [AddMonoidHom.mk', AddMonoidHom.coe_mk, ZeroHom.coe_mk] using map_zsmul (AddMonoidHom.mk' f hf) r m

private theorem isIso_transport {C : Type*} [Category C] {X Y Z W : C}
    (h₁ : X = Y) (h₂ : Y = Z) (e : Z ≅ W) :
    IsIso (eqToHom h₁ ≫ eqToHom h₂ ≫ e.hom) := by
  infer_instance

private theorem systemHom_isIso {S : Scheme} (G : GroupoidScheme S)
    {M N : G.QCoh} (f : M ⟶ N) [IsIso f.hom] : IsIso f := by
  let g : N ⟶ M :=
    { hom := inv f.hom
      compatibility := by
        rw [Functor.map_inv, Functor.map_inv]
        apply (cancel_mono ((Scheme.QCoh.pullback G.s.left).map f.hom)).mp
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        rw [← f.compatibility, IsIso.inv_hom_id_assoc] }
  have ext_hom {P Q : G.QCoh} {a b : P ⟶ Q} (h : a.hom = b.hom) : a = b := by
    cases a
    cases b
    cases h
    rfl
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply ext_hom
    exact IsIso.hom_inv_id f.hom
  · apply ext_hom
    exact IsIso.inv_hom_id f.hom

variable {A : Type u} [CommRing A] (𝒜 : ℤ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (D : Scheme.QCoh.Equivariant MultiplicativeGroup.group
  (GradedSpec.action 𝒜))

/-- The `A`-module of global sections of the quasi-coherent module underlying `D`. -/
abbrev sections : ModuleCat A :=
  (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).inverse.obj
    (Scheme.QCoh.Equivariant.obj D)

/-- `sections 𝒜 D` is the inverse image of the underlying quasi-coherent module under the affine
tilde equivalence. -/
theorem sections_def :
    sections 𝒜 D = (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).inverse.obj
      (Scheme.QCoh.Equivariant.obj D) := rfl

/-- Pulling the graded action back along the affine product comparison recovers the spectrum map
induced by the ring coaction. -/
theorem pullbackSpecIso_inv_action :
    (pullbackSpecIso (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A).inv ≫
        Scheme.QCoh.Equivariant.action MultiplicativeGroup.group
          (GradedSpec.action 𝒜) =
      Spec.map (GradedSpec.coactionRingHom 𝒜) := by
  change _ ≫ ((pullbackSpecIso (ULift.{u} ℤ)
    (LaurentPolynomial (ULift.{u} ℤ)) A).hom ≫ _) = _
  simp

/-- Pulling the action projection back along the affine product comparison recovers the spectrum
map induced by the ring projection. -/
theorem pullbackSpecIso_inv_projection :
    (pullbackSpecIso (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A).inv ≫
        Scheme.QCoh.Equivariant.projection MultiplicativeGroup.group
          (GradedSpec.action 𝒜) =
      Spec.map (GradedSpec.projectionHom A) := by
  apply (cancel_epi (pullbackSpecIso (ULift.{u} ℤ)
    (LaurentPolynomial (ULift.{u} ℤ)) A).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  change Limits.pullback.snd _ _ = _
  exact (pullbackSpecIso_hom_snd (ULift.{u} ℤ)
    (LaurentPolynomial (ULift.{u} ℤ)) A).symm

/-- The stored equivariant linearization transported from the action product to the affine
tensor-product spectrum. -/
def affineAlpha :
    (Scheme.QCoh.pullback (Spec.map (GradedSpec.coactionRingHom 𝒜))).obj
        (Scheme.QCoh.Equivariant.obj D) ⟶
      (Scheme.QCoh.pullback (Spec.map (GradedSpec.projectionHom A))).obj
        (Scheme.QCoh.Equivariant.obj D) :=
  eqToHom (congrArg
      (fun f ↦ (Scheme.QCoh.pullback f).obj (Scheme.QCoh.Equivariant.obj D))
      (pullbackSpecIso_inv_action 𝒜).symm) ≫
    (AlgebraicGeometry.Scheme.QCoh.pullbackCompIso
      (pullbackSpecIso (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A).inv
      (Scheme.QCoh.Equivariant.action MultiplicativeGroup.group
        (GradedSpec.action 𝒜))).hom.app (Scheme.QCoh.Equivariant.obj D) ≫
    (Scheme.QCoh.pullback
      (pullbackSpecIso (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A).inv).map
        (Scheme.QCoh.Equivariant.alpha D) ≫
    (AlgebraicGeometry.Scheme.QCoh.pullbackCompIso
      (pullbackSpecIso (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A).inv
      (Scheme.QCoh.Equivariant.projection MultiplicativeGroup.group
        (GradedSpec.action 𝒜))).inv.app (Scheme.QCoh.Equivariant.obj D) ≫
    eqToHom (congrArg
      (fun f ↦ (Scheme.QCoh.pullback f).obj (Scheme.QCoh.Equivariant.obj D))
      (pullbackSpecIso_inv_projection 𝒜))

/-- `affineAlpha` is exactly the pullback and change-of-rings transport of the
linearization stored in `D`. -/
theorem affineAlpha_eq :
    affineAlpha 𝒜 D =
      eqToHom (congrArg
          (fun f ↦ (Scheme.QCoh.pullback f).obj (Scheme.QCoh.Equivariant.obj D))
          (pullbackSpecIso_inv_action 𝒜).symm) ≫
        (AlgebraicGeometry.Scheme.QCoh.pullbackCompIso
          (pullbackSpecIso (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A).inv
          (Scheme.QCoh.Equivariant.action MultiplicativeGroup.group
            (GradedSpec.action 𝒜))).hom.app (Scheme.QCoh.Equivariant.obj D) ≫
        (Scheme.QCoh.pullback
          (pullbackSpecIso (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A).inv).map
            (Scheme.QCoh.Equivariant.alpha D) ≫
        (AlgebraicGeometry.Scheme.QCoh.pullbackCompIso
          (pullbackSpecIso (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A).inv
          (Scheme.QCoh.Equivariant.projection MultiplicativeGroup.group
            (GradedSpec.action 𝒜))).inv.app (Scheme.QCoh.Equivariant.obj D) ≫
        eqToHom (congrArg
          (fun f ↦ (Scheme.QCoh.pullback f).obj (Scheme.QCoh.Equivariant.obj D))
          (pullbackSpecIso_inv_projection 𝒜)) := rfl

/-- The affine transport of `affineAlpha` between tildes of the two scalar extensions of global
sections. -/
def tildeLinearization :
    (AlgebraicGeometry.tildeEquiv
      (R := CommRingCat.of
        (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A))).functor.obj
          ((ModuleCat.extendScalars (GradedSpec.coactionRingHom 𝒜).hom).obj
            (sections 𝒜 D)) ⟶
      (AlgebraicGeometry.tildeEquiv
        (R := CommRingCat.of
          (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A))).functor.obj
            ((ModuleCat.extendScalars (GradedSpec.projectionHom A).hom).obj
              (sections 𝒜 D)) :=
  ObjectProperty.homMk
    ((tilde.ChangeOfRings.Pullback.iso (GradedSpec.coactionRingHom 𝒜)).inv.app
        (sections 𝒜 D) ≫
      ((Scheme.QCoh.pullback (Spec.map (GradedSpec.coactionRingHom 𝒜))).map
        ((AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).counitIso.hom.app
          (Scheme.QCoh.Equivariant.obj D))).hom ≫
      (affineAlpha 𝒜 D).hom ≫
      ((Scheme.QCoh.pullback (Spec.map (GradedSpec.projectionHom A))).map
        ((AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).counitIso.inv.app
          (Scheme.QCoh.Equivariant.obj D))).hom ≫
      (tilde.ChangeOfRings.Pullback.iso (GradedSpec.projectionHom A)).hom.app
        (sections 𝒜 D))

/-- The scalar-extension linearization on the global-sections module extracted from `D.alpha`. -/
def linearization :
    (ModuleCat.extendScalars (GradedSpec.coactionRingHom 𝒜).hom).obj
        (sections 𝒜 D) ⟶
      (ModuleCat.extendScalars (GradedSpec.projectionHom A).hom).obj
        (sections 𝒜 D) :=
  (AlgebraicGeometry.tildeEquiv
      (R := CommRingCat.of
        (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A))).unitIso.hom.app _ ≫
    (AlgebraicGeometry.tildeEquiv
      (R := CommRingCat.of
        (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A))).inverse.map
          (tildeLinearization 𝒜 D) ≫
    (AlgebraicGeometry.tildeEquiv
      (R := CommRingCat.of
        (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A))).unitIso.inv.app _

/-- Applying affine tilde transport to `linearization` produces the pullback and
change-of-rings transport of the linearization stored by `D`. -/
theorem linearization_recovers_alpha :
    ((AlgebraicGeometry.tildeEquiv
        (R := CommRingCat.of
          (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A))).functor.map
            (linearization 𝒜 D)).hom =
      (tilde.ChangeOfRings.Pullback.iso (GradedSpec.coactionRingHom 𝒜)).inv.app
          (sections 𝒜 D) ≫
        ((Scheme.QCoh.pullback (Spec.map (GradedSpec.coactionRingHom 𝒜))).map
          ((AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).counitIso.hom.app
            (Scheme.QCoh.Equivariant.obj D))).hom ≫
        (eqToHom (congrArg
            (fun f ↦ (Scheme.QCoh.pullback f).obj (Scheme.QCoh.Equivariant.obj D))
            (pullbackSpecIso_inv_action 𝒜).symm) ≫
          (AlgebraicGeometry.Scheme.QCoh.pullbackCompIso
            (pullbackSpecIso (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A).inv
            (Scheme.QCoh.Equivariant.action MultiplicativeGroup.group
              (GradedSpec.action 𝒜))).hom.app (Scheme.QCoh.Equivariant.obj D) ≫
          (Scheme.QCoh.pullback
            (pullbackSpecIso (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A).inv).map
              (Scheme.QCoh.Equivariant.alpha D) ≫
          (AlgebraicGeometry.Scheme.QCoh.pullbackCompIso
            (pullbackSpecIso (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A).inv
            (Scheme.QCoh.Equivariant.projection MultiplicativeGroup.group
              (GradedSpec.action 𝒜))).inv.app (Scheme.QCoh.Equivariant.obj D) ≫
          eqToHom (congrArg
            (fun f ↦ (Scheme.QCoh.pullback f).obj (Scheme.QCoh.Equivariant.obj D))
            (pullbackSpecIso_inv_projection 𝒜))).hom ≫
        ((Scheme.QCoh.pullback (Spec.map (GradedSpec.projectionHom A))).map
          ((AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).counitIso.inv.app
            (Scheme.QCoh.Equivariant.obj D))).hom ≫
        (tilde.ChangeOfRings.Pullback.iso (GradedSpec.projectionHom A)).hom.app
          (sections 𝒜 D) := sorry

/-- The adjoint Laurent coaction on the global-sections module. -/
def coaction :
    sections 𝒜 D ⟶
      (ModuleCat.restrictScalars (GradedSpec.coactionRingHom 𝒜).hom).obj
        ((ModuleCat.extendScalars (GradedSpec.projectionHom A).hom).obj
          (sections 𝒜 D)) :=
  ModuleCat.ExtendRestrictScalarsAdj.homEquiv
    (GradedSpec.coactionRingHom 𝒜).hom (linearization 𝒜 D)

/-- The coaction is the adjoint transpose of `linearization`. -/
theorem coaction_eq_homEquiv :
    coaction 𝒜 D =
      ModuleCat.ExtendRestrictScalarsAdj.homEquiv
        (GradedSpec.coactionRingHom 𝒜).hom (linearization 𝒜 D) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 1024 in
set_option maxHeartbeats 1600000 in
/-- The degree-`n` weight space in the global sections of `D`. -/
def grading (n : ℤ) : Submodule ℤ
    (sections 𝒜 D) where
  carrier := {m | coaction 𝒜 D m =
    ((LaurentPolynomial.T n ⊗ₜ[ULift.{u} ℤ] (1 : A)) :
      LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A) ⊗ₜ[A,
        (GradedSpec.projectionHom A).hom] m}
  zero_mem' := by
    exact (map_zero (coaction 𝒜 D).hom).trans (TensorProduct.tmul_zero (sections 𝒜 D) _).symm
  add_mem' := by
    intro x y hx hy
    exact ((coaction 𝒜 D).hom.map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (TensorProduct.tmul_add _ _ _).symm)
  smul_mem' := by
    intro r m hm
    letI : Algebra A (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A) :=
      (GradedSpec.projectionHom A).hom.toAlgebra
    change coaction 𝒜 D (r • m) = _
    change coaction 𝒜 D m = _ at hm
    have h := map_intCast_smul (coaction 𝒜 D).hom ℤ ℤ r m
    exact h.trans ((congrArg (r • ·) hm).trans
      (TensorProduct.tmul_smul r _ m).symm)

/-- Membership in `grading 𝒜 D n` is the Laurent weight-`n` coaction identity. -/
theorem mem_grading (n : ℤ)
    (m : sections 𝒜 D) :
    m ∈ grading 𝒜 D n ↔ coaction 𝒜 D m =
      ((LaurentPolynomial.T n ⊗ₜ[ULift.{u} ℤ] (1 : A)) :
        LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A) ⊗ₜ[A,
          (GradedSpec.projectionHom A).hom] m := Iff.rfl

/-- The canonical cancellation and Laurent-basis equivalence used to read off weight
coordinates. -/
def coefficientEquiv :
    (ModuleCat.extendScalars (GradedSpec.projectionHom A).hom).obj
        (sections 𝒜 D) ≃ₗ[ULift.{u} ℤ]
      ℤ →₀ sections 𝒜 D :=
  -- `projectionHom` uses the right tensor factor.
  -- Local instance justification (defeq pin): use `rightAlgebra` to match its source definitionally.
  letI : Algebra A (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A) :=
    Algebra.TensorProduct.rightAlgebra
  let rightTower : IsScalarTower (ULift.{u} ℤ) A
      (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A) :=
    Algebra.TensorProduct.right_isScalarTower
  let pushout : Algebra.IsPushout (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A
      (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A) :=
    TensorProduct.isPushout
  let cancellation :
      (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A) ⊗[A]
          sections 𝒜 D ≃ₗ[LaurentPolynomial (ULift.{u} ℤ)]
        LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] sections 𝒜 D :=
    @Algebra.IsPushout.cancelBaseChange
      (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) inferInstance inferInstance
      inferInstance A (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      rightTower inferInstance pushout (sections 𝒜 D) inferInstance inferInstance inferInstance
      inferInstance
  cancellation.restrictScalars (ULift.{u} ℤ) ≪≫ₗ
    TensorProduct.equivFinsuppOfBasisLeft
      (AddMonoidAlgebra.basis ℤ (ULift.{u} ℤ))


set_option backward.isDefEq.respectTransparency false in
/-- A pure Laurent monomial in the projection scalar extension has one nonzero coefficient. -/
theorem coefficientEquiv_monomial (n : ℤ) (m : sections 𝒜 D) :
    coefficientEquiv 𝒜 D
        (((LaurentPolynomial.T n ⊗ₜ[ULift.{u} ℤ] (1 : A)) :
          LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A) ⊗ₜ[A,
            (GradedSpec.projectionHom A).hom] m) =
      Finsupp.single n m := by
  letI : Algebra A (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A) :=
    Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower (ULift.{u} ℤ) A
      (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A) :=
    Algebra.TensorProduct.right_isScalarTower
  letI : Algebra.IsPushout (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A
      (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A) :=
    TensorProduct.isPushout
  simp only [coefficientEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
  erw [← Algebra.IsPushout.cancelBaseChange_symm_tmul
    (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ)) A
    (LaurentPolynomial (ULift.{u} ℤ) ⊗[ULift.{u} ℤ] A) (sections 𝒜 D)
    (LaurentPolynomial.T n) m, LinearEquiv.apply_symm_apply]
  change (TensorProduct.equivFinsuppOfBasisLeft
    (AddMonoidAlgebra.basis ℤ (ULift.{u} ℤ)))
      ((AddMonoidAlgebra.basis ℤ (ULift.{u} ℤ)) n ⊗ₜ[ULift.{u} ℤ] m) = _
  simp only [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul,
    Module.Basis.repr_self, Finsupp.mapRange_single, one_smul]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 1024 in
set_option maxHeartbeats 1600000 in
/-- The finitely supported Laurent coefficients of the coaction of a global section. -/
def coordinates :
    sections 𝒜 D →ₗ[ℤ] ℤ →₀ sections 𝒜 D where
  toFun := fun m ↦ coefficientEquiv 𝒜 D (coaction 𝒜 D m)
  map_add' := by
    intro m m'
    rw [(coaction 𝒜 D).hom.map_add]
    exact (coefficientEquiv 𝒜 D).map_add _ _
  map_smul' := by
    intro r m
    change coefficientEquiv 𝒜 D (coaction 𝒜 D (r • m)) =
      r • coefficientEquiv 𝒜 D (coaction 𝒜 D m)
    exact (congrArg (coefficientEquiv 𝒜 D)
      (map_intCast_smul (coaction 𝒜 D).hom ℤ ℤ r m)).trans
        (map_intCast_smul (coefficientEquiv 𝒜 D) ℤ ℤ r (coaction 𝒜 D m))

/-- Every Laurent coefficient of a section lies in its matching weight space. -/
theorem coordinate_mem_grading
    (m : sections 𝒜 D) (n : ℤ) :
    coordinates 𝒜 D m n ∈ grading 𝒜 D n := sorry

/-- The explicit finite homogeneous decomposition obtained from Laurent coefficients. -/
def homogeneousCoordinates (m : sections 𝒜 D) : ⨁ n : ℤ, grading 𝒜 D n :=
  DFinsupp.mk (coordinates 𝒜 D m).support
    (fun n ↦ ⟨coordinates 𝒜 D m n, coordinate_mem_grading 𝒜 D m n⟩)

/-- The underlying value of `homogeneousCoordinates` in degree `n` is the `n`th Laurent
coefficient. -/
theorem homogeneousCoordinates_apply (m : sections 𝒜 D) (n : ℤ) :
    (homogeneousCoordinates 𝒜 D m n : sections 𝒜 D) = coordinates 𝒜 D m n := by
  classical
  by_cases h : n ∈ (coordinates 𝒜 D m).support
  · simp [homogeneousCoordinates, DFinsupp.mk_of_mem h]
  · simp [homogeneousCoordinates, DFinsupp.mk_of_notMem h,
      Finsupp.notMem_support_iff.mp h]

/-- Laurent homogeneous coordinates preserve addition. -/
theorem homogeneousCoordinates_add (m m' : sections 𝒜 D) :
    homogeneousCoordinates 𝒜 D (m + m') =
      homogeneousCoordinates 𝒜 D m + homogeneousCoordinates 𝒜 D m' := by
  apply DFinsupp.ext
  intro n
  apply Subtype.ext
  simp [homogeneousCoordinates_apply, map_add]

/-- Laurent homogeneous coordinates preserve integer scalar multiplication. -/
theorem homogeneousCoordinates_smul (r : ℤ) (m : sections 𝒜 D) :
    homogeneousCoordinates 𝒜 D (r • m) = r • homogeneousCoordinates 𝒜 D m := by
  exact map_int_smul_of_add (homogeneousCoordinates 𝒜 D)
    (homogeneousCoordinates_add 𝒜 D) r m

/-- The explicit finite homogeneous decomposition obtained from Laurent coefficients. -/
def decompose : sections 𝒜 D →ₗ[ℤ] (⨁ n : ℤ, grading 𝒜 D n) where
  toFun := homogeneousCoordinates 𝒜 D
  map_add' := homogeneousCoordinates_add 𝒜 D
  map_smul' := homogeneousCoordinates_smul 𝒜 D

/-- Recomposing the Laurent-coordinate decomposition recovers the original section. -/
theorem decompose_left_inv :
    DirectSum.coeLinearMap (grading 𝒜 D) ∘ₗ decompose 𝒜 D = LinearMap.id := sorry

set_option maxRecDepth 1024 in
/-- Taking Laurent coordinates after recomposition is the identity on the graded direct sum. -/
theorem decompose_right_inv :
    decompose 𝒜 D ∘ₗ DirectSum.coeLinearMap (grading 𝒜 D) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro m
  change homogeneousCoordinates 𝒜 D
    (DirectSum.coeLinearMap (grading 𝒜 D) (DirectSum.lof ℤ ℤ (fun n ↦ ↥(grading 𝒜 D n)) n m)) =
      DirectSum.lof ℤ ℤ (fun n ↦ ↥(grading 𝒜 D n)) n m
  rw [DirectSum.coeLinearMap_lof]
  apply DFinsupp.ext
  intro i
  apply Subtype.ext
  rw [homogeneousCoordinates_apply]
  change (coefficientEquiv 𝒜 D (coaction 𝒜 D m)) i = _
  rw [(mem_grading 𝒜 D n m).mp m.property]
  erw [coefficientEquiv_monomial]
  by_cases h : n = i
  · subst i
    simp [DirectSum.lof_eq_of]
  · simp [DirectSum.lof_eq_of, DirectSum.of_apply, h]

/-- The canonical direct-sum decomposition of equivariant global sections. -/
noncomputable instance decomposition : DirectSum.Decomposition (grading 𝒜 D) :=
  DirectSum.Decomposition.ofLinearMap (grading 𝒜 D) (decompose 𝒜 D)
    (decompose_left_inv 𝒜 D) (decompose_right_inv 𝒜 D)

set_option backward.isDefEq.respectTransparency false in
/-- The weight decomposition is compatible with the given grading of `A`. -/
instance gradedSMul : SetLike.GradedSMul 𝒜 (grading 𝒜 D) where
  smul_mem := by
    intro i j a m ha hm
    rw [mem_grading] at hm ⊢
    rw [(coaction 𝒜 D).hom.map_smul, hm]
    change GradedSpec.coaction 𝒜 a •
      ((LaurentPolynomial.T j ⊗ₜ[ULift.{u} ℤ] (1 : A)) ⊗ₜ[A,
        (GradedSpec.projectionHom A).hom] m :
          (ModuleCat.extendScalars (GradedSpec.projectionHom A).hom).obj (sections 𝒜 D)) = _
    rw [GradedSpec.coaction_apply_of_mem 𝒜 i a ha]
    change ((LaurentPolynomial.T i ⊗ₜ[ULift.{u} ℤ] a) *
      (LaurentPolynomial.T j ⊗ₜ[ULift.{u} ℤ] (1 : A))) ⊗ₜ[A,
        (GradedSpec.projectionHom A).hom] m = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← LaurentPolynomial.T_add]
    simp only [vadd_eq_add, TensorProduct.tmul_smul]
    change (LaurentPolynomial.T (i + j) ⊗ₜ[ULift.{u} ℤ] a) ⊗ₜ[A,
      (GradedSpec.projectionHom A).hom] m =
        (((1 : LaurentPolynomial (ULift.{u} ℤ)) ⊗ₜ[ULift.{u} ℤ] a) *
          (LaurentPolynomial.T (i + j) ⊗ₜ[ULift.{u} ℤ] (1 : A))) ⊗ₜ[A,
            (GradedSpec.projectionHom A).hom] m
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- The canonically graded `A`-module of global sections of an equivariant quasi-coherent
module. -/
def gradedModule : GradedModule.Left.{0, u, u, 0} 𝒜 ℤ where
  carrier := sections 𝒜 D
  grading := grading 𝒜 D

/-- The grading stored by `gradedModule` is the Laurent weight-space grading. -/
theorem gradedModule_grading : (gradedModule 𝒜 D).grading = grading 𝒜 D := rfl

/-- Forgetting the grading on `gradedModule` recovers the global-sections module. -/
theorem gradedModule_module :
    ModuleCat.of A (gradedModule 𝒜 D) = sections 𝒜 D := by
  have h : Module.addCommMonoidToAddCommGroup A (M := sections 𝒜 D) =
      (sections 𝒜 D).isAddCommGroup := by
    apply AddCommGroup.ext
    rfl
  change @ModuleCat.of A _ (sections 𝒜 D) (Module.addCommMonoidToAddCommGroup A) _ = _
  congr 1

/-- The underlying quasi-coherent-module map of the canonical equivariant counit. -/
def counitHom :
    Scheme.QCoh.Equivariant.obj
        (GradedSpec.equivariantTilde 𝒜 (gradedModule 𝒜 D)) ⟶
      Scheme.QCoh.Equivariant.obj D :=
  eqToHom (GradedSpec.equivariantTilde_obj 𝒜 (gradedModule 𝒜 D)) ≫
    eqToHom (congrArg
      (fun M ↦ (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).functor.obj M)
      (gradedModule_module 𝒜 D)) ≫
    (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).counitIso.hom.app
      (Scheme.QCoh.Equivariant.obj D)

/-- Up to the canonical identification of its source, `counitHom` is the affine tilde counit. -/
theorem counitHom_eq :
    counitHom 𝒜 D =
      eqToHom (GradedSpec.equivariantTilde_obj 𝒜 (gradedModule 𝒜 D)) ≫
        eqToHom (congrArg
          (fun M ↦ (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).functor.obj M)
          (gradedModule_module 𝒜 D)) ≫
        (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).counitIso.hom.app
          (Scheme.QCoh.Equivariant.obj D) := rfl

/-- The affine tilde counit is compatible with the source and target equivariant
linearizations. -/
theorem counitCompatibility :
    Scheme.QCoh.Equivariant.alpha
        (GradedSpec.equivariantTilde 𝒜 (gradedModule 𝒜 D)) ≫
      (Scheme.QCoh.pullback
        (Scheme.QCoh.Equivariant.projection MultiplicativeGroup.group
          (GradedSpec.action 𝒜))).map (counitHom 𝒜 D) =
    (Scheme.QCoh.pullback
      (Scheme.QCoh.Equivariant.action MultiplicativeGroup.group
        (GradedSpec.action 𝒜))).map (counitHom 𝒜 D) ≫
      Scheme.QCoh.Equivariant.alpha D := sorry

/-- The canonical equivariant affine tilde counit for the graded global-sections module. -/
def counit :
    GradedSpec.equivariantTilde 𝒜 (gradedModule 𝒜 D) ⟶ D :=
  Scheme.QCoh.Equivariant.System.Hom.of
    (counitHom 𝒜 D) (CommSq.mk (counitCompatibility 𝒜 D))

/-- The underlying quasi-coherent-module map of `counit` is the affine tilde counit. -/
theorem counit_hom :
    Scheme.QCoh.Equivariant.hom (counit 𝒜 D) = counitHom 𝒜 D := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical equivariant affine tilde counit is an isomorphism. -/
instance counitIsIso : IsIso (counit 𝒜 D) := by
  haveI : IsIso (counitHom 𝒜 D) :=
    isIso_transport
      (GradedSpec.equivariantTilde_obj 𝒜 (gradedModule 𝒜 D))
      (congrArg
        (fun M ↦ (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).functor.obj M)
        (gradedModule_module 𝒜 D))
      ((AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).counitIso.app
        (Scheme.QCoh.Equivariant.obj D))
  haveI : IsIso (counit 𝒜 D).hom := by
    simpa only [counit, Scheme.QCoh.Equivariant.System.Hom.of,
      GroupoidScheme.System.Hom.of, Scheme.QCoh.Equivariant.actionGroupoid,
      GroupoidScheme.ofAction, Scheme.QCoh.Equivariant.obj, GroupoidScheme.QCoh.obj]
      using (inferInstance : IsIso (counitHom 𝒜 D))
  exact systemHom_isIso
    (Scheme.QCoh.Equivariant.actionGroupoid MultiplicativeGroup.group (GradedSpec.action 𝒜))
    (counit 𝒜 D)

end AlgebraicGeometry.GradedSpec.EquivariantSections
