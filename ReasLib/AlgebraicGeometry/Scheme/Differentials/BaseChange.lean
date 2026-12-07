module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.AffineExplicit
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor

/-!
# Base change of relative differentials on schemes

The canonical comparison from the pullback of relative differentials to the relative
differentials of a cartesian base change is an isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

section TensorProduct

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (R A B : CommRingCat.{u}) [Algebra R A] [Algebra R B]

/-- The base-changed ring in the literal tensor-product affine chart. -/
abbrev tensorBaseChangeRing := CommRingCat.of (B ⊗[R] A)

/-- The structure homomorphism of the base-changed affine chart. -/
abbrev tensorBaseChangeMap : B ⟶ tensorBaseChangeRing R A B :=
  CommRingCat.ofHom (algebraMap B (B ⊗[R] A))

/-- The projection homomorphism from the original affine chart. -/
abbrev tensorBaseChangeProjection : A ⟶ tensorBaseChangeRing R A B :=
  CommRingCat.ofHom (algebraMap A (B ⊗[R] A))

/-- The literal tensor product has the proved canonical pushout certificate. -/
theorem tensorBaseChange_isPushout : Algebra.IsPushout R B A (B ⊗[R] A) :=
  inferInstance

/-- The actual tensor-product equivalence from the ring differential owner. -/
def tensorBaseChangeLinearEquiv :
    (B ⊗[R] A) ⊗[A] KaehlerDifferential R A ≃ₗ[B ⊗[R] A]
      KaehlerDifferential B (B ⊗[R] A) :=
  KaehlerDifferential.tensorKaehlerEquiv R B A (B ⊗[R] A)

/-- The forward map sends `c ⊗ da` to `c • d(1 ⊗ a)`. -/
theorem tensorBaseChangeLinearEquiv_tmul_D (c : B ⊗[R] A) (a : A) :
    tensorBaseChangeLinearEquiv R A B (c ⊗ₜ[A] KaehlerDifferential.D R A a) =
      c • KaehlerDifferential.D B (B ⊗[R] A) (algebraMap A (B ⊗[R] A) a) :=
  KaehlerDifferential.tensorKaehlerEquiv_tmul_D R B A (B ⊗[R] A) c a

/-- The inverse sends `d(b ⊗ a)` to `(b ⊗ 1) ⊗ da`. -/
theorem tensorBaseChangeLinearEquiv_symm_D_tmul (b : B) (a : A) :
    (tensorBaseChangeLinearEquiv R A B).symm
        (KaehlerDifferential.D B (B ⊗[R] A) (b ⊗ₜ[R] a)) =
      algebraMap B (B ⊗[R] A) b ⊗ₜ[A] KaehlerDifferential.D R A a :=
  KaehlerDifferential.tensorKaehlerEquiv_symm_D_tmul R B A b a

set_option backward.isDefEq.respectTransparency false in
/-- Ring-level differential base change for the literal tensor product, bundled
in module categories. No scheme-level invertibility certificate is used. -/
def tensorBaseChangeModuleIso :
    (ModuleCat.extendScalars (tensorBaseChangeProjection R A B).hom).obj
      (CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap R A))) ≅
    CommRingCat.KaehlerDifferential (tensorBaseChangeMap R A B) := by
  change (ModuleCat.extendScalars (algebraMap A (B ⊗[R] A))).obj
    (letI := (algebraMap R A).toAlgebra
     ModuleCat.of A (KaehlerDifferential R A)) ≅
    (letI := (algebraMap B (B ⊗[R] A)).toAlgebra
     ModuleCat.of (B ⊗[R] A) (KaehlerDifferential B (B ⊗[R] A)))
  have hRA : (algebraMap R A).toAlgebra = ‹Algebra R A› := toAlgebra_algebraMap
  have hBT : (algebraMap B (B ⊗[R] A)).toAlgebra = (inferInstance : Algebra B (B ⊗[R] A)) :=
    toAlgebra_algebraMap
  rw [hRA, hBT]
  exact ModuleCat.ExtendScalars.tensorIso (R := A) (S := B ⊗[R] A)
      (ModuleCat.of A (KaehlerDifferential R A)) ≪≫
    (tensorBaseChangeLinearEquiv R A B).toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- Differential base-change data on a literal tensor-product affine chart. Both
arrows use the existing affine Omega and pullback/tilde owners and the proved
ring-level tensor-product equivalence. Transport to arbitrary cartesian schemes
and compatibility on overlapping charts are separate from this construction. -/
def tensorBaseChangeSheafIso :
    (Scheme.Modules.pullback (Spec.map (tensorBaseChangeProjection R A B))).obj
      Ω[(Spec.map (CommRingCat.ofHom (algebraMap R A))).toShHom] ≅
    Ω[(Spec.map (tensorBaseChangeMap R A B)).toShHom] :=
  (Scheme.Modules.pullback (Spec.map (tensorBaseChangeProjection R A B))).mapIso
      (affineOmegaIso (CommRingCat.ofHom (algebraMap R A))) ≪≫
    affinePullbackTildeIso (tensorBaseChangeProjection R A B)
      (CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap R A))) ≪≫
    (tilde.functor (tensorBaseChangeRing R A B)).mapIso
      (tensorBaseChangeModuleIso R A B) ≪≫
    (affineOmegaIso (tensorBaseChangeMap R A B)).symm

end TensorProduct

variable {X X' S S' : Scheme.{u}}
variable {f : X ⟶ S} {g : S' ⟶ S} {g' : X' ⟶ X} {f' : X' ⟶ S'}

/-- For a cartesian square of schemes, the canonical comparison from the pullback of
relative differentials to the relative differentials after base change is an isomorphism. -/
instance comparison_isIso_of_isPullback (hpb : IsPullback g' f' f g) :
    IsIso
      (RingedSpace.Hom.Differentials.comparison
        (hpb.toCommSq.map
          (Scheme.forgetToLocallyRingedSpace ⋙
            LocallyRingedSpace.forgetToSheafedSpace))) := sorry

end AlgebraicGeometry.Scheme.RelativeDifferentials
