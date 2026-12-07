module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Functor
public import Mathlib.RingTheory.GradedAlgebra.RingHom

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.Limits
open SheafOfModules.RingedSite
open scoped DirectSum
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj
variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The scheme over `S` obtained by viewing a Zariski open of an object of `X_étale` as an
open subscheme. -/
def openImmersionOver (U : smallEtaleSite X) (W : U.left.left.Opens) : Over S :=
  Over.mk (W.ι ≫ U.left.hom)

/-- The structure morphism of `openImmersionOver U W` is the open immersion followed by the
structure morphism of `U`. -/
theorem openImmersionOver_hom (U : smallEtaleSite X) (W : U.left.left.Opens) :
    (openImmersionOver U W).hom = W.ι ≫ U.left.hom :=
  sorry

/-- The open immersion of a Zariski open of `U`, as a morphism of schemes over `S`. -/
def openImmersionMap (U : smallEtaleSite X) (W : U.left.left.Opens) :
    openImmersionOver U W ⟶ U.left :=
  Over.homMk W.ι

/-- The underlying scheme morphism of `openImmersionMap U W` is the open immersion `W.ι`. -/
theorem openImmersionMap_left (U : smallEtaleSite X) (W : U.left.left.Opens) :
    (openImmersionMap U W).left = W.ι :=
  sorry

/-- The open immersion of a Zariski open of `U`, as a morphism of algebraic spaces over `S`. -/
def openImmersionι (U : smallEtaleSite X) (W : U.left.left.Opens) :
    ofOver (openImmersionOver U W) ⟶ ofOver U.left :=
  ofOverMap (openImmersionMap U W)

/-- `openImmersionι U W` is `ofOverMap` of the over-morphism induced by the open immersion. -/
theorem openImmersionι_eq (U : smallEtaleSite X) (W : U.left.left.Opens) :
    openImmersionι U W = ofOverMap (openImmersionMap U W) :=
  sorry

/-- The structure morphism of a Zariski open of `U` is étale as a morphism of algebraic
spaces into `X`. -/
instance etale_openImmersion_comp (U : smallEtaleSite X) (W : U.left.left.Opens) :
    Etale (openImmersionι U W ≫ U.hom) :=
  sorry

/-- The object of `X_étale` associated to a Zariski open of the underlying scheme of `U`. -/
def openImmersionSite (U : smallEtaleSite X) (W : U.left.left.Opens) : smallEtaleSite X :=
  MorphismProperty.CostructuredArrow.mk ⊤ (openImmersionι U W ≫ U.hom)
    (etale_openImmersion_comp U W)

/-- The structure morphism of `openImmersionSite U W` is the composite of the open immersion
with `U.hom`. -/
theorem openImmersionSite_hom (U : smallEtaleSite X) (W : U.left.left.Opens) :
    (openImmersionSite U W).hom = openImmersionι U W ≫ U.hom :=
  sorry

/-! The section ring is formed before choosing any small graded-ring model. -/
namespace EtaleSectionRing

variable (𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X))
    (U : smallEtaleSite X)

/-- The actual nonnegative homogeneous sections on an object of the étale site. -/
abbrev degree (n : ℕ) : Type (u + 1) := (𝒜 (Int.ofNat n)).val.obj (op U)

/-- The direct sum of the actual homogeneous sections, without any universe shrinking. -/
abbrev ring : Type (u + 1) := ⨁ n : ℕ, degree 𝒜 U n

instance instGOne : GradedMonoid.GOne (degree 𝒜 U) where
  one := 𝒜.one (op U)

instance instGNonUnitalNonAssocSemiring :
    DirectSum.GNonUnitalNonAssocSemiring (degree 𝒜 U) where
  mul := fun {m n} x y ↦ 𝒜.mul (op U) (m : ℤ) (n : ℤ) x y
  mul_zero := sorry
  zero_mul := sorry
  mul_add := sorry
  add_mul := sorry

instance instGMonoid : GradedMonoid.GMonoid (degree 𝒜 U) where
  toGMul := inferInstance
  toGOne := inferInstance
  one_mul := sorry
  mul_one := sorry
  mul_assoc := sorry
  gnpow_zero' := sorry
  gnpow_succ' := sorry

instance instGSemiring : DirectSum.GSemiring (degree 𝒜 U) :=
  { (inferInstance : DirectSum.GNonUnitalNonAssocSemiring (degree 𝒜 U)),
    (inferInstance : GradedMonoid.GMonoid (degree 𝒜 U)) with
    natCast := fun n ↦ n • 𝒜.one (op U)
    natCast_zero := sorry
    natCast_succ := sorry }

instance instGRing : DirectSum.GRing (degree 𝒜 U) :=
  { (inferInstance : DirectSum.GSemiring (degree 𝒜 U)) with
    intCast := fun z ↦ z • 𝒜.one (op U)
    intCast_ofNat := sorry
    intCast_negSucc_ofNat := sorry }

/-- The ring restriction is the finite-sum extension of the actual sheaf restrictions. -/
def restrict {U U' : smallEtaleSite X} (f : U ⟶ U') : ring 𝒜 U' →+* ring 𝒜 U :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (degree 𝒜 U) n).comp
      (((𝒜 (n : ℤ)).val.map f.op).hom.toAddMonoidHom)) sorry sorry

/-- Ring restriction on a homogeneous section is precisely sheaf restriction. -/
@[simp] theorem restrict_of {U U' : smallEtaleSite X} (f : U ⟶ U')
    (n : ℕ) (x : degree 𝒜 U' n) :
    restrict 𝒜 f (DirectSum.of (degree 𝒜 U') n x) =
      DirectSum.of (degree 𝒜 U) n (((𝒜 (n : ℤ)).val.map f.op).hom x) :=
  DirectSum.toSemiring_of _ _ _ _ _

end EtaleSectionRing

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
