module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.RingTheory.DualNumber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.DualNumber

/-!
# Dotted-arrow tangent spaces

This leaf identifies dual-number lifts of a point over a scheme morphism with
the relative-derivation model of its tangent space and transports the canonical
vector-space structure across that identification.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DualNumber

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A dotted tangent arrow at `x` over `f : X ⟶ S` is a morphism from the
dual-number spectrum to `X` whose closed point is `x` and whose composite with
`f` is the canonical dual-number point over `f x`. -/
def DottedTangentArrow {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :=
  { θ : Spec (CommRingCat.of ((X.residueField x)[ε])) ⟶ X //
    dualNumberPointInclusion x ≫ θ = X.fromSpecResidueField x ∧
      θ ≫ f = dualNumberToBasePoint f x ≫ S.fromSpecResidueField (f x) }

private theorem dottedTangentArrow_closedPoint
    {X S : Scheme.{u}} {f : X ⟶ S} {x : X} (θ : DottedTangentArrow f x) :
    θ.1 (IsLocalRing.closedPoint (CommRingCat.of ((X.residueField x)[ε]))) = x := by
  let q : (X.residueField x)[ε] →+* X.residueField x :=
    (TrivSqZeroExt.fstHom (X.residueField x) (X.residueField x)
      (X.residueField x)).toRingHom
  let hq : IsLocalHom q :=
    IsLocalHom.of_surjective q fun a ↦ ⟨TrivSqZeroExt.inl a, rfl⟩
  have hclosed :
      dualNumberPointInclusion x
          (IsLocalRing.closedPoint (CommRingCat.of (X.residueField x))) =
        IsLocalRing.closedPoint
          (CommRingCat.of ((X.residueField x)[ε])) := by
    simpa [dualNumberPointInclusion, q] using
      (@Spec_closedPoint (CommRingCat.of ((X.residueField x)[ε]))
        (CommRingCat.of (X.residueField x)) _ _ (CommRingCat.ofHom q) hq)
  have h := congrArg
    (fun g ↦ g (IsLocalRing.closedPoint (CommRingCat.of (X.residueField x)))) θ.2.1
  change θ.1 (IsLocalRing.closedPoint
    (CommRingCat.of ((X.residueField x)[ε]))) = x
  rw [Scheme.Hom.comp_apply, hclosed] at h
  exact h.trans (Scheme.fromSpecResidueField_apply x _)

private theorem dottedTangentArrow_stalkMap_spec
    {X S : Scheme.{u}} {f : X ⟶ S} {x : X} (θ : DottedTangentArrow f x)
    (h : θ.1 (IsLocalRing.closedPoint (CommRingCat.of ((X.residueField x)[ε]))) = x) :
    Spec.map ((X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫
      Scheme.stalkClosedPointTo θ.1) ≫ X.fromSpecStalk x = θ.1 := by
  rw [Spec.map_comp, Category.assoc, TopCat.Presheaf.stalkCongr_hom,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

private theorem dottedTangentArrow_stalkMap_fst
    {X S : Scheme.{u}} {f : X ⟶ S} {x : X} (θ : DottedTangentArrow f x)
    (h : θ.1 (IsLocalRing.closedPoint (CommRingCat.of ((X.residueField x)[ε]))) = x)
    (a : X.presheaf.stalk x) :
    (((X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫
      Scheme.stalkClosedPointTo θ.1) a).fst = X.residue x a := by
  have he :
      ((X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ Scheme.stalkClosedPointTo θ.1) ≫
        CommRingCat.ofHom
          (TrivSqZeroExt.fstHom (X.residueField x) (X.residueField x)
            (X.residueField x)).toRingHom = X.residue x := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc, dottedTangentArrow_stalkMap_spec θ h]
    exact θ.2.1
  exact congrArg (fun g ↦ g a) he

private theorem dottedTangentArrow_stalkMap_base
    {X S : Scheme.{u}} {f : X ⟶ S} {x : X} (θ : DottedTangentArrow f x)
    (h : θ.1 (IsLocalRing.closedPoint (CommRingCat.of ((X.residueField x)[ε]))) = x) :
    f.stalkMap x ≫ (X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫
      Scheme.stalkClosedPointTo θ.1 =
      S.residue (f x) ≫ CommRingCat.ofHom
        (algebraMap (S.residueField (f x)) ((X.residueField x)[ε])) := by
  apply Spec.map_injective
  apply (cancel_mono (S.fromSpecStalk (f x))).mp
  calc
    _ = (Spec.map ((X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫
        Scheme.stalkClosedPointTo θ.1) ≫ X.fromSpecStalk x) ≫ f := by
      rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
        Category.assoc]
    _ = θ.1 ≫ f := by rw [dottedTangentArrow_stalkMap_spec θ h]
    _ = dualNumberToBasePoint f x ≫ S.fromSpecResidueField (f x) := θ.2.2
    _ = _ := by
      rw [Spec.map_comp, Category.assoc]
      rfl

private theorem dottedTangentArrow_stalkMap_reconstruct
    {X : Scheme.{u}} {x : X}
    (φ : X.presheaf.stalk x ⟶ CommRingCat.of ((X.residueField x)[ε]))
    (hφ : IsLocalHom φ.hom)
    (h : (Spec.map φ ≫ X.fromSpecStalk x)
      (IsLocalRing.closedPoint (CommRingCat.of ((X.residueField x)[ε]))) = x) :
    (X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫
      Scheme.stalkClosedPointTo (Spec.map φ ≫ X.fromSpecStalk x) = φ := by
  have he := (SpecToEquivOfLocalRing X
    (CommRingCat.of ((X.residueField x)[ε]))).apply_symm_apply ⟨x, φ, hφ⟩
  obtain ⟨hp, he⟩ := SpecToEquivOfLocalRing_eq_iff.mp he
  change Scheme.stalkClosedPointTo (Spec.map φ ≫ X.fromSpecStalk x) =
    (X.presheaf.stalkCongr (.of_eq h)).hom ≫ φ at he
  rw [he]
  change (X.presheaf.stalkCongr (.of_eq h)).inv ≫
    (X.presheaf.stalkCongr (.of_eq h)).hom ≫ φ = φ
  simp

private theorem dottedTangentArrow_stalkMap_reconstruct_snd
    {X : Scheme.{u}} {x : X}
    (φ : X.presheaf.stalk x ⟶ CommRingCat.of ((X.residueField x)[ε]))
    (hφ : IsLocalHom φ.hom)
    (h : (Spec.map φ ≫ X.fromSpecStalk x)
      (IsLocalRing.closedPoint (CommRingCat.of ((X.residueField x)[ε]))) = x)
    (a : X.presheaf.stalk x) :
    (((X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫
      Scheme.stalkClosedPointTo (Spec.map φ ≫ X.fromSpecStalk x)) a).snd =
      (φ a).snd := by
  exact congrArg (fun ψ : X.presheaf.stalk x ⟶
    CommRingCat.of ((X.residueField x)[ε]) ↦ (ψ a).snd)
      (dottedTangentArrow_stalkMap_reconstruct φ hφ h)

/-- Dotted tangent arrows at `x` are canonically equivalent to relative
derivations from `𝒪_{X,x}` to `κ(x)` over `𝒪_{S,f(x)}`. -/
noncomputable def dottedTangentArrowEquiv {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    DottedTangentArrow f x ≃ tangentSpaceAt f x where
  toFun θ :=
    let p := SpecToEquivOfLocalRing X
      (CommRingCat.of ((X.residueField x)[ε])) θ.1
    let hp : p.1 = x := by exact dottedTangentArrow_closedPoint θ
    let φ : X.presheaf.stalk x →+* (X.residueField x)[ε] :=
      ((X.presheaf.stalkCongr (.of_eq hp.symm)).hom ≫ p.2.1).hom
    let algebraSource : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    let algebraResidue : Algebra (X.presheaf.stalk x) (X.residueField x) :=
      (X.residue x).hom.toAlgebra
    let algebraBaseResidue : Algebra (S.presheaf.stalk (f x)) (X.residueField x) :=
      ((X.residue x).hom.comp (f.stalkMap x).hom).toAlgebra
    @Derivation.mk (S.presheaf.stalk (f x)) (X.presheaf.stalk x)
      (X.residueField x) _ _ _ algebraSource
      (@Algebra.toModule (X.presheaf.stalk x) (X.residueField x) _ _ algebraResidue)
      (@Algebra.toModule (S.presheaf.stalk (f x)) (X.residueField x) _ _
        algebraBaseResidue)
      (@LinearMap.mk (S.presheaf.stalk (f x)) (S.presheaf.stalk (f x)) _ _
        (RingHom.id (S.presheaf.stalk (f x))) (X.presheaf.stalk x) (X.residueField x) _ _
        (@Algebra.toModule (S.presheaf.stalk (f x)) (X.presheaf.stalk x) _ _ algebraSource)
        (@Algebra.toModule (S.presheaf.stalk (f x)) (X.residueField x) _ _
          algebraBaseResidue)
        (@AddHom.mk (X.presheaf.stalk x) (X.residueField x) _ _
          (fun a ↦ (φ a).snd) (by
            intro a b
            simp [map_add]))
        (by
          intro r a
          have hb := congrArg (fun g ↦ g r) (dottedTangentArrow_stalkMap_base θ hp)
          change φ ((f.stalkMap x).hom r) =
            algebraMap (S.residueField (f x)) ((X.residueField x)[ε])
              (S.residue (f x) r) at hb
          change (φ ((f.stalkMap x).hom r * a)).snd =
            (X.residue x ((f.stalkMap x).hom r)) * (φ a).snd
          have hr0 : (φ ((f.stalkMap x).hom r)).snd = 0 := by
            rw [hb]
            rfl
          rw [map_mul]
          change (φ ((f.stalkMap x).hom r)).fst * (φ a).snd +
            (φ ((f.stalkMap x).hom r)).snd * (φ a).fst = _
          rw [show (φ ((f.stalkMap x).hom r)).fst = _ from
            dottedTangentArrow_stalkMap_fst θ hp _, hr0, zero_mul, add_zero]))
      (by simpa using congrArg TrivSqZeroExt.snd (map_one φ)) (by
        intro a b
        change (φ (a * b)).snd = X.residue x a * (φ b).snd +
          X.residue x b * (φ a).snd
        rw [map_mul]
        change (φ a).fst * (φ b).snd + (φ a).snd * (φ b).fst = _
        rw [show (φ a).fst = _ from dottedTangentArrow_stalkMap_fst θ hp a,
          show (φ b).fst = _ from dottedTangentArrow_stalkMap_fst θ hp b,
          mul_comm (φ a).snd])
  invFun d :=
    let φ : X.presheaf.stalk x →+* (X.residueField x)[ε] :=
      { toFun := fun a ↦ ⟨X.residue x a, d a⟩
        map_one' := by
          apply TrivSqZeroExt.ext
          · exact map_one (X.residue x).hom
          · letI : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
              (f.stalkMap x).hom.toAlgebra
            letI : Algebra (X.presheaf.stalk x) (X.residueField x) :=
              (X.residue x).hom.toAlgebra
            letI : Algebra (S.presheaf.stalk (f x)) (X.residueField x) :=
              ((X.residue x).hom.comp (f.stalkMap x).hom).toAlgebra
            exact d.map_one_eq_zero
        map_mul' := by
          intro a b
          apply TrivSqZeroExt.ext
          · exact map_mul (X.residue x).hom a b
          · letI : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
              (f.stalkMap x).hom.toAlgebra
            letI : Algebra (X.presheaf.stalk x) (X.residueField x) :=
              (X.residue x).hom.toAlgebra
            letI : Algebra (S.presheaf.stalk (f x)) (X.residueField x) :=
              ((X.residue x).hom.comp (f.stalkMap x).hom).toAlgebra
            have hd := d.leibniz a b
            change d (a * b) = X.residue x a * d b + X.residue x b * d a at hd
            change d (a * b) = X.residue x a * d b + d a * X.residue x b
            simpa only [mul_comm] using hd
        map_zero' := by
          apply TrivSqZeroExt.ext
          · exact map_zero (X.residue x).hom
          · letI : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
              (f.stalkMap x).hom.toAlgebra
            letI : Algebra (X.presheaf.stalk x) (X.residueField x) :=
              (X.residue x).hom.toAlgebra
            letI : Algebra (S.presheaf.stalk (f x)) (X.residueField x) :=
              ((X.residue x).hom.comp (f.stalkMap x).hom).toAlgebra
            exact d.map_zero
        map_add' := by
          intro a b
          apply TrivSqZeroExt.ext
          · exact map_add (X.residue x).hom a b
          · letI : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
              (f.stalkMap x).hom.toAlgebra
            letI : Algebra (X.presheaf.stalk x) (X.residueField x) :=
              (X.residue x).hom.toAlgebra
            letI : Algebra (S.presheaf.stalk (f x)) (X.residueField x) :=
              ((X.residue x).hom.comp (f.stalkMap x).hom).toAlgebra
            exact d.map_add a b }
    let θ := (SpecToEquivOfLocalRing X
      (CommRingCat.of ((X.residueField x)[ε]))).symm
        ⟨x, ⟨CommRingCat.ofHom φ, by
          constructor
          intro a ha
          apply (IsLocalRing.residue_ne_zero_iff_isUnit a).mp
          exact (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp ha).ne_zero⟩⟩
    ⟨θ, by
      change dualNumberPointInclusion x ≫
        (Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x) =
          X.fromSpecResidueField x
      rw [dualNumberPointInclusion, ← Spec.map_comp_assoc]
      rfl, by
      change (Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x) ≫ f = _
      rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
        ← Category.assoc, ← Spec.map_comp]
      have hb : f.stalkMap x ≫ CommRingCat.ofHom φ =
          S.residue (f x) ≫ CommRingCat.ofHom
            (algebraMap (S.residueField (f x)) ((X.residueField x)[ε])) := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro r
        apply TrivSqZeroExt.ext
        · exact congrArg (fun g ↦ g r) (Scheme.residue_residueFieldMap f x).symm
        · letI : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
            (f.stalkMap x).hom.toAlgebra
          letI : Algebra (X.presheaf.stalk x) (X.residueField x) :=
            (X.residue x).hom.toAlgebra
          letI : Algebra (S.presheaf.stalk (f x)) (X.residueField x) :=
            ((X.residue x).hom.comp (f.stalkMap x).hom).toAlgebra
          change d ((f.stalkMap x).hom r) = 0
          exact d.map_algebraMap r
      refine (congrArg (fun ψ : S.presheaf.stalk (f x) ⟶
        CommRingCat.of ((X.residueField x)[ε]) ↦
          Spec.map ψ ≫ S.fromSpecStalk (f x)) hb).trans ?_
      rw [Spec.map_comp, Category.assoc]
      rfl⟩
  left_inv := by
    intro θ
    apply Subtype.ext
    refine Eq.trans ?_
      (dottedTangentArrow_stalkMap_spec θ (dottedTangentArrow_closedPoint θ))
    apply congrArg (fun ψ : X.presheaf.stalk x ⟶
      CommRingCat.of ((X.residueField x)[ε]) ↦ Spec.map ψ ≫ X.fromSpecStalk x)
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · exact (dottedTangentArrow_stalkMap_fst θ (dottedTangentArrow_closedPoint θ) a).symm
    · rfl
  right_inv := by
    intro d
    apply DFunLike.ext
    intro a
    change TrivSqZeroExt.snd (R := X.residueField x) (M := X.residueField x) _ = d a
    erw [dottedTangentArrow_stalkMap_reconstruct_snd (X := X) (x := x)]
    · rfl
    · constructor
      intro b hb
      apply (IsLocalRing.residue_ne_zero_iff_isUnit b).mp
      exact (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hb).ne_zero
    · erw [Scheme.Hom.comp_apply]
      refine (congrArg (fun y ↦ X.fromSpecStalk x y) ?_).trans
        (Scheme.fromSpecStalk_closedPoint (x := x))
      refine @Spec_closedPoint _ _ _ _ _ ?_
      constructor
      intro b hb
      apply (IsLocalRing.residue_ne_zero_iff_isUnit b).mp
      exact (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hb).ne_zero

/-- The additive commutative group structure on dotted tangent arrows obtained
from their canonical equivalence with relative derivations. -/
noncomputable instance dottedTangentArrowAddCommGroup
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    AddCommGroup (DottedTangentArrow f x) :=
  (dottedTangentArrowEquiv f x).addCommGroup

/-- The residue-field module structure on dotted tangent arrows obtained from
their canonical equivalence with the relative tangent space. -/
@[stacks 0B2B, instance]
noncomputable instance dottedTangentArrowModule
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    Module (X.residueField x) (DottedTangentArrow f x) :=
  Equiv.module (X.residueField x) (dottedTangentArrowEquiv f x)

/-- The canonical identification of dotted tangent arrows with relative
derivations is linear over the residue field. -/
noncomputable def dottedTangentArrowLinearEquiv
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    DottedTangentArrow f x ≃ₗ[X.residueField x] tangentSpaceAt f x :=
  Equiv.linearEquiv (X.residueField x) (dottedTangentArrowEquiv f x)

end AlgebraicGeometry.Scheme.Hom
