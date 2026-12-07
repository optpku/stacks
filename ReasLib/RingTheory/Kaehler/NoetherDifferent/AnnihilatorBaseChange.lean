module

public import Mathlib.LinearAlgebra.Isomorphisms
public import ReasLib.LinearAlgebra.TensorProduct.RightModule
public import ReasLib.RingTheory.Kaehler.NoetherDifferent.OpenImmersion

@[expose] public section

open AlgebraicGeometry
open scoped TensorProduct TensorProduct.Right

universe u v

namespace KaehlerDifferential

/-- The image of an element annihilating the diagonal ideal continues to annihilate
the diagonal ideal after extension along an affine open immersion. -/
theorem map_mem_annihilatorOfOpenImmersion
    (A : Type u) (B' B : Type v)
    [CommRing A] [CommRing B'] [CommRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (ξ : (ideal A B').annihilator) :
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B' B)
        (IsScalarTower.toAlgHom A B' B) ξ.1 ∈
      (ideal A B).annihilator := by
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (IsScalarTower.toAlgHom A B' B).toRingHom)) := h_open
  rw [annihilator_eq_map_of_isOpenImmersion (IsScalarTower.toAlgHom A B' B)]
  exact Ideal.mem_map_of_mem _ ξ.2

/-- The scalar-extension map from the annihilator of a diagonal ideal to the
annihilator after an affine open immersion. -/
noncomputable def annihilatorBaseChange
    (A : Type u) (B' B : Type v)
    [CommRing A] [CommRing B'] [CommRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B)))) :
    (ideal A B').annihilator ⊗[B'] B →ₗ[B] (ideal A B).annihilator where
  toFun η :=
    _root_.TensorProduct.lift
      (LinearMap.mk₂ B' (fun ξ c ↦ c •
          (⟨Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B' B)
              (IsScalarTower.toAlgHom A B' B) ξ.1,
            map_mem_annihilatorOfOpenImmersion A B' B h_open ξ⟩ :
            (ideal A B).annihilator))
        (by
          intro ξ ζ c
          apply Subtype.ext
          simp [map_add, smul_add])
        (by
          intro a ξ c
          apply Subtype.ext
          have hmap : ∀ z : B' ⊗[A] B',
              Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B' B)
                  (IsScalarTower.toAlgHom A B' B) (a • z) =
                (algebraMap B' B a) •
                  Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B' B)
                    (IsScalarTower.toAlgHom A B' B) z := by
            intro z
            induction z using TensorProduct.induction_on with
            | zero => simp
            | tmul x y => simp [Algebra.smul_def]
            | add x y hx hy => simp [smul_add, hx, hy]
          change c • (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B' B)
            (IsScalarTower.toAlgHom A B' B) (a • ξ.1)) =
            a • c • (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B' B)
              (IsScalarTower.toAlgHom A B' B) ξ.1)
          rw [hmap, IsScalarTower.algebraMap_smul, smul_comm])
        (by
          intro ξ c d
          exact add_smul c d _)
        (by
          intro a ξ c
          exact smul_assoc a c _))
      η
  map_add' := by
    intro η θ
    exact map_add _ η θ
  map_smul' := by
    intro c η
    induction η using TensorProduct.induction_on with
    | zero => simp
    | tmul ξ d =>
      rw [TensorProduct.Right.smul_tmul]
      simp [smul_smul]
    | add η θ hη hθ =>
      simp only [smul_add, map_add, hη, hθ]

/-- The annihilator base-change map sends a pure tensor to the corresponding
scalar multiple of its image in `B ⊗[A] B`. -/
theorem annihilatorBaseChange_tmul
    (A : Type u) (B' B : Type v)
    [CommRing A] [CommRing B'] [CommRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (ξ : (ideal A B').annihilator) (c : B) :
    annihilatorBaseChange A B' B h_open (ξ ⊗ₜ[B'] c) = c •
      (⟨Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B' B)
          (IsScalarTower.toAlgHom A B' B) ξ.1,
        map_mem_annihilatorOfOpenImmersion A B' B h_open ξ⟩ :
        (ideal A B).annihilator) := by
  simp [annihilatorBaseChange]

/-- On the annihilator of the diagonal ideal, multiplication by a tensor factors
through the multiplication map to the algebra. -/
private theorem mul_annihilator_eq_smul
    (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    (ξ : (ideal A B).annihilator) (z : B ⊗[A] B) :
    z * ξ.1 = Algebra.TensorProduct.lmul' A z • ξ.1 := by
  have hz : z - Algebra.TensorProduct.lmul' A z ⊗ₜ[A] (1 : B) ∈ ideal A B := by
    simp [RingHom.mem_ker]
  have h := Submodule.mem_annihilator.mp ξ.2 _ hz
  change ξ.1 * (z - Algebra.TensorProduct.lmul' A z ⊗ₜ[A] (1 : B)) = 0 at h
  rw [mul_sub, sub_eq_zero] at h
  calc
    z * ξ.1 = ξ.1 * z := mul_comm _ _
    _ = ξ.1 * (Algebra.TensorProduct.lmul' A z ⊗ₜ[A] (1 : B)) := h
    _ = Algebra.TensorProduct.lmul' A z • ξ.1 := by
      simp [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, mul_comm]

/-- The annihilator comparison is surjective: ideal extension is already generated
using scalars from the target algebra, since the diagonal ideal acts trivially. -/
theorem annihilatorBaseChange_surjective
    (A : Type u) (B' B : Type v)
    [CommRing A] [CommRing B'] [CommRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B)))) :
    Function.Surjective (annihilatorBaseChange A B' B h_open) := by
  let f := annihilatorBaseChange A B' B h_open
  let J : Ideal (B ⊗[A] B) :=
    { carrier := {z | ∃ η, (f η).1 = z}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro x y ⟨η, rfl⟩ ⟨θ, rfl⟩
        exact ⟨η + θ, by simp⟩
      smul_mem' := by
        rintro z x ⟨η, rfl⟩
        refine ⟨Algebra.TensorProduct.lmul' A z • η, ?_⟩
        rw [map_smul]
        change Algebra.TensorProduct.lmul' A z • (f η).1 = z * (f η).1
        exact (mul_annihilator_eq_smul A B (f η) z).symm }
  have hJ : Ideal.map
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B' B)
        (IsScalarTower.toAlgHom A B' B)).toRingHom
      (ideal A B').annihilator ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro ξ hξ
    refine ⟨(⟨ξ, hξ⟩ : (ideal A B').annihilator) ⊗ₜ[B'] (1 : B), ?_⟩
    simp [f, annihilatorBaseChange_tmul]
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (IsScalarTower.toAlgHom A B' B).toRingHom)) := h_open
  intro ξ
  have hξ : ξ.1 ∈ J := hJ (by
    rw [← annihilator_eq_map_of_isOpenImmersion (IsScalarTower.toAlgHom A B' B)]
    exact ξ.2)
  obtain ⟨η, hη⟩ := hξ
  exact ⟨η, Subtype.ext hη⟩

/-- The quotient-valued inverse to annihilator base change, obtained from an arbitrary
preimage whose quotient class is independent of the choice. -/
noncomputable def annihilatorDescent
    (A : Type u) (B' B : Type v)
    [CommRing A] [CommRing B'] [CommRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B)))) :
    (ideal A B).annihilator →ₗ[B]
      (((ideal A B').annihilator ⊗[B'] B) ⧸
        LinearMap.ker (annihilatorBaseChange A B' B h_open)) where
  toFun ξ :=
    (LinearMap.ker (annihilatorBaseChange A B' B h_open)).mkQ
      (Function.invFun (annihilatorBaseChange A B' B h_open) ξ)
  map_add' := by
    intro ξ ζ
    let f := annihilatorBaseChange A B' B h_open
    have hf := annihilatorBaseChange_surjective A B' B h_open
    change Submodule.Quotient.mk (Function.invFun f (ξ + ζ)) =
      Submodule.Quotient.mk (Function.invFun f ξ) +
        Submodule.Quotient.mk (Function.invFun f ζ)
    rw [← Submodule.Quotient.mk_add]
    apply (Submodule.Quotient.eq _).2
    change f (_ - _) = 0
    rw [map_sub, map_add, Function.invFun_eq (hf (ξ + ζ)),
      Function.invFun_eq (hf ξ), Function.invFun_eq (hf ζ), sub_self]
  map_smul' := by
    intro c ξ
    let f := annihilatorBaseChange A B' B h_open
    have hf := annihilatorBaseChange_surjective A B' B h_open
    change Submodule.Quotient.mk (Function.invFun f (c • ξ)) =
      c • Submodule.Quotient.mk (Function.invFun f ξ)
    rw [← Submodule.Quotient.mk_smul]
    apply (Submodule.Quotient.eq _).2
    change f (_ - _) = 0
    rw [map_sub, map_smul, Function.invFun_eq (hf (c • ξ)),
      Function.invFun_eq (hf ξ), sub_self]

/-- An element obtained by base change descends to its canonical class modulo the
kernel of the annihilator base-change map. -/
theorem annihilatorDescent_baseChange
    (A : Type u) (B' B : Type v)
    [CommRing A] [CommRing B'] [CommRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (η : (ideal A B').annihilator ⊗[B'] B) :
    annihilatorDescent A B' B h_open
        (annihilatorBaseChange A B' B h_open η) =
      (LinearMap.ker (annihilatorBaseChange A B' B h_open)).mkQ η := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk η
  apply (Submodule.Quotient.eq _).2
  change annihilatorBaseChange A B' B h_open
    (Function.invFun (annihilatorBaseChange A B' B h_open)
      (annihilatorBaseChange A B' B h_open η) - η) = 0
  rw [map_sub, Function.invFun_eq
    (f := annihilatorBaseChange A B' B h_open) ⟨η, rfl⟩, sub_self]

/-- The quotient by the kernel of annihilator base change is linearly equivalent to
the annihilator after extension along the affine open immersion. -/
noncomputable def annihilatorBaseChangeEquiv
    (A : Type u) (B' B : Type v)
    [CommRing A] [CommRing B'] [CommRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B)))) :
    (((ideal A B').annihilator ⊗[B'] B) ⧸
      LinearMap.ker (annihilatorBaseChange A B' B h_open)) ≃ₗ[B]
        (ideal A B).annihilator :=
  LinearEquiv.ofLinear
    ((LinearMap.ker (annihilatorBaseChange A B' B h_open)).liftQ
      (annihilatorBaseChange A B' B h_open) le_rfl)
    (annihilatorDescent A B' B h_open) (by
      apply LinearMap.ext
      intro ξ
      change annihilatorBaseChange A B' B h_open
        (Function.invFun (annihilatorBaseChange A B' B h_open) ξ) = ξ
      exact Function.invFun_eq (annihilatorBaseChange_surjective A B' B h_open ξ)) (by
      ext η
      exact annihilatorDescent_baseChange A B' B h_open η)

/-- The inverse annihilator comparison sends the image of a scalar-extended element
to its class modulo the kernel. -/
theorem annihilatorBaseChangeEquiv_symm_apply
    (A : Type u) (B' B : Type v)
    [CommRing A] [CommRing B'] [CommRing B]
    [Algebra A B'] [Algebra B' B] [Algebra A B] [IsScalarTower A B' B]
    [Module.Finite A B']
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B' B))))
    (η : (ideal A B').annihilator ⊗[B'] B) :
    (annihilatorBaseChangeEquiv A B' B h_open).symm
        (annihilatorBaseChange A B' B h_open η) =
      (LinearMap.ker (annihilatorBaseChange A B' B h_open)).mkQ η := by
  exact annihilatorDescent_baseChange A B' B h_open η

end KaehlerDifferential
