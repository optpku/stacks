module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Tactic.TFAE
public import Mathlib.Tactic.TFAE

/-!
# Finite Presentation and Tensor Products of Families

This file characterizes finitely presented modules by the canonical comparison
from tensoring a product to the product of the tensor products.  The forward
surjectivity API is stated over commutative semirings and with independent
universes. The finite-presentation bijectivity API requires commutative rings:
over semirings, finite generation of the presentation's kernel does not
control its relation congruence.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace TensorProduct

section Naturality

variable {R : Type u} [CommSemiring R]
variable {X : Type v} [AddCommMonoid X] [Module R X]
variable {Y : Type w} [AddCommMonoid Y] [Module R Y]

/-- The product comparison map is natural in its left tensor factor. -/
theorem piRightHom_rTensor_apply (f : X →ₗ[R] Y) {A : Type*} {Q : A → Type x}
    [∀ a, AddCommMonoid (Q a)] [∀ a, Module R (Q a)] (t : X ⊗[R] (∀ a, Q a)) :
    piRightHom R R Y Q (f.rTensor (∀ a, Q a) t) =
      fun a ↦ f.rTensor (Q a) ((piRightHom R R X Q t) a) := by
  induction t using TensorProduct.induction_on with
  | zero => ext a; simp
  | add t₁ t₂ ih₁ ih₂ =>
      ext a
      simp [ih₁, ih₂]
  | tmul x q =>
      ext a
      simp [TensorProduct.piRightHom_tmul]

/-- The scalar-family comparison map is natural in its left tensor factor. -/
theorem piScalarRightHom_rTensor_apply (f : X →ₗ[R] Y) (A : Type*)
    (t : X ⊗[R] (A → R)) :
    piScalarRightHom R R Y A (f.rTensor (A → R) t) =
      fun a ↦ f ((piScalarRightHom R R X A t) a) := by
  induction t using TensorProduct.induction_on with
  | zero => ext a; simp
  | add t₁ t₂ ih₁ ih₂ =>
      ext a
      simp [ih₁, ih₂]
  | tmul x q =>
      ext a
      simp [TensorProduct.piScalarRightHom_tmul]

end Naturality

/-- Tensoring a finite free module commutes with arbitrary products. -/
theorem piRightHom_bijective_fin {R : Type u} [CommSemiring R] (n : ℕ)
    {A : Type w} (Q : A → Type x) [∀ a, AddCommMonoid (Q a)] [∀ a, Module R (Q a)] :
    Function.Bijective (piRightHom R R (Fin n → R) Q) := by
  let e (a : A) := piLeft R (Q a) (fun _ : Fin n ↦ R) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ ↦ TensorProduct.lid R (Q a))
  let E := piLeft R (∀ a, Q a) (fun _ : Fin n ↦ R) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ ↦ TensorProduct.lid R (∀ a, Q a))
  have h (z : (Fin n → R) ⊗[R] (∀ a, Q a)) (a : A) (i : Fin n) :
      e a (piRightHom R R (Fin n → R) Q z a) i = E z i a := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp [hz, hz']
    | tmul r q => simp [e, E, piLeft, piRight_apply, piRightHom_tmul]
  constructor
  · intro z z' hz
    apply E.injective
    funext i a
    rw [← h, ← h, hz]
  · intro y
    refine ⟨E.symm (fun i a ↦ e a (y a) i), ?_⟩
    funext a
    apply (e a).injective
    funext i
    rw [h]
    simp

/-- Replacing a scalar copy by a linearly equivalent module preserves both
surjectivity and bijectivity of the comparison map. -/
theorem piRightHom_scalar_iff {R : Type u} [CommSemiring R]
    {M : Type v} [AddCommMonoid M] [Module R M] (A : Type w)
    {S : Type x} [AddCommMonoid S] [Module R S] (e : S ≃ₗ[R] R) :
    (Function.Surjective (piRightHom R R M (fun _ : A ↦ S)) ↔
      Function.Surjective (piScalarRightHom R R M A)) ∧
    (Function.Bijective (piRightHom R R M (fun _ : A ↦ S)) ↔
      Function.Bijective (piScalarRightHom R R M A)) := by
  let E := TensorProduct.congr (LinearEquiv.refl R M)
    (LinearEquiv.piCongrRight (fun _ : A ↦ e))
  let D := LinearEquiv.piCongrRight (fun _ : A ↦
    TensorProduct.congr (LinearEquiv.refl R M) e ≪≫ₗ TensorProduct.rid R M)
  have h : (piScalarRightHom R R M A) ∘ E =
      D ∘ (piRightHom R R M (fun _ : A ↦ S)) := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simpa only [Function.comp_apply, map_add] using congrArg₂ (· + ·) hz hz'
    | tmul m q =>
        ext a
        simp [E, D, piScalarRightHom_tmul]
  constructor
  · rw [← Function.Surjective.of_comp_iff' D.bijective, ← h]
    exact Function.Surjective.of_comp_iff _ E.surjective
  · rw [← Function.Bijective.of_comp_iff' D.bijective, ← h]
    exact Function.Bijective.of_comp_iff _ E.bijective

end TensorProduct

namespace Module.Finite

/-- A finite module maps onto every product of its coordinatewise tensor
products. -/
theorem piRightHom_surjective {R : Type u} [CommSemiring R]
    {M : Type v} [AddCommMonoid M] [Module R M] [Module.Finite R M]
    {A : Type w} (Q : A → Type x) [∀ a, AddCommMonoid (Q a)] [∀ a, Module R (Q a)] :
    Function.Surjective (TensorProduct.piRightHom R R M Q) := by
  classical
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  intro y
  choose z hz using fun a ↦ LinearMap.rTensor_surjective (Q a) hf (y a)
  obtain ⟨t, ht⟩ := TensorProduct.piRightHom_bijective_fin n Q |>.surjective z
  refine ⟨f.rTensor (∀ a, Q a) t, ?_⟩
  rw [TensorProduct.piRightHom_rTensor_apply, ht]
  exact funext hz

/-- A finite module maps onto the product indexed by any scalar-valued family. -/
theorem piScalarRightHom_surjective {R : Type u} [CommSemiring R]
    {M : Type v} [AddCommMonoid M] [Module R M] [Module.Finite R M]
    (A : Type w) :
    Function.Surjective (TensorProduct.piScalarRightHom R R M A) := by
  intro y
  let e := TensorProduct.rid R M
  have hrel (z : M ⊗[R] (A → R)) :
      (fun a ↦ e ((TensorProduct.piRightHom R R M (fun _ : A ↦ R) z) a)) =
        TensorProduct.piScalarRightHom R R M A z := by
    induction z using TensorProduct.induction_on with
    | zero => ext a; simp
    | add z₁ z₂ ih₁ ih₂ =>
        ext a
        rw [map_add, map_add]
        simp only [Pi.add_apply]
        rw [map_add, congrFun ih₁ a, congrFun ih₂ a]
    | tmul m q =>
        ext a
        simp [e, TensorProduct.piRightHom_tmul, TensorProduct.piScalarRightHom_tmul,
          TensorProduct.rid_tmul]
  obtain ⟨z, hz⟩ :=
    piRightHom_surjective (R := R) (M := M) (Q := fun _ : A ↦ R)
      (fun a ↦ e.symm (y a))
  refine ⟨z, ?_⟩
  rw [← hrel z]
  funext a
  rw [congrFun hz a]
  simp

/-- Surjectivity on a universe-lifted diagonal family detects finite generation. -/
theorem of_piScalarRightHom_surjective {R : Type u} [CommSemiring R]
    {M : Type v} [AddCommMonoid M] [Module R M]
    (h : Function.Surjective
      (TensorProduct.piScalarRightHom R R M (ULift.{max u w} M))) :
    Module.Finite R M := by
  obtain ⟨t, ht⟩ := h (fun m ↦ m.down)
  have hfinite (z : M ⊗[R] (ULift.{max u w} M → R)) :
      ∃ S : Submodule R M, S.FG ∧
        ∀ a, TensorProduct.piScalarRightHom R R M (ULift.{max u w} M) z a ∈ S := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨⊥, Submodule.fg_bot, by simp⟩
    | tmul m q =>
        refine ⟨Submodule.span R {m}, Submodule.fg_span_singleton m, ?_⟩
        intro a
        simpa using (Submodule.span R {m}).smul_mem (q a)
          (Submodule.subset_span (by simp : m ∈ ({m} : Set M)))
    | add z z' hz hz' =>
        obtain ⟨S, hS, hz⟩ := hz
        obtain ⟨T, hT, hz'⟩ := hz'
        refine ⟨S ⊔ T, hS.sup hT, ?_⟩
        intro a
        simpa using (S ⊔ T).add_mem
          (Submodule.mem_sup_left (hz a)) (Submodule.mem_sup_right (hz' a))
  obtain ⟨S, hS, hmem⟩ := hfinite t
  have htop : S = ⊤ := by
    apply top_unique
    intro m _
    simpa [ht] using hmem (ULift.up m)
  exact ⟨htop ▸ hS⟩

/-- Finite generation is equivalent to surjectivity of every tensor-product
comparison map into a product. -/
theorem iff_piRightHom_surjective {R : Type u} [CommSemiring R]
    {M : Type v} [AddCommMonoid M] [Module R M] :
    Module.Finite R M ↔
      ∀ (A : Type (max u v w)) (Q : A → Type (max u x))
          [∀ a, AddCommMonoid (Q a)] [∀ a, Module R (Q a)],
        Function.Surjective (TensorProduct.piRightHom R R M Q) := by
  constructor
  · intro h
    letI := h
    exact fun A Q _ _ ↦ piRightHom_surjective Q
  · intro h
    apply of_piScalarRightHom_surjective.{u, v, w}
    exact (TensorProduct.piRightHom_scalar_iff (M := M) (ULift.{max u w} M)
      (ULift.moduleEquiv (R := R) (M := R) : ULift.{x} R ≃ₗ[R] R)).1.mp
        (h _ (fun _ ↦ ULift.{x} R))

/-- Finite generation can be tested using only scalar-valued product
comparison maps. -/
theorem iff_piScalarRightHom_surjective {R : Type u} [CommSemiring R]
    {M : Type v} [AddCommMonoid M] [Module R M] :
    Module.Finite R M ↔
      ∀ A : Type (max u v w),
        Function.Surjective (TensorProduct.piScalarRightHom R R M A) := by
  constructor
  · intro h
    letI := h
    exact fun A ↦ piScalarRightHom_surjective A
  · intro h
    exact of_piScalarRightHom_surjective (h (ULift.{max u w} M))

/-- Finite generation is equivalent to
surjectivity of the product comparison map for arbitrary families, constant
families, or scalar-valued families. -/
@[stacks 059J]
theorem tfae_piRightHom_surjective {R : Type u} [CommSemiring R]
    {M : Type v} [AddCommMonoid M] [Module R M] :
    List.TFAE
      [ Module.Finite R M,
        ∀ (A : Type (max u v w)) (Q : A → Type (max u x))
            [∀ a, AddCommMonoid (Q a)] [∀ a, Module R (Q a)],
          Function.Surjective (TensorProduct.piRightHom R R M Q),
        ∀ (A : Type (max u v w)) (Q : Type (max u x))
            [AddCommMonoid Q] [Module R Q],
          Function.Surjective (TensorProduct.piRightHom R R M (fun _ : A ↦ Q)),
        ∀ A : Type (max u v w),
          Function.Surjective (TensorProduct.piScalarRightHom R R M A) ] := by
  tfae_have 1 → 2 := iff_piRightHom_surjective.mp
  tfae_have 2 → 3 := fun h A Q _ _ ↦ h A (fun _ ↦ Q)
  tfae_have 3 → 4 := by
    intro h A
    exact (TensorProduct.piRightHom_scalar_iff (M := M) A
      (ULift.moduleEquiv (R := R) (M := R) : ULift.{x} R ≃ₗ[R] R)).1.mp
      (h A (ULift.{x} R))
  tfae_have 4 → 1 := iff_piScalarRightHom_surjective.mpr
  tfae_finish

end Module.Finite

namespace Module.FinitePresentation

section Ring

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

/-- A finitely presented module commutes with arbitrary products under tensor
product. -/
theorem piRightHom_bijective [Module.FinitePresentation R M]
    {A : Type w} (Q : A → Type x) [∀ a, AddCommMonoid (Q a)] [∀ a, Module R (Q a)] :
    Function.Bijective (TensorProduct.piRightHom R R M Q) := by
  classical
  letI := Module.addCommMonoidToAddCommGroup R (M := M)
  letI (a : A) := Module.addCommMonoidToAddCommGroup R (M := Q a)
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let K := LinearMap.ker f
  haveI : Module.Finite R K := .of_fg (Module.FinitePresentation.fg_ker f hf)
  refine ⟨?_, Module.Finite.piRightHom_surjective Q⟩
  apply (LinearMap.ker_eq_bot).mp
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨t, rfl⟩ := LinearMap.rTensor_surjective (∀ a, Q a) hf z
  have hzero : ∀ a,
      f.rTensor (Q a) (TensorProduct.piRightHom R R (Fin n → R) Q t a) = 0 := by
    intro a
    have h := congrFun (LinearMap.mem_ker.mp hz) a
    simpa only [TensorProduct.piRightHom_rTensor_apply, Pi.zero_apply] using h
  have hpre : ∀ a, ∃ k : K ⊗[R] Q a,
      K.subtype.rTensor (Q a) k = TensorProduct.piRightHom R R (Fin n → R) Q t a := by
    intro a
    have hmem : TensorProduct.piRightHom R R (Fin n → R) Q t a ∈
        LinearMap.range (K.subtype.rTensor (Q a)) := by
      rw [← LinearMap.exact_iff.mp (rTensor_exact (Q a) f.exact_subtype_ker_map hf)]
      exact hzero a
    exact hmem
  choose k hk using hpre
  obtain ⟨s, hs⟩ := Module.Finite.piRightHom_surjective (R := R) (M := K) Q k
  have ht : K.subtype.rTensor (∀ a, Q a) s = t := by
    apply (TensorProduct.piRightHom_bijective_fin n Q).injective
    rw [TensorProduct.piRightHom_rTensor_apply, hs]
    exact funext hk
  have hmem : t ∈ LinearMap.range (K.subtype.rTensor (∀ a, Q a)) := ⟨s, ht⟩
  rw [← LinearMap.exact_iff.mp (rTensor_exact (∀ a, Q a) f.exact_subtype_ker_map hf)] at hmem
  exact hmem

/-- The scalar-family comparison map is bijective for every finitely presented
module. -/
theorem piScalarRightHom_bijective [Module.FinitePresentation R M] (A : Type w) :
    Function.Bijective (TensorProduct.piScalarRightHom R R M A) := by
  exact (TensorProduct.piRightHom_scalar_iff (M := M) A (LinearEquiv.refl R R)).2.mp
    (piRightHom_bijective (fun _ : A ↦ R))

end Ring

end Module.FinitePresentation

namespace Module.FinitePresentation

section Ring

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- Scalar comparison isomorphisms force the relations of a finite free
presentation to be finitely generated. -/
theorem of_piScalarRightHom_bijective
    (h : ∀ A : Type (max u v w),
      Function.Bijective (TensorProduct.piScalarRightHom R R M A)) :
    Module.FinitePresentation R M := by
  classical
  haveI : Module.Finite R M :=
    Module.Finite.iff_piScalarRightHom_surjective.mpr (fun A ↦ (h A).surjective)
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let K := LinearMap.ker f
  have hK : Module.Finite R K := by
    apply Module.Finite.iff_piScalarRightHom_surjective.{u, u, max v w}.mpr
    intro A y
    obtain ⟨t, ht⟩ := Module.Finite.piScalarRightHom_surjective (R := R) (M := Fin n → R) A
      (fun a ↦ (y a).val)
    have hzero : f.rTensor (A → R) t = 0 := by
      apply (h A).injective
      rw [TensorProduct.piScalarRightHom_rTensor_apply, map_zero, ht]
      funext a
      exact (y a).property
    obtain ⟨s, hs⟩ :=
      (rTensor_exact (A → R) f.exact_subtype_ker_map hf t).mp hzero
    refine ⟨s, ?_⟩
    funext a
    apply Subtype.val_injective
    have hnat := congrFun
      (TensorProduct.piScalarRightHom_rTensor_apply K.subtype A s) a
    rw [hs, ht] at hnat
    exact hnat.symm
  exact Module.finitePresentation_of_free_of_surjective f hf (Module.Finite.iff_fg.mp hK)

/-- Finite presentation is equivalent to bijectivity of every tensor-product
comparison map into a product. -/
theorem iff_piRightHom_bijective :
    Module.FinitePresentation R M ↔
      ∀ (A : Type (max u v w)) (Q : A → Type (max u x))
          [∀ a, AddCommGroup (Q a)] [∀ a, Module R (Q a)],
        Function.Bijective (TensorProduct.piRightHom R R M Q) := by
  constructor
  · intro h
    letI := h
    exact fun A Q _ _ ↦ piRightHom_bijective Q
  · intro h
    apply of_piScalarRightHom_bijective.{u, v, w}
    intro A
    exact (TensorProduct.piRightHom_scalar_iff (M := M) A
      (ULift.moduleEquiv (R := R) (M := R) : ULift.{x} R ≃ₗ[R] R)).2.mp
      (h A (fun _ ↦ ULift.{x} R))

/-- Finite presentation can be tested using only scalar-valued product
comparison maps. -/
theorem iff_piScalarRightHom_bijective :
    Module.FinitePresentation R M ↔
      ∀ A : Type (max u v w),
        Function.Bijective (TensorProduct.piScalarRightHom R R M A) := by
  constructor
  · intro h
    letI := h
    exact fun A ↦ piScalarRightHom_bijective A
  · exact of_piScalarRightHom_bijective

/-- Finite presentation is equivalent to
bijectivity of the product comparison map for arbitrary families, constant
families, or scalar-valued families. -/
@[stacks 059K]
theorem tfae_piRightHom_bijective :
    List.TFAE
      [ Module.FinitePresentation R M,
        ∀ (A : Type (max u v w)) (Q : A → Type (max u x))
            [∀ a, AddCommGroup (Q a)] [∀ a, Module R (Q a)],
          Function.Bijective (TensorProduct.piRightHom R R M Q),
        ∀ (A : Type (max u v w)) (Q : Type (max u x)) [AddCommGroup Q] [Module R Q],
          Function.Bijective (TensorProduct.piRightHom R R M (fun _ : A ↦ Q)),
        ∀ A : Type (max u v w),
          Function.Bijective (TensorProduct.piScalarRightHom R R M A) ] := by
  tfae_have 1 → 2 := iff_piRightHom_bijective.mp
  tfae_have 2 → 3 := fun h A Q _ _ ↦ h A (fun _ ↦ Q)
  tfae_have 3 → 4 := by
    intro h A
    exact (TensorProduct.piRightHom_scalar_iff (M := M) A
      (ULift.moduleEquiv (R := R) (M := R) : ULift.{x} R ≃ₗ[R] R)).2.mp
      (h A (ULift.{x} R))
  tfae_have 4 → 1 := iff_piScalarRightHom_bijective.mpr
  tfae_finish

end Ring

end Module.FinitePresentation
