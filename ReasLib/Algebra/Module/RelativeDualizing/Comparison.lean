module

public import ReasLib.Algebra.Module.RelativeDualizing
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.RingTheory.Flat.IsBaseChange
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import Mathlib.RingTheory.Finiteness.Cardinality

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Algebra.DualModule TensorProduct TensorProduct.Right

universe u v

namespace Algebra.RelativeDualizingModule

/-- The tensor relation supplied by a flat epimorphism and an embedded intermediate ring. -/
theorem refinement_tensor_relation
    (C D E : Type u) [CommRing C] [CommRing D] [CommRing E]
    [Algebra C D] [Algebra C E] [Algebra D E] [IsScalarTower C D E]
    [Module.Flat C E] [Algebra.IsEpi C E]
    (hinj : Function.Injective (algebraMap D E)) (d : D) (e : E) :
    (d ⊗ₜ[C] e : D ⊗[C] E) = 1 ⊗ₜ[C] (d • e) := by
  let j := (IsScalarTower.toAlgHom C D E).toLinearMap
  have hj : Function.Injective (j.rTensor E) :=
    Module.Flat.rTensor_preserves_injective_linearMap j hinj
  apply hj
  simp only [LinearMap.rTensor_tmul]
  change algebraMap D E d ⊗ₜ[C] e = algebraMap D E 1 ⊗ₜ[C] (d • e)
  rw [map_one, Algebra.smul_def]
  have H := (Algebra.isEpi_iff_forall_one_tmul_eq C E).mp inferInstance
    (algebraMap D E d)
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] using
    congrArg (fun z : E ⊗[C] E ↦ z * ((1 : E) ⊗ₜ[C] e)) H.symm

/-- A tensor relation is sufficient for balancing restriction of dual functionals. -/
theorem comparison_balanced_of_tensor_relation
    (A C D E : Type u) [CommRing A] [CommRing C] [CommRing D] [CommRing E]
    [Algebra A C] [Algebra A D] [Algebra C E] [Algebra D E]
    (i : C →ₐ[A] D)
    (hi : (algebraMap D E).comp i.toRingHom = algebraMap C E)
    (ht : letI := i.toRingHom.toAlgebra
      ∀ (d : D) (e : E), (d ⊗ₜ[C] e : D ⊗[C] E) = 1 ⊗ₜ[C] (d • e))
    (d : D) (f : Module.Dual A D) (e : E) :
    ((d • f).comp i.toLinearMap) ⊗ₜ[C] e =
      (f.comp i.toLinearMap) ⊗ₜ[C] (d • e) := by
  letI := i.toRingHom.toAlgebra
  letI : IsScalarTower C D E := IsScalarTower.of_algebraMap_eq' hi.symm
  let r : D →ₗ[C] Module.Dual A C :=
    { toFun := fun c ↦ (c • f).comp i.toLinearMap
      map_add' := by
        intro c c'
        ext x
        change f ((c + c') * i x) = f (c * i x) + f (c' * i x)
        rw [add_mul, map_add]
      map_smul' := by
        intro a c
        ext x
        change f ((i a * c) * i x) = f (c * i (a * x))
        congr 1
        rw [map_mul]
        ring }
  have H := congrArg (r.rTensor E) (ht d e)
  simp only [LinearMap.rTensor_tmul] at H
  change ((d • f).comp i.toLinearMap) ⊗ₜ[C] e =
    (((1 : D) • f).comp i.toLinearMap) ⊗ₜ[C] (d • e) at H
  simpa only [one_smul] using H

/-- Restriction of functionals respects the balancing relation after extension to the
common open target. Flatness preserves the inclusion of the source model,
and the ring epimorphism associated to the open immersion supplies the tensor relation. -/
theorem comparison_balanced
    (A : Type u) (B₀ B₁ B : Type v)
    [CommRing A] [CommRing B₀] [CommRing B₁] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B₀] [Algebra B₀ B] [Algebra A B] [IsScalarTower A B₀ B]
    [Algebra A B₁] [Algebra B₁ B] [IsScalarTower A B₁ B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B₀] [Module.Finite A B₁]
    (h_open₀ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))))
    (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁ B))))
    (h_inj : Function.Injective (algebraMap B₁ B))
    (i : B₀ →ₐ[A] B₁)
    (h_triangle : (algebraMap B₁ B).comp i.toRingHom = algebraMap B₀ B) :
    ∀ (c : B₁) (f : Module.Dual A B₁) (b : B),
      ((c • f).comp i.toLinearMap) ⊗ₜ[B₀] b =
        (f.comp i.toLinearMap) ⊗ₜ[B₀] (c • b) := by
  letI := i.toRingHom.toAlgebra
  letI : IsScalarTower B₀ B₁ B := IsScalarTower.of_algebraMap_eq' h_triangle.symm
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))) := h_open₀
  letI : Module.Flat B₀ B := RingHom.flat_algebraMap_iff.mp
    ((AlgebraicGeometry.Flat.SpecMap_iff
      (f := CommRingCat.ofHom (algebraMap B₀ B))).mp inferInstance)
  haveI : Epi (CommRingCat.ofHom (algebraMap B₀ B)) := by
    constructor
    intro Z g h e
    apply Spec.map_injective
    apply (cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap B₀ B)))).mp
    simpa only [← Spec.map_comp] using congrArg Spec.map e
  haveI : Algebra.IsEpi B₀ B := CommRingCat.epi_iff_epi.mp inferInstance
  let j := (IsScalarTower.toAlgHom B₀ B₁ B).toLinearMap
  have hj : Function.Injective (j.rTensor B) :=
    Module.Flat.rTensor_preserves_injective_linearMap j h_inj
  have tensor_balance (c : B₁) (b : B) :
      (c ⊗ₜ[B₀] b : B₁ ⊗[B₀] B) = 1 ⊗ₜ[B₀] (c • b) := by
    apply hj
    simp only [LinearMap.rTensor_tmul]
    change algebraMap B₁ B c ⊗ₜ[B₀] b = algebraMap B₁ B 1 ⊗ₜ[B₀] (c • b)
    rw [map_one, Algebra.smul_def]
    have H := (Algebra.isEpi_iff_forall_one_tmul_eq B₀ B).mp inferInstance
      (algebraMap B₁ B c)
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] using
      congrArg (fun z : B ⊗[B₀] B ↦ z * ((1 : B) ⊗ₜ[B₀] b)) H.symm
  intro c f b
  let r : B₁ →ₗ[B₀] Module.Dual A B₀ :=
    { toFun := fun d ↦ (d • f).comp i.toLinearMap
      map_add' := by
        intro d e
        ext x
        change f ((d + e) * i x) = f (d * i x) + f (e * i x)
        rw [add_mul, map_add]
      map_smul' := by
        intro a d
        ext x
        change f ((i a * d) * i x) = f (d * i (a * x))
        congr 1
        rw [map_mul]
        ring }
  have H := congrArg (r.rTensor B) (tensor_balance c b)
  simp only [LinearMap.rTensor_tmul] at H
  change ((c • f).comp i.toLinearMap) ⊗ₜ[B₀] b =
    (((1 : B₁) • f).comp i.toLinearMap) ⊗ₜ[B₀] (c • b) at H
  simpa only [one_smul] using H

/-- Restriction of functionals along a refinement of finite models induces the
canonical comparison between their chosen relative dualizing modules. -/
def comparison
    (A : Type u) (B₀ B₁ B : Type v)
    [CommRing A] [CommRing B₀] [CommRing B₁] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B₀] [Algebra B₀ B] [Algebra A B] [IsScalarTower A B₀ B]
    [Algebra A B₁] [Algebra B₁ B] [IsScalarTower A B₁ B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B₀] [Module.Finite A B₁]
    (h_open₀ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))))
    (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁ B))))
    (h_inj : Function.Injective (algebraMap B₁ B))
    (i : B₀ →ₐ[A] B₁)
    (h_triangle : (algebraMap B₁ B).comp i.toRingHom = algebraMap B₀ B) :
    RelativeDualizingModule.of A B₁ B h_quasiFinite h_open₁ ⟶
      RelativeDualizingModule.of A B₀ B h_quasiFinite h_open₀ := by
  let F : Module.Dual A B₁ →+ (B →+ (Module.Dual A B₀ ⊗[B₀] B)) :=
    { toFun := fun f ↦
        { toFun := fun b ↦ (f.comp i.toLinearMap) ⊗ₜ[B₀] b
          map_zero' := by simp
          map_add' := by intros; simp [TensorProduct.tmul_add] }
      map_zero' := by ext b; simp
      map_add' := by intros; ext b; simp [LinearMap.add_comp, TensorProduct.add_tmul] }
  let G := TensorProduct.liftAddHom F
    (comparison_balanced A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj i h_triangle)
  exact ModuleCat.ofHom
    { toFun := G
      map_add' := G.map_add
      map_smul' := by
        intro r x
        dsimp +instances only [RelativeDualizingModule.of, DualModule.of, ModuleCat.of] at *
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul f b => rfl
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }

/-- The comparison map restricts the functional on every pure tensor. -/
theorem comparison_tmul
    (A : Type u) (B₀ B₁ B : Type v)
    [CommRing A] [CommRing B₀] [CommRing B₁] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B₀] [Algebra B₀ B] [Algebra A B] [IsScalarTower A B₀ B]
    [Algebra A B₁] [Algebra B₁ B] [IsScalarTower A B₁ B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B₀] [Module.Finite A B₁]
    (h_open₀ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))))
    (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁ B))))
    (h_inj : Function.Injective (algebraMap B₁ B))
    (i : B₀ →ₐ[A] B₁)
    (h_triangle : (algebraMap B₁ B).comp i.toRingHom = algebraMap B₀ B)
    (f : Module.Dual A B₁) (b : B) :
    comparison A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj i h_triangle
        (f ⊗ₜ[B₁] b) =
      (f.comp i.toLinearMap) ⊗ₜ[B₀] b := by
  rfl

/-- The canonical comparison along a refinement of finite open models is bijective. -/
theorem comparison_bijective
    (A : Type u) (B₀ B₁ B : Type v)
    [CommRing A] [CommRing B₀] [CommRing B₁] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B₀] [Algebra B₀ B] [Algebra A B] [IsScalarTower A B₀ B]
    [Algebra A B₁] [Algebra B₁ B] [IsScalarTower A B₁ B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B₀] [Module.Finite A B₁]
    (h_open₀ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))))
    (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁ B))))
    (h_inj : Function.Injective (algebraMap B₁ B))
    (i : B₀ →ₐ[A] B₁)
    (h_triangle : (algebraMap B₁ B).comp i.toRingHom = algebraMap B₀ B) :
    Function.Bijective
      (comparison A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj i h_triangle).hom := sorry

/-- The comparison along a refinement is a categorical isomorphism. -/
instance comparison_isIso
    (A : Type u) (B₀ B₁ B : Type v)
    [CommRing A] [CommRing B₀] [CommRing B₁] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B₀] [Algebra B₀ B] [Algebra A B] [IsScalarTower A B₀ B]
    [Algebra A B₁] [Algebra B₁ B] [IsScalarTower A B₁ B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B₀] [Module.Finite A B₁]
    (h_open₀ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))))
    (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁ B))))
    (h_inj : Function.Injective (algebraMap B₁ B))
    (i : B₀ →ₐ[A] B₁)
    (h_triangle : (algebraMap B₁ B).comp i.toRingHom = algebraMap B₀ B) :
    IsIso (comparison A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj i h_triangle) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact comparison_bijective A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj i h_triangle

/-- Comparison along the identity refinement is the identity morphism. -/
theorem comparison_id
    (A : Type u) (B₀ B : Type v)
    [CommRing A] [CommRing B₀] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B₀] [Algebra B₀ B] [Algebra A B] [IsScalarTower A B₀ B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B) [Module.Finite A B₀]
    (h_open : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))))
    (h_inj : Function.Injective (algebraMap B₀ B))
    (h_triangle : (algebraMap B₀ B).comp (AlgHom.id A B₀).toRingHom =
      algebraMap B₀ B) :
    comparison A B₀ B₀ B h_quasiFinite h_open h_open h_inj (AlgHom.id A B₀) h_triangle =
      𝟙 (RelativeDualizingModule.of A B₀ B h_quasiFinite h_open)  := by
  apply ModuleCat.hom_ext
  ext x
  dsimp +instances only [RelativeDualizingModule.of, DualModule.of, ModuleCat.of] at *
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Comparisons along composable refinements compose in the contravariant direction. -/
theorem comparison_comp
    (A : Type u) (B₀ B₁ B₂ B : Type v)
    [CommRing A] [CommRing B₀] [CommRing B₁] [CommRing B₂] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B₀] [Algebra B₀ B] [Algebra A B] [IsScalarTower A B₀ B]
    [Algebra A B₁] [Algebra B₁ B] [IsScalarTower A B₁ B]
    [Algebra A B₂] [Algebra B₂ B] [IsScalarTower A B₂ B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B₀] [Module.Finite A B₁] [Module.Finite A B₂]
    (h_open₀ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))))
    (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁ B))))
    (h_open₂ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₂ B))))
    (h_inj₁ : Function.Injective (algebraMap B₁ B))
    (h_inj₂ : Function.Injective (algebraMap B₂ B))
    (i₀₁ : B₀ →ₐ[A] B₁) (i₁₂ : B₁ →ₐ[A] B₂)
    (h_triangle₀₁ : (algebraMap B₁ B).comp i₀₁.toRingHom = algebraMap B₀ B)
    (h_triangle₁₂ : (algebraMap B₂ B).comp i₁₂.toRingHom = algebraMap B₁ B)
    (h_triangle₀₂ : (algebraMap B₂ B).comp (i₁₂.comp i₀₁).toRingHom =
      algebraMap B₀ B) :
    comparison A B₀ B₂ B h_quasiFinite h_open₀ h_open₂ h_inj₂
        (i₁₂.comp i₀₁) h_triangle₀₂ =
      comparison A B₁ B₂ B h_quasiFinite h_open₁ h_open₂ h_inj₂ i₁₂ h_triangle₁₂ ≫
        comparison A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj₁ i₀₁ h_triangle₀₁  := by
  apply ModuleCat.hom_ext
  ext x
  dsimp +instances only [RelativeDualizingModule.of, DualModule.of, ModuleCat.of] at *
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A common finite open refinement induces bijective comparison maps to both
of the original finite open models. -/
theorem commonRefinement_bijective
    (A : Type u) (B₀ B₁ C B : Type v)
    [CommRing A] [CommRing B₀] [CommRing B₁] [CommRing C] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B₀] [Algebra B₀ B] [Algebra A B] [IsScalarTower A B₀ B]
    [Algebra A B₁] [Algebra B₁ B] [IsScalarTower A B₁ B]
    [Algebra A C] [Algebra C B] [IsScalarTower A C B]
    (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
    [Module.Finite A B₀] [Module.Finite A B₁] [Module.Finite A C]
    (h_open₀ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))))
    (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁ B))))
    (h_openC : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C B))))
    (h_injC : Function.Injective (algebraMap C B))
    (i₀ : B₀ →ₐ[A] C) (i₁ : B₁ →ₐ[A] C)
    (h_triangle₀ : (algebraMap C B).comp i₀.toRingHom = algebraMap B₀ B)
    (h_triangle₁ : (algebraMap C B).comp i₁.toRingHom = algebraMap B₁ B) :
    Function.Bijective
        (comparison A B₀ C B h_quasiFinite h_open₀ h_openC h_injC i₀ h_triangle₀).hom ∧
      Function.Bijective
        (comparison A B₁ C B h_quasiFinite h_open₁ h_openC h_injC i₁ h_triangle₁).hom  := by
  exact ⟨comparison_bijective A B₀ C B h_quasiFinite h_open₀ h_openC h_injC i₀ h_triangle₀,
    comparison_bijective A B₁ C B h_quasiFinite h_open₁ h_openC h_injC i₁ h_triangle₁⟩

/-- The canonical Hom--tensor comparison for a finite `A`-algebra `C` and an
`A`-flat algebra `B`.  On a pure tensor it sends `λ ⊗ b` to the functional
`x ↦ λ x • b`.  The finiteness and flatness hypotheses are recorded here
because they are the hypotheses under which this map is used below; the
formula itself does not use a flatness assumption on `C`. -/
def homTensorComparison
    (A C B : Type u)
    [CommRing A] [CommRing C] [CommRing B]
    [IsNoetherianRing A]
    [Algebra A C] [Algebra A B]
    [Module.Finite A C] [Module.Flat A B] :
    Module.Dual A C ⊗[A] B →ₗ[A] (C →ₗ[A] B) :=
  let f : Module.Dual A C →ₗ[A] B →ₗ[A] (C →ₗ[A] B) :=
    LinearMap.smulRightₗ
  _root_.TensorProduct.lift f

@[simp]
theorem homTensorComparison_tmul
    (A C B : Type u)
    [CommRing A] [CommRing C] [CommRing B]
    [IsNoetherianRing A]
    [Algebra A C] [Algebra A B]
    [Module.Finite A C] [Module.Flat A B]
    (l : Module.Dual A C) (b : B) :
    homTensorComparison A C B (l ⊗ₜ[A] b) = l.smulRight b := by
  rfl

/-- The bundled canonical Hom--tensor comparison. -/
def homTensorComparisonHom
    (A C B : Type u)
    [CommRing A] [CommRing C] [CommRing B]
    [IsNoetherianRing A]
    [Algebra A C] [Algebra A B]
    [Module.Finite A C] [Module.Flat A B] :
    ModuleCat.of A (Module.Dual A C ⊗[A] B) ⟶
      ModuleCat.of A (C →ₗ[A] B) :=
  ModuleCat.ofHom (homTensorComparison A C B)

instance homTensorComparison_isIso
    (A C B : Type u)
    [CommRing A] [CommRing C] [CommRing B]
    [IsNoetherianRing A]
    [Algebra A C] [Algebra A B]
    [Module.Finite A C] [Module.Flat A B] :
    CategoryTheory.IsIso (homTensorComparisonHom A C B) := by
  classical
  -- A finite presentation lets flat base change preserve the kernel computing Hom.
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' A C
  obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' A (LinearMap.ker p)
  let g := (LinearMap.ker p).subtype.comp q
  have ex : Function.Exact g p := by
    rw [LinearMap.exact_iff]
    simp [g, LinearMap.range_comp, LinearMap.range_eq_top.mpr hq]
  have ibc : IsBaseChange B
      (LinearMap.compRight A (Algebra.linearMap A B) (M := C)) := by
    apply IsBaseChange.of_left_exact B
      (LinearMap.compRight A (Algebra.linearMap A B) (M := C))
      (LinearMap.compRight A (Algebra.linearMap A B) (M := Fin n → A))
      (LinearMap.compRight A (Algebra.linearMap A B) (M := Fin m → A))
      (f := LinearMap.lcomp A A p) (g := LinearMap.lcomp A A g)
      (f' := LinearMap.lcomp B B p) (g' := LinearMap.lcomp B B g)
    · ext; rfl
    · ext; rfl
    · exact (IsBaseChange.linearMap A B).linearMapRight (Fin n → A)
    · exact (IsBaseChange.linearMap A B).linearMapRight (Fin m → A)
    · exact LinearMap.exact_lcomp_of_exact_of_surjective A ex hp
    · exact LinearMap.lcomp_injective_of_surjective p hp
    · exact LinearMap.exact_lcomp_of_exact_of_surjective B ex hp
    · exact LinearMap.lcomp_injective_of_surjective p hp
  have hmap : homTensorComparison A C B =
      (ibc.equiv.restrictScalars A).toLinearMap.comp
        (_root_.TensorProduct.comm A (Module.Dual A C) B).toLinearMap := by
    ext l b x
    simp [IsBaseChange.equiv_tmul, Algebra.smul_def, mul_comm]
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (homTensorComparison A C B)
  rw [hmap]
  exact ibc.equiv.bijective.comp (_root_.TensorProduct.comm A (Module.Dual A C) B).bijective

/-- The natural quotient from the `A`-tensor to the `C`-tensor.  It is induced
by the same pure-tensor formula and therefore records the canonical change of
balancing ring, rather than choosing a section or an auxiliary presentation. -/
theorem dualTensorQuotient_balanced
    (A C B : Type u)
    [CommRing A] [CommRing C] [CommRing B]
    [Algebra A C] [Algebra A B] [Algebra C B]
    [IsScalarTower A C B] :
    ∀ (a : A) (l : Module.Dual A C) (b : B),
      (a • l) ⊗ₜ[C] b = l ⊗ₜ[C] (a • b) := by
  intro a l b
  rw [← IsScalarTower.algebraMap_smul C a l,
    ← IsScalarTower.algebraMap_smul C a b,
    _root_.TensorProduct.smul_tmul]

def dualTensorQuotient
    (A C B : Type u)
    [CommRing A] [CommRing C] [CommRing B]
    [Algebra A C] [Algebra A B] [Algebra C B]
    [IsScalarTower A C B] :
    Module.Dual A C ⊗[A] B →+ Module.Dual A C ⊗[C] B :=
  let f : Module.Dual A C →+ B →+ (Module.Dual A C ⊗[C] B) :=
    { toFun := fun l =>
        { toFun := fun b => l ⊗ₜ[C] b
          map_zero' := by change l ⊗ₜ[C] (0 : B) = 0; exact (_root_.TensorProduct.mk C _ _ l).map_zero
          map_add' := by intro b₁ b₂; change l ⊗ₜ[C] (b₁ + b₂) = _; exact (_root_.TensorProduct.mk C _ _ l).map_add _ _ }
      map_zero' := by
        ext b
        change (0 : Module.Dual A C) ⊗ₜ[C] b = (0 : Module.Dual A C ⊗[C] B)
        exact _root_.TensorProduct.zero_tmul (R := C) (M := Module.Dual A C) (N := B) b
      map_add' := by intro l₁ l₂; ext b; exact congrArg (fun f => f b) ((_root_.TensorProduct.mk C _ _).map_add l₁ l₂) }
  _root_.TensorProduct.liftAddHom f (dualTensorQuotient_balanced A C B)

@[simp]
theorem dualTensorQuotient_tmul
    (A C B : Type u)
    [CommRing A] [CommRing C] [CommRing B]
    [Algebra A C] [Algebra A B] [Algebra C B]
    [IsScalarTower A C B]
    (l : Module.Dual A C) (b : B) :
    dualTensorQuotient A C B (l ⊗ₜ[A] b) = l ⊗ₜ[C] b := by
  rfl


/- Explicit image refinement of two algebras mapping to the same target.
The construction needs neither Noetherian hypotheses nor quasi-finiteness. -/
namespace ImageRefinement

variable (A : Type u) (C D B : Type v)
variable [CommRing A] [CommRing C] [CommRing D] [CommRing B]
variable [Algebra A C] [Algebra A D] [Algebra A B]
variable [Algebra C B] [Algebra D B] [IsScalarTower A C B] [IsScalarTower A D B]

/-- Multiplication of the two specified maps to the target. -/
def multiplication : C ⊗[A] D →ₐ[A] B :=
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom A C B)
    (IsScalarTower.toAlgHom A D B) (fun _ _ ↦ mul_comm _ _)

/-- The common model is the image, not the full tensor product. -/
abbrev model := (multiplication A C D B).range

/-- The inclusion of the image in the target. -/
def toTarget : model A C D B →ₐ[A] B := (multiplication A C D B).range.val

/-- The first refinement map. -/
def left : C →ₐ[A] model A C D B :=
  (multiplication A C D B).rangeRestrict.comp Algebra.TensorProduct.includeLeft

/-- The second refinement map. -/
def right : D →ₐ[A] model A C D B :=
  (multiplication A C D B).rangeRestrict.comp Algebra.TensorProduct.includeRight

@[simp] theorem left_triangle :
    (toTarget A C D B).comp (left A C D B) = IsScalarTower.toAlgHom A C B := by
  ext x
  change multiplication A C D B (x ⊗ₜ[A] (1 : D)) = algebraMap C B x
  simp [multiplication]

@[simp] theorem right_triangle :
    (toTarget A C D B).comp (right A C D B) = IsScalarTower.toAlgHom A D B := by
  ext x
  change multiplication A C D B ((1 : C) ⊗ₜ[A] x) = algebraMap D B x
  simp [multiplication]

/-- The image is a quotient of a finite tensor product. -/
theorem finite [Module.Finite A C] [Module.Finite A D] :
    Module.Finite A (model A C D B) :=
  Module.Finite.of_surjective (multiplication A C D B).rangeRestrict.toLinearMap
    (multiplication A C D B).rangeRestrict_surjective

set_option backward.isDefEq.respectTransparency false in
/-- An injective affine immersion is open: its scheme-theoretic image is the
whole target. This avoids selecting any factorization or pullback inverse. -/
theorem open_of_injective_immersion {R S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f)
    [IsImmersion (Spec.map (CommRingCat.ofHom f))] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) := by
  let g := Spec.map (CommRingCat.ofHom f)
  have hinj : Function.Injective g.appTop.hom := by
    haveI : Mono (CommRingCat.ofHom f) :=
      (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mpr hf
    haveI : Mono (g.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom) := by
      change Mono ((Spec.map (CommRingCat.ofHom f)).appTop ≫ _)
      rw [Scheme.ΓSpecIso_naturality]
      infer_instance
    haveI : Mono g.appTop := mono_of_mono g.appTop (Scheme.ΓSpecIso (CommRingCat.of S)).hom
    exact (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp inferInstance
  change Function.Injective (g.app ⊤).hom at hinj
  have hker : g.ker = ⊥ := Scheme.IdealSheafData.ext_of_isAffine
    (by simpa [g.ker_apply ⟨⊤, isAffineOpen_top _⟩,
      ← RingHom.injective_iff_ker_eq_bot] using hinj)
  haveI : IsIso g.imageι := by
    change IsIso g.ker.subschemeι
    rw [hker]
    infer_instance
  simpa only [g.toImage_imageι] using
    (inferInstance : IsOpenImmersion (g.toImage ≫ g.imageι))

/-- The common image model contains the prescribed open target. Only one of the
original open immersion hypotheses is needed for this property. -/
theorem openImmersion
    (hC : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C B)))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (toTarget A C D B).toRingHom)) := by
  let f := Spec.map (CommRingCat.ofHom (toTarget A C D B).toRingHom)
  let g := Spec.map (CommRingCat.ofHom (left A C D B).toRingHom)
  have hcomp : f ≫ g = Spec.map (CommRingCat.ofHom (algebraMap C B)) := by
    rw [← Spec.map_comp]
    congr 1
    exact congrArg (fun k : C →ₐ[A] B ↦ CommRingCat.ofHom k.toRingHom)
      (left_triangle A C D B)
  haveI : IsOpenImmersion (f ≫ g) := hcomp.symm ▸ hC
  haveI : IsImmersion f := IsImmersion.of_comp f g
  exact open_of_injective_immersion _ Subtype.val_injective

/-- Any two prescribed routes from an original model agree already in the image. -/
theorem routes_eq {E : Type*} [CommRing E] [Algebra A E] [Algebra E B]
    (i : E →ₐ[A] C) (j : E →ₐ[A] D)
    (hi : (algebraMap C B).comp i.toRingHom = algebraMap E B)
    (hj : (algebraMap D B).comp j.toRingHom = algebraMap E B) :
    (left A C D B).comp i = (right A C D B).comp j := by
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  change (toTarget A C D B) (((left A C D B).comp i) x) =
    (toTarget A C D B) (((right A C D B).comp j) x)
  change ((toTarget A C D B).comp (left A C D B)) (i x) =
    ((toTarget A C D B).comp (right A C D B)) (j x)
  rw [left_triangle, right_triangle]
  have hix := DFunLike.congr_fun hi x
  have hjx := DFunLike.congr_fun hj x
  simpa using hix.trans hjx.symm

end ImageRefinement

section CanonicalComparison

variable (A : Type u) (B₀ B₁ B₂ C D B : Type v)
variable [CommRing A] [CommRing B₀] [CommRing B₁] [CommRing B₂]
variable [CommRing C] [CommRing D] [CommRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]
variable [Algebra A B₀] [Algebra B₀ B] [Algebra A B] [IsScalarTower A B₀ B]
variable [Algebra A B₁] [Algebra B₁ B] [IsScalarTower A B₁ B]
variable [Algebra A B₂] [Algebra B₂ B] [IsScalarTower A B₂ B]
variable [Algebra A C] [Algebra C B] [IsScalarTower A C B]
variable [Algebra A D] [Algebra D B] [IsScalarTower A D B]
variable (h_quasiFinite : Algebra.FiniteType.QuasiFinite A B)
variable [Module.Finite A B₀] [Module.Finite A B₁] [Module.Finite A B₂]
variable [Module.Finite A C] [Module.Finite A D]
variable (h_open₀ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₀ B))))
variable (h_open₁ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₁ B))))
variable (h_open₂ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B₂ B))))
variable (h_openC : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C B))))
variable (h_openD : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap D B))))

/-- The isomorphism of a specified refinement has the fixed restriction-of-functionals
map as its forward arrow. Its inverse is the unique inverse of that map (0BT1). -/
noncomputable def comparisonIso (h_inj : Function.Injective (algebraMap B₁ B)) (i : B₀ →ₐ[A] B₁)
    (h_triangle : (algebraMap B₁ B).comp i.toRingHom = algebraMap B₀ B) :
    RelativeDualizingModule.of A B₁ B h_quasiFinite h_open₁ ≅
      RelativeDualizingModule.of A B₀ B h_quasiFinite h_open₀ :=
  asIso (comparison A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj i h_triangle)

/-- The isomorphism retains the explicitly constructed comparison arrow. -/
@[simp] theorem comparisonIso_hom (h_inj : Function.Injective (algebraMap B₁ B)) (i : B₀ →ₐ[A] B₁)
    (h_triangle : (algebraMap B₁ B).comp i.toRingHom = algebraMap B₀ B) :
    (comparisonIso A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj i h_triangle).hom =
      comparison A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj i h_triangle := rfl

/-- Comparisons of refinements compose as isomorphisms in the same contravariant order. -/
theorem comparisonIso_comp
    (h_inj₁ : Function.Injective (algebraMap B₁ B))
    (h_inj₂ : Function.Injective (algebraMap B₂ B)) (i₀₁ : B₀ →ₐ[A] B₁) (i₁₂ : B₁ →ₐ[A] B₂)
    (h₀₁ : (algebraMap B₁ B).comp i₀₁.toRingHom = algebraMap B₀ B)
    (h₁₂ : (algebraMap B₂ B).comp i₁₂.toRingHom = algebraMap B₁ B)
    (h₀₂ : (algebraMap B₂ B).comp (i₁₂.comp i₀₁).toRingHom = algebraMap B₀ B) :
    comparisonIso A B₀ B₂ B h_quasiFinite h_open₀ h_open₂ h_inj₂ (i₁₂.comp i₀₁) h₀₂ =
      comparisonIso A B₁ B₂ B h_quasiFinite h_open₁ h_open₂ h_inj₂ i₁₂ h₁₂ ≪≫
        comparisonIso A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj₁ i₀₁ h₀₁ := by
  apply Iso.ext
  exact comparison_comp A B₀ B₁ B₂ B h_quasiFinite h_open₀ h_open₁ h_open₂
    h_inj₁ h_inj₂
    i₀₁ i₁₂ h₀₁ h₁₂ h₀₂

/-- The identification of two finite/open models through an explicitly supplied common
refinement. No model, refinement map, or auxiliary sheaf is selected by this definition. -/
noncomputable def commonRefinementIso (h_injC : Function.Injective (algebraMap C B)) (i₀ : B₀ →ₐ[A] C) (i₁ : B₁ →ₐ[A] C)
    (h₀ : (algebraMap C B).comp i₀.toRingHom = algebraMap B₀ B)
    (h₁ : (algebraMap C B).comp i₁.toRingHom = algebraMap B₁ B) :
    RelativeDualizingModule.of A B₀ B h_quasiFinite h_open₀ ≅
      RelativeDualizingModule.of A B₁ B h_quasiFinite h_open₁ :=
  (comparisonIso A B₀ C B h_quasiFinite h_open₀ h_openC h_injC i₀ h₀).symm ≪≫
    comparisonIso A B₁ C B h_quasiFinite h_open₁ h_openC h_injC i₁ h₁

/-- The common-refinement identification is characterized by the canonical comparison
triangle; in particular an arbitrary module isomorphism cannot replace it. -/
@[simp] theorem commonRefinementIso_triangle (h_injC : Function.Injective (algebraMap C B)) (i₀ : B₀ →ₐ[A] C) (i₁ : B₁ →ₐ[A] C)
    (h₀ : (algebraMap C B).comp i₀.toRingHom = algebraMap B₀ B)
    (h₁ : (algebraMap C B).comp i₁.toRingHom = algebraMap B₁ B) :
    comparison A B₀ C B h_quasiFinite h_open₀ h_openC h_injC i₀ h₀ ≫
        (commonRefinementIso A B₀ B₁ C B h_quasiFinite h_open₀ h_open₁ h_openC h_injC
          i₀ i₁ h₀ h₁).hom =
      comparison A B₁ C B h_quasiFinite h_open₁ h_openC h_injC i₁ h₁ := by
  simp [commonRefinementIso, comparisonIso]

/-- The canonical identification is independent both of the common finite/open model and
of its two refinement maps. This is the choice independence in 0BT1. -/
theorem commonRefinementIso_independent
    (h_injC : Function.Injective (algebraMap C B))
    (h_injD : Function.Injective (algebraMap D B))
    (i₀ : B₀ →ₐ[A] C) (i₁ : B₁ →ₐ[A] C)
    (j₀ : B₀ →ₐ[A] D) (j₁ : B₁ →ₐ[A] D)
    (h₀ : (algebraMap C B).comp i₀.toRingHom = algebraMap B₀ B)
    (h₁ : (algebraMap C B).comp i₁.toRingHom = algebraMap B₁ B)
    (k₀ : (algebraMap D B).comp j₀.toRingHom = algebraMap B₀ B)
    (k₁ : (algebraMap D B).comp j₁.toRingHom = algebraMap B₁ B) :
    commonRefinementIso A B₀ B₁ C B h_quasiFinite h_open₀ h_open₁ h_openC h_injC
        i₀ i₁ h₀ h₁ =
      commonRefinementIso A B₀ B₁ D B h_quasiFinite h_open₀ h_open₁ h_openD h_injD
        j₀ j₁ k₀ k₁ := by
  let E := ImageRefinement.model A C D B
  letI : Algebra E B := (ImageRefinement.toTarget A C D B).toRingHom.toAlgebra
  letI : IsScalarTower A E B := IsScalarTower.of_algebraMap_eq'
    (ImageRefinement.toTarget A C D B).comp_algebraMap.symm
  letI : Module.Finite A E := ImageRefinement.finite A C D B
  have h_injE : Function.Injective (algebraMap E B) := Subtype.val_injective
  let l := ImageRefinement.left A C D B
  let r := ImageRefinement.right A C D B
  have hl : (algebraMap E B).comp l.toRingHom = algebraMap C B :=
    congrArg AlgHom.toRingHom (ImageRefinement.left_triangle A C D B)
  have hr : (algebraMap E B).comp r.toRingHom = algebraMap D B :=
    congrArg AlgHom.toRingHom (ImageRefinement.right_triangle A C D B)
  have hE : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap E B))) :=
    ImageRefinement.openImmersion A C D B h_openC
  have hE₀ : (algebraMap E B).comp (l.comp i₀).toRingHom = algebraMap B₀ B := by
    change ((algebraMap E B).comp l.toRingHom).comp i₀.toRingHom = _
    rw [hl, h₀]
  have hE₁ : (algebraMap E B).comp (l.comp i₁).toRingHom = algebraMap B₁ B := by
    change ((algebraMap E B).comp l.toRingHom).comp i₁.toRingHom = _
    rw [hl, h₁]
  have e₀ : l.comp i₀ = r.comp j₀ := ImageRefinement.routes_eq A C D B i₀ j₀ h₀ k₀
  have e₁ : l.comp i₁ = r.comp j₁ := ImageRefinement.routes_eq A C D B i₁ j₁ h₁ k₁
  have hF₀ : (algebraMap E B).comp (r.comp j₀).toRingHom = algebraMap B₀ B := by
    rw [← e₀]; exact hE₀
  have hF₁ : (algebraMap E B).comp (r.comp j₁).toRingHom = algebraMap B₁ B := by
    rw [← e₁]; exact hE₁
  have c₀ :
      comparison A C E B h_quasiFinite h_openC hE h_injE l hl ≫
        comparison A B₀ C B h_quasiFinite h_open₀ h_openC h_injC i₀ h₀ =
      comparison A D E B h_quasiFinite h_openD hE h_injE r hr ≫
        comparison A B₀ D B h_quasiFinite h_open₀ h_openD h_injD j₀ k₀ := by
    rw [← comparison_comp A B₀ C E B h_quasiFinite h_open₀ h_openC hE
      h_injC h_injE
      i₀ l h₀ hl hE₀,
      ← comparison_comp A B₀ D E B h_quasiFinite h_open₀ h_openD hE
      h_injD h_injE
      j₀ r k₀ hr hF₀]
    congr 1
  have c₁ :
      comparison A C E B h_quasiFinite h_openC hE h_injE l hl ≫
        comparison A B₁ C B h_quasiFinite h_open₁ h_openC h_injC i₁ h₁ =
      comparison A D E B h_quasiFinite h_openD hE h_injE r hr ≫
        comparison A B₁ D B h_quasiFinite h_open₁ h_openD h_injD j₁ k₁ := by
    rw [← comparison_comp A B₁ C E B h_quasiFinite h_open₁ h_openC hE
      h_injC h_injE
      i₁ l h₁ hl hE₁,
      ← comparison_comp A B₁ D E B h_quasiFinite h_open₁ h_openD hE
      h_injD h_injE
      j₁ r k₁ hr hF₁]
    congr 1
  apply Iso.ext
  apply (cancel_epi (comparison A C E B h_quasiFinite h_openC hE h_injE l hl ≫
    comparison A B₀ C B h_quasiFinite h_open₀ h_openC h_injC i₀ h₀)).mp
  rw [Category.assoc, commonRefinementIso_triangle, c₁, c₀,
    Category.assoc, commonRefinementIso_triangle]

/-- Refinement maps with the same prescribed map to the open target induce the
same comparison, since injectivity makes the refinement maps equal. -/
theorem comparison_eq (h_inj : Function.Injective (algebraMap B₁ B)) (i j : B₀ →ₐ[A] B₁)
    (hi : (algebraMap B₁ B).comp i.toRingHom = algebraMap B₀ B)
    (hj : (algebraMap B₁ B).comp j.toRingHom = algebraMap B₀ B) :
    comparison A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj i hi =
      comparison A B₀ B₁ B h_quasiFinite h_open₀ h_open₁ h_inj j hj := by
  have hij : i = j := by
    ext x
    apply h_inj
    exact (congrArg (fun f : B₀ →+* B ↦ f x) hi).trans
      (congrArg (fun f : B₀ →+* B ↦ f x) hj).symm
  subst j
  rfl

/-- The canonical identifications through a common refinement satisfy the cocycle law.
Together with `commonRefinementIso_independent`, this gives the same law after changing
any of the common refinements. -/
theorem commonRefinementIso_cocycle
    (h_injC : Function.Injective (algebraMap C B))
    (i₀ : B₀ →ₐ[A] C) (i₁ : B₁ →ₐ[A] C) (i₂ : B₂ →ₐ[A] C)
    (h₀ : (algebraMap C B).comp i₀.toRingHom = algebraMap B₀ B)
    (h₁ : (algebraMap C B).comp i₁.toRingHom = algebraMap B₁ B)
    (h₂ : (algebraMap C B).comp i₂.toRingHom = algebraMap B₂ B) :
    commonRefinementIso A B₀ B₁ C B h_quasiFinite h_open₀ h_open₁ h_openC h_injC
        i₀ i₁ h₀ h₁ ≪≫
        commonRefinementIso A B₁ B₂ C B h_quasiFinite h_open₁ h_open₂ h_openC h_injC
          i₁ i₂ h₁ h₂ =
      commonRefinementIso A B₀ B₂ C B h_quasiFinite h_open₀ h_open₂ h_openC h_injC
        i₀ i₂ h₀ h₂ := by
  apply Iso.ext
  simp [commonRefinementIso]

end CanonicalComparison

end Algebra.RelativeDualizingModule
