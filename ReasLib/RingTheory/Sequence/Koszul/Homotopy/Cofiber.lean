module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.Embedding.Extend
public import ReasLib.Algebra.Homology.Embedding.UpNat
public import ReasLib.Algebra.Homology.Homotopy.CofiberScalarMul
public import ReasLib.RingTheory.Sequence.Koszul.Family
public import ReasLib.RingTheory.Sequence.Koszul.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul complexes and homotopy cofibers of products

Adjoining a scalar to a linear form turns the product-scalar cofiber comparison into the
corresponding comparison for Koszul complexes. The same statement is exposed for finite families.

@stack 0628
@stack 0629
@stack 062B
@stack 062C
-/

@[expose] public section

open CategoryTheory ComplexShape Limits HomologicalComplex ModuleCat exteriorPower
open HomologicalComplex.homotopyCofiber

noncomputable section

universe u

namespace KoszulComplex

variable {R : Type u} [CommRing R]

namespace Cofiber

variable {E : Type u} [AddCommGroup E] [Module R E]

/-- The degree-`n + 1` split map from the exterior power of `E × R` to the two summands of the
scalar homotopy cofiber. -/
@[stacks 0628 "forward exterior-power splitting"]
noncomputable def succSplitHom (n : ℕ) :
    (ModuleCat.of R (E × R)).exteriorPower (n + 1) ⟶
      (ModuleCat.of R E).exteriorPower n ⊞ (ModuleCat.of R E).exteriorPower (n + 1) :=
  biprod.lift
    (ModuleCat.ofHom (koszulDifferentialLinearMap (LinearMap.snd R E R) n) ≫
      ModuleCat.exteriorPower.map (ModuleCat.ofHom (LinearMap.fst R E R)) n)
    (ModuleCat.exteriorPower.map (ModuleCat.ofHom (LinearMap.fst R E R)) (n + 1))

/-- The inverse degree-`n + 1` split map, using the left wedge with `(0, 1)` on the lower
summand. -/
@[stacks 0628 "inverse exterior-power splitting"]
noncomputable def succSplitInv (n : ℕ) :
    (ModuleCat.of R E).exteriorPower n ⊞ (ModuleCat.of R E).exteriorPower (n + 1) ⟶
      (ModuleCat.of R (E × R)).exteriorPower (n + 1) :=
  biprod.desc
    (ModuleCat.exteriorPower.map (ModuleCat.ofHom (LinearMap.inl R E R)) n ≫
      ModuleCat.ofHom (koszulLeftWedge ((0 : E), (1 : R)) n))
    (ModuleCat.exteriorPower.map (ModuleCat.ofHom (LinearMap.inl R E R)) (n + 1))

/-- The inverse split followed by the forward split is the identity. -/
theorem succSplitInv_hom_id (n : ℕ) :
    succSplitInv (R := R) (E := E) n ≫ succSplitHom (R := R) (E := E) n = 𝟙 _ := by
  have hz (m : ℕ) (v : Fin (m + 1) → E) :
      koszulDifferentialLinearMap (LinearMap.snd R E R) m
        (exteriorPower.ιMulti R (m + 1) (fun i ↦ (v i, (0 : R)))) = 0 := by
    rw [koszulDifferentialLinearMap_apply_ιMulti_eq_sum]
    simp
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp only [succSplitInv, succSplitHom, biprod.inl_desc_assoc,
        Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inl_fst]
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      ext v
      change exteriorPower.map n (LinearMap.fst R E R)
        (koszulDifferentialLinearMap (LinearMap.snd R E R) n
          (koszulLeftWedge ((0 : E), (1 : R)) n
            (exteriorPower.map n (LinearMap.inl R E R) (exteriorPower.ιMulti R n v)))) =
        exteriorPower.ιMulti R n v
      rw [exteriorPower.map_apply_ιMulti]
      have hc : koszulDifferentialLinearMap (LinearMap.snd R E R) n
          (koszulLeftWedge ((0 : E), (1 : R)) n
            (exteriorPower.ιMulti R n (fun i ↦ (v i, (0 : R))))) =
          exteriorPower.ιMulti R n (fun i ↦ (v i, (0 : R))) := by
        apply Subtype.ext
        rw [koszulDifferentialLinearMap_apply_coe, koszulLeftWedge_apply_coe,
          CliffordAlgebra.contractLeft_ι_mul]
        have hv : CliffordAlgebra.contractLeft (LinearMap.snd R E R)
            (ExteriorAlgebra.ιMulti R n (fun i ↦ (v i, (0 : R)))) = 0 :=
          CliffordAlgebra.contractLeft_ιMulti_eq_zero _ _ (fun _ ↦ rfl)
        simpa only [exteriorPower.ιMulti_apply_coe, LinearMap.snd_apply,
          one_smul, hv, mul_zero, sub_zero]
      simp only [Function.comp_def, LinearMap.inl_apply]
      rw [hc, exteriorPower.map_apply_ιMulti]
      rfl
    · simp only [succSplitInv, succSplitHom, biprod.inl_desc_assoc,
        Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inl_snd]
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      ext v
      change exteriorPower.map (n + 1) (LinearMap.fst R E R)
        (koszulLeftWedge ((0 : E), (1 : R)) n
          (exteriorPower.map n (LinearMap.inl R E R) (exteriorPower.ιMulti R n v))) = 0
      rw [exteriorPower.map_apply_ιMulti, koszulLeftWedge_apply_ιMulti,
        exteriorPower.map_apply_ιMulti]
      exact (exteriorPower.ιMulti R (n + 1)).map_coord_zero 0 (by rfl)
  · apply biprod.hom_ext
    · simp only [succSplitInv, succSplitHom, biprod.inr_desc_assoc,
        Category.assoc, biprod.lift_fst, Category.comp_id, biprod.inr_fst]
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      ext v
      change exteriorPower.map n (LinearMap.fst R E R)
        (koszulDifferentialLinearMap (LinearMap.snd R E R) n
          (exteriorPower.map (n + 1) (LinearMap.inl R E R)
            (exteriorPower.ιMulti R (n + 1) v))) = 0
      rw [exteriorPower.map_apply_ιMulti]
      simp only [Function.comp_def, LinearMap.inl_apply]
      rw [hz]
      exact map_zero _
    · simp only [succSplitInv, succSplitHom, biprod.inr_desc_assoc,
        Category.assoc, biprod.lift_snd, Category.comp_id, biprod.inr_snd]
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      ext v
      change exteriorPower.map (n + 1) (LinearMap.fst R E R)
        (exteriorPower.map (n + 1) (LinearMap.inl R E R)
          (exteriorPower.ιMulti R (n + 1) v)) = exteriorPower.ιMulti R (n + 1) v
      rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
      rfl

/-- The exterior-power map is the restriction of the exterior-algebra map. -/
private theorem map_coe {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (n : ℕ) (x : ⋀[R]^n M) :
    (exteriorPower.map n f x : ExteriorAlgebra R N) = ExteriorAlgebra.map f x := by
  have h : (Submodule.subtype (⋀[R]^n N)).comp (exteriorPower.map n f) =
      (ExteriorAlgebra.map f).toLinearMap.comp (Submodule.subtype (⋀[R]^n M)) := by
    apply exteriorPower.linearMap_ext
    ext v
    simp [exteriorPower.map_apply_ιMulti]
  exact LinearMap.congr_fun h x

/-- Splitting off the final rank-one summand in the full exterior algebra. -/
private theorem split_algebra (x : ExteriorAlgebra R (E × R)) :
    ExteriorAlgebra.ι R ((0 : E), (1 : R)) *
        ExteriorAlgebra.map ((LinearMap.inl R E R).comp (LinearMap.fst R E R))
          (CliffordAlgebra.contractLeft (LinearMap.snd R E R) x) +
      ExteriorAlgebra.map ((LinearMap.inl R E R).comp (LinearMap.fst R E R)) x = x := by
  let P := ExteriorAlgebra.map ((LinearMap.inl R E R).comp (LinearMap.fst R E R))
  let z := ExteriorAlgebra.ι R ((0 : E), (1 : R))
  change z * P (CliffordAlgebra.contractLeft (LinearMap.snd R E R) x) + P x = x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [P]
  | add x y hx hy => simp only [map_add, mul_add]; rw [add_add_add_comm, hx, hy]
  | ι_mul x e hx =>
      have he : ExteriorAlgebra.ι R e =
          ExteriorAlgebra.ι R (e.1, (0 : R)) + e.2 • z := by
        change ExteriorAlgebra.ι R e = ExteriorAlgebra.ι R (e.1, (0 : R)) +
          e.2 • ExteriorAlgebra.ι R ((0 : E), (1 : R))
        rw [← map_smul, ← map_add]
        congr 1
        ext <;> simp [z]
      have hp : P (ExteriorAlgebra.ι R e) = ExteriorAlgebra.ι R (e.1, (0 : R)) := by
        simp [P]
      have hswap : z * ExteriorAlgebra.ι R (e.1, (0 : R)) =
          -(ExteriorAlgebra.ι R (e.1, (0 : R)) * z) := by
        exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      have hzx : z * x = z * P x := by
        conv_lhs => rw [← hx]
        rw [mul_add, ← mul_assoc, show z * z = 0 from ExteriorAlgebra.ι_sq_zero _,
          zero_mul, zero_add]
      rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, hp, map_mul, hp]
      change z * (e.2 • P x - ExteriorAlgebra.ι R (e.1, (0 : R)) *
        P (CliffordAlgebra.contractLeft (LinearMap.snd R E R) x)) +
        ExteriorAlgebra.ι R (e.1, (0 : R)) * P x = ExteriorAlgebra.ι R e * x
      rw [he, add_mul, smul_mul_assoc, hzx, mul_sub, mul_smul_comm,
        ← mul_assoc z, hswap, neg_mul, sub_neg_eq_add, mul_assoc]
      rw [add_assoc, ← mul_add, hx]
      exact add_comm _ _

/-- The forward split followed by the inverse split is the identity. -/
theorem succSplitHom_inv_id (n : ℕ) :
    succSplitHom (R := R) (E := E) n ≫ succSplitInv (R := R) (E := E) n = 𝟙 _ := by
  rw [succSplitHom, succSplitInv, biprod.lift_desc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (koszulLeftWedge ((0 : E), (1 : R)) n
      (exteriorPower.map n (LinearMap.inl R E R)
        (exteriorPower.map n (LinearMap.fst R E R)
          (koszulDifferentialLinearMap (LinearMap.snd R E R) n x))) :
        ExteriorAlgebra R (E × R)) +
    (exteriorPower.map (n + 1) (LinearMap.inl R E R)
      (exteriorPower.map (n + 1) (LinearMap.fst R E R) x) :
        ExteriorAlgebra R (E × R)) = x.val
  simp only [koszulLeftWedge_apply_coe, map_coe,
    koszulDifferentialLinearMap_apply_coe, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  exact split_algebra x.val

/-- The canonical degree-`n + 1` decomposition of the exterior power of `E × R`. -/
@[stacks 0628 "exterior-power splitting isomorphism"]
noncomputable def succSplitIso (n : ℕ) :
    (ModuleCat.of R (E × R)).exteriorPower (n + 1) ≅
      (ModuleCat.of R E).exteriorPower n ⊞ (ModuleCat.of R E).exteriorPower (n + 1) :=
  (LinearEquiv.ofLinear
    (succSplitHom (R := R) (E := E) n).hom
    (succSplitInv (R := R) (E := E) n).hom
    (congrArg ModuleCat.Hom.hom (succSplitInv_hom_id (R := R) (E := E) n))
    (congrArg ModuleCat.Hom.hom (succSplitHom_inv_id (R := R) (E := E) n))).toModuleIso

/-- Degree zero has no predecessor in the downward complex shape. -/
theorem not_rel_zero_next : ¬(ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
  intro h
  change (ComplexShape.down ℕ).next 0 + 1 = 0 at h
  omega

/-- The successor degree is related to its predecessor in the downward complex shape. -/
theorem rel_succ (n : ℕ) : (ComplexShape.down ℕ).Rel (n + 1) n := rfl

/-- The degreewise comparison between the Koszul complex of an adjoined scalar and the scalar
homotopy cofiber. -/
@[stacks 0628 "degreewise Koszul-cofiber comparison"]
noncomputable def componentIso (φ : E →ₗ[R] R) (f : R) (n : ℕ) :
    (koszulComplex (koszulCoprodScalarLinearMap φ f)).X n ≅
      (homotopyCofiber (f • 𝟙 (koszulComplex φ))).X n :=
  let α := f • 𝟙 (koszulComplex φ)
  match n with
  | 0 =>
      ModuleCat.exteriorPower.iso₀ (ModuleCat.of R (E × R)) ≪≫
        (ModuleCat.exteriorPower.iso₀ (ModuleCat.of R E)).symm ≪≫
        (XIso α 0 not_rel_zero_next).symm
  | n + 1 =>
      succSplitIso n ≪≫
        (XIsoBiprod α (n + 1) n (rel_succ n)).symm

/-- Contraction commutes with an exterior-algebra map intertwining the forms. -/
private theorem contract_map {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (ψ : M →ₗ[R] N)
    (φ : M →ₗ[R] R) (χ : N →ₗ[R] R) (h : χ.comp ψ = φ)
    (x : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft χ (ExteriorAlgebra.map ψ x) =
      ExteriorAlgebra.map ψ (CliffordAlgebra.contractLeft φ x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp [hx, hy]
  | ι_mul x e hx =>
      have he : χ (ψ e) = φ e := LinearMap.congr_fun h e
      simp [CliffordAlgebra.contractLeft_ι_mul, he, hx]

private theorem inl_componentIso_inv (φ : E →ₗ[R] R) (f : R) (n : ℕ) :
    inlX (f • 𝟙 (koszulComplex φ)) n (n + 1) (rel_succ n) ≫
        (componentIso φ f (n + 1)).inv =
      ModuleCat.exteriorPower.map (ModuleCat.ofHom (LinearMap.inl R E R)) n ≫
        ModuleCat.ofHom (koszulLeftWedge ((0 : E), (1 : R)) n) := by
  simp [componentIso, inlX, succSplitIso, succSplitInv,
    LinearEquiv.toModuleIso, LinearEquiv.ofLinear]
  change biprod.inl ≫ succSplitInv (R := R) (E := E) n = _
  simp [succSplitInv]
  rfl

private theorem inr_componentIso_inv (φ : E →ₗ[R] R) (f : R) (n : ℕ) :
    inrX (f • 𝟙 (koszulComplex φ)) n ≫ (componentIso φ f n).inv =
      ModuleCat.exteriorPower.map (ModuleCat.ofHom (LinearMap.inl R E R)) n := by
  cases n with
  | zero =>
      simp only [componentIso, Iso.trans_inv, Iso.symm_inv]
      rw [show inrX (f • 𝟙 (koszulComplex φ)) 0 =
        (XIso (f • 𝟙 (koszulComplex φ)) 0 not_rel_zero_next).inv by
          simp [inrX, not_rel_zero_next]]
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [← cancel_mono (ModuleCat.exteriorPower.iso₀ (ModuleCat.of R (E × R))).hom]
      simp
  | succ n =>
      rw [← inr_XIsoBiprod_inv _ n (n + 1) (rel_succ n)]
      simp [componentIso, succSplitIso, succSplitInv,
        LinearEquiv.toModuleIso, LinearEquiv.ofLinear]
      change biprod.inr ≫ succSplitInv (R := R) (E := E) n = _
      simp [succSplitInv]

private theorem inl_differential (φ : E →ₗ[R] R) (f : R) (n : ℕ) :
    ModuleCat.exteriorPower.map (ModuleCat.ofHom (LinearMap.inl R E R)) (n + 1) ≫
        koszulDifferential (koszulCoprodScalarLinearMap φ f) n =
      koszulDifferential φ n ≫
        ModuleCat.exteriorPower.map (ModuleCat.ofHom (LinearMap.inl R E R)) n := by
  apply ModuleCat.hom_ext
  ext x
  apply Subtype.ext
  change CliffordAlgebra.contractLeft (koszulCoprodScalarLinearMap φ f)
      (exteriorPower.map (n + 1) (LinearMap.inl R E R) x : ExteriorAlgebra R (E × R)) =
    (exteriorPower.map n (LinearMap.inl R E R) (koszulDifferentialLinearMap φ n x) :
      ExteriorAlgebra R (E × R))
  simp only [map_coe, koszulDifferentialLinearMap_apply_coe]
  exact contract_map (LinearMap.inl R E R) φ (koszulCoprodScalarLinearMap φ f)
    (by ext; simp) x.val

set_option backward.isDefEq.respectTransparency false in
private theorem wedge_differential (φ : E →ₗ[R] R) (f : R) (n : ℕ) :
    ModuleCat.exteriorPower.map (ModuleCat.ofHom (LinearMap.inl R E R)) (n + 1) ≫
        ModuleCat.ofHom (koszulLeftWedge ((0 : E), (1 : R)) (n + 1)) ≫
        koszulDifferential (koszulCoprodScalarLinearMap φ f) (n + 1) =
      ModuleCat.ofHom
        (-(koszulLeftWedge ((0 : E), (1 : R)) n).comp
            ((exteriorPower.map n (LinearMap.inl R E R)).comp
              (koszulDifferentialLinearMap φ n)) +
          f • exteriorPower.map (n + 1) (LinearMap.inl R E R)) := by
  apply ModuleCat.hom_ext
  ext x
  apply Subtype.ext
  change CliffordAlgebra.contractLeft (koszulCoprodScalarLinearMap φ f)
      (koszulLeftWedge ((0 : E), (1 : R)) (n + 1)
        (exteriorPower.map (n + 1) (LinearMap.inl R E R) x) : ExteriorAlgebra R (E × R)) = _
  rw [koszulLeftWedge_apply_coe, CliffordAlgebra.contractLeft_ι_mul]
  simp only [koszulCoprodScalarLinearMap_apply, map_zero, one_mul, zero_add, map_coe]
  rw [contract_map (LinearMap.inl R E R) φ _ (by ext; simp [koszulCoprodScalarLinearMap_apply])]
  change f • ExteriorAlgebra.map (LinearMap.inl R E R) x.val -
      ExteriorAlgebra.ι R ((0 : E), (1 : R)) *
        ExteriorAlgebra.map (LinearMap.inl R E R) (CliffordAlgebra.contractLeft φ x.val) =
    -(koszulLeftWedge ((0 : E), (1 : R)) n
      (exteriorPower.map n (LinearMap.inl R E R) (koszulDifferentialLinearMap φ n x)) :
        ExteriorAlgebra R (E × R)) +
      f • (exteriorPower.map (n + 1) (LinearMap.inl R E R) x : ExteriorAlgebra R (E × R))
  simp only [koszulLeftWedge_apply_coe, map_coe, koszulDifferentialLinearMap_apply_coe]
  exact sub_eq_neg_add _ _

private theorem wedge_differential_zero (φ : E →ₗ[R] R) (f : R) :
    ModuleCat.exteriorPower.map (ModuleCat.ofHom (LinearMap.inl R E R)) 0 ≫
        ModuleCat.ofHom (koszulLeftWedge ((0 : E), (1 : R)) 0) ≫
        koszulDifferential (koszulCoprodScalarLinearMap φ f) 0 =
      f • ModuleCat.exteriorPower.map (ModuleCat.ofHom (LinearMap.inl R E R)) 0 := by
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext
  ext v
  apply Subtype.ext
  change CliffordAlgebra.contractLeft (koszulCoprodScalarLinearMap φ f)
    (koszulLeftWedge ((0 : E), (1 : R)) 0
      (exteriorPower.map 0 (LinearMap.inl R E R) (exteriorPower.ιMulti R 0 v)) :
        ExteriorAlgebra R (E × R)) =
    f • (exteriorPower.map 0 (LinearMap.inl R E R) (exteriorPower.ιMulti R 0 v) :
      ExteriorAlgebra R (E × R))
  rw [exteriorPower.map_apply_ιMulti, koszulLeftWedge_apply_coe]
  simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply,
    mul_one, CliffordAlgebra.contractLeft_ι, koszulCoprodScalarLinearMap_apply,
    map_zero, one_mul, zero_add, Algebra.algebraMap_eq_smul_one]

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise comparison commutes with the Koszul and homotopy-cofiber differentials. -/
theorem componentIso_commSq (φ : E →ₗ[R] R) (f : R) (i j : ℕ)
    (hij : (ComplexShape.down ℕ).Rel i j) :
    CommSq
      (componentIso φ f i).hom
      ((koszulComplex (koszulCoprodScalarLinearMap φ f)).d i j)
      ((homotopyCofiber (f • 𝟙 (koszulComplex φ))).d i j)
      (componentIso φ f j).hom := by
  have hi : i = j + 1 := hij.symm
  subst i
  constructor
  rw [← cancel_epi (componentIso φ f (j + 1)).inv,
    ← cancel_mono (componentIso φ f j).inv]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply ext_from_X (f • 𝟙 (koszulComplex φ)) j (j + 1) (rel_succ j)
  · simp only [← Category.assoc, inl_componentIso_inv]
    cases j with
    | zero =>
        erw [homotopyCofiber_d, inlX_d' _ _ _ (rel_succ 0) not_rel_zero_next]
        simp only [Category.assoc, inr_componentIso_inv, HomologicalComplex.smul_f_apply, id_f,
          Linear.smul_comp, Category.id_comp, ChainComplex.of_d]
        exact (wedge_differential_zero φ f).symm
    | succ n =>
        erw [homotopyCofiber_d, inlX_d _ _ _ _ (rel_succ (n + 1)) (rel_succ n)]
        simp only [Preadditive.add_comp, Category.assoc, inl_componentIso_inv,
          inr_componentIso_inv, Preadditive.neg_comp, HomologicalComplex.smul_f_apply, id_f,
          Linear.smul_comp, Category.id_comp, ChainComplex.of_d]
        exact (wedge_differential φ f n).symm
  · simp only [← Category.assoc, inr_componentIso_inv]
    erw [homotopyCofiber_d, inrX_d]
    simp only [Category.assoc, inr_componentIso_inv, ChainComplex.of_d]
    exact (inl_differential φ f j).symm

/-- Lemma 15.28.7: adjoining multiplication by `f` to a linear form identifies its Koszul
complex with the homotopy cofiber of multiplication by `f` on the original Koszul complex. -/
@[stacks 0628 "Lemma 15.28.7"]
noncomputable def coprodScalarIso (φ : E →ₗ[R] R) (f : R) :
    koszulComplex (koszulCoprodScalarLinearMap φ f) ≅
      homotopyCofiber (f • 𝟙 (koszulComplex φ)) :=
  Hom.isoOfComponents (componentIso φ f)
    (fun i j hij ↦ (componentIso_commSq φ f i j hij).w)

end Cofiber

namespace Family

/-- A permutation of the coefficient family is intertwined by the corresponding
permutation of coordinates in the finite free module. -/
theorem linearForm_reindex {r : ℕ} (f : Fin r → R) (σ : Equiv.Perm (Fin r)) :
    (koszulLinearForm f).comp
        (LinearEquiv.piCongrLeft' R (fun _ : Fin r ↦ R) σ).toLinearMap =
      koszulLinearForm (f ∘ σ) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, koszulLinearForm, Module.piEquiv_apply_apply]
  change (∑ i, x (σ.symm i) • f i) = ∑ i, x i • f (σ i)
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.sum_comp σ (fun i ↦ x (σ.symm i) • f i)).symm

/-- Permuting a finite Koszul family gives a specified isomorphism of chain
complexes. Its two maps are the exterior powers of the coordinate permutation
and its inverse. -/
noncomputable def reindexIso {r : ℕ} (f : Fin r → R) (σ : Equiv.Perm (Fin r)) :
    family (f ∘ σ) ≅ family f := by
  let e := LinearEquiv.piCongrLeft' R (fun _ : Fin r ↦ R) σ
  have he : (koszulLinearForm f).comp e.toLinearMap = koszulLinearForm (f ∘ σ) :=
    linearForm_reindex f σ
  have he' : (koszulLinearForm (f ∘ σ)).comp e.symm.toLinearMap =
      koszulLinearForm f := by
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun he (e.symm x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using h.symm
  refine ⟨KoszulComplex.map e.toLinearMap he,
    KoszulComplex.map e.symm.toLinearMap he', ?_, ?_⟩
  · apply HomologicalComplex.Hom.ext
    funext n
    exact ((ModuleCat.exteriorPower.functor R n).mapIso e.toModuleIso).hom_inv_id
  · apply HomologicalComplex.Hom.ext
    funext n
    exact ((ModuleCat.exteriorPower.functor R n).mapIso e.toModuleIso).inv_hom_id

/-- The canonical linear equivalence splitting the final coordinate from a vector indexed by
`Fin (r + 1)`. -/
@[stacks 0629 "splitting the last coordinate of a finite family"]
noncomputable def snocLinearEquiv (r : ℕ) :
    ((Fin r → R) × R) ≃ₗ[R] (Fin (r + 1) → R) :=
  ((LinearEquiv.piCongrLeft R (fun _ : Option (Fin r) ↦ R) finSuccEquivLast) ≪≫ₗ
      LinearEquiv.piOptionEquivProd R ≪≫ₗ
      LinearEquiv.prodComm R R (Fin r → R)).symm

/-- The finite-family linear form agrees with the coproduct-scalar form after applying the
inverse final-coordinate split. -/
theorem linearForm_snoc_comp_symm {r : ℕ} (fs : Fin r → R) (a : R) :
    (koszulCoprodScalarLinearMap (koszulLinearForm fs) a).comp
        (snocLinearEquiv r).symm.toLinearMap =
      koszulLinearForm (Fin.snoc fs a) := by
  apply LinearMap.ext
  intro x
  change koszulCoprodScalarLinearMap (koszulLinearForm fs) a
    ((snocLinearEquiv r).symm x) = koszulLinearForm (Fin.snoc fs a) x
  rw [koszulCoprodScalarLinearMap_apply]
  simp [koszulLinearForm, Module.piEquiv_apply_apply, Fin.sum_univ_castSucc,
    snocLinearEquiv, LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft',
    LinearEquiv.piOptionEquivProd, LinearEquiv.prodComm]

/-- The finite-family linear form agrees with the coproduct-scalar form after applying the
forward final-coordinate split. -/
theorem linearForm_snoc_comp {r : ℕ} (fs : Fin r → R) (a : R) :
    (koszulLinearForm (Fin.snoc fs a)).comp (snocLinearEquiv r).toLinearMap =
      koszulCoprodScalarLinearMap (koszulLinearForm fs) a := by
  apply LinearMap.ext
  intro x
  simpa using (LinearMap.congr_fun (linearForm_snoc_comp_symm fs a)
    (snocLinearEquiv r x)).symm

/-- The forward Koszul map from a snoc family to its coproduct-scalar presentation. -/
@[stacks 0629 "forward snoc-family Koszul map"]
noncomputable def snocCoprodHom {r : ℕ} (fs : Fin r → R) (a : R) :
    family (Fin.snoc fs a) ⟶ koszulComplex (koszulCoprodScalarLinearMap (koszulLinearForm fs) a) :=
  KoszulComplex.map (snocLinearEquiv r).symm.toLinearMap (linearForm_snoc_comp_symm fs a)

/-- The inverse Koszul map from the coproduct-scalar presentation to a snoc family. -/
@[stacks 0629 "inverse snoc-family Koszul map"]
noncomputable def snocCoprodInv {r : ℕ} (fs : Fin r → R) (a : R) :
    koszulComplex (koszulCoprodScalarLinearMap (koszulLinearForm fs) a) ⟶
      family (Fin.snoc fs a) :=
  KoszulComplex.map (snocLinearEquiv r).toLinearMap (linearForm_snoc_comp fs a)

/-- The snoc-to-coproduct map followed by its inverse is the identity. -/
theorem snocCoprodHom_inv_id {r : ℕ} (fs : Fin r → R) (a : R) :
    snocCoprodHom fs a ≫ snocCoprodInv fs a = 𝟙 (family (Fin.snoc fs a)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ((ModuleCat.exteriorPower.functor R n).mapIso
    (snocLinearEquiv (R := R) r).toModuleIso).inv_hom_id

/-- The coproduct-to-snoc map followed by its inverse is the identity. -/
theorem snocCoprodInv_hom_id {r : ℕ} (fs : Fin r → R) (a : R) :
    snocCoprodInv fs a ≫ snocCoprodHom fs a =
      𝟙 (koszulComplex (koszulCoprodScalarLinearMap (koszulLinearForm fs) a)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ((ModuleCat.exteriorPower.functor R n).mapIso
    (snocLinearEquiv (R := R) r).toModuleIso).hom_inv_id

/-- The Koszul complex of a snoc family is canonically isomorphic to the coproduct-scalar
presentation of its final member. -/
@[stacks 0629 "snoc-family Koszul isomorphism"]
noncomputable def snocCoprodIso {r : ℕ} (fs : Fin r → R) (a : R) :
    family (Fin.snoc fs a) ≅ koszulComplex (koszulCoprodScalarLinearMap (koszulLinearForm fs) a) :=
  CategoryTheory.Iso.mk (snocCoprodHom fs a) (snocCoprodInv fs a)
    (snocCoprodHom_inv_id fs a) (snocCoprodInv_hom_id fs a)

/-- Lemma 15.28.8: a finite-family Koszul complex is canonically isomorphic to the homotopy
cofiber of multiplication by its final entry on the Koszul complex of the truncated family. -/
@[stacks 0629 "Lemma 15.28.8"]
noncomputable def truncateLastIsoCofiber {r : ℕ} (f : Fin (r + 1) → R) :
    family f ≅ homotopyCofiber ((f (Fin.last r)) • 𝟙 (family (Fin.init f))) :=
  eqToIso (congrArg family (Fin.snoc_init_self f)).symm ≪≫
    snocCoprodIso (Fin.init f) (f (Fin.last r)) ≪≫
    Cofiber.coprodScalarIso (koszulLinearForm (Fin.init f)) (f (Fin.last r))

end Family

namespace Cofiber

variable {E : Type u} [AddCommGroup E] [Module R E]

/-- The partial inverse indices used by the two extensions agree after negating
integer chain degrees. This includes degrees outside the image of `ℕ`. -/
theorem chainCochainEmbedding_r (i : ℤ) :
    ComplexShape.embeddingDownNatInt.r (-i) = ComplexShape.embeddingDownNat.r i := by
  obtain hi | ⟨n, hn⟩ := (ComplexShape.embeddingDownNat.r i).eq_none_or_eq_some
  · rw [hi]
    apply ComplexShape.Embedding.r_eq_none
    intro n hn
    have hni : ComplexShape.embeddingDownNat.f n = i := by
      change -(n : ℤ) = i
      change (n : ℤ) = -i at hn
      omega
    have h := ComplexShape.embeddingDownNat.r_eq_some hni
    rw [hi] at h
    cases h
  · have hni := ComplexShape.embeddingDownNat.f_eq_of_r_eq_some hn
    have hni' : ComplexShape.embeddingDownNatInt.f n = -i := by
      change (n : ℤ) = -i
      change -(n : ℤ) = i at hni
      omega
    rw [ComplexShape.embeddingDownNatInt.r_eq_some hni', hn]

/-- Reindexing the integer chain extension by negation gives the actual cochain
extension used by the powered Koszul tower. Both maps are degreewise transports
along the proved equality of partial inverse indices. -/
noncomputable def chainCochainExtendIso (K : ChainComplex (ModuleCat R) ℕ) :
    ((ChainComplex.chainToCochain (ModuleCat R)).obj
      (K.extend ComplexShape.embeddingDownNatInt) : CochainComplex (ModuleCat R) ℤ) ≅
        K.extend ComplexShape.embeddingDownNat :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ eqToIso (congrArg (HomologicalComplex.extend.X K) (chainCochainEmbedding_r i)))
    (fun i j _ ↦ by
      have h (a a' b b' : Option ℕ) (ha : a = a') (hb : b = b') :
          (eqToIso (congrArg (HomologicalComplex.extend.X K) ha)).hom ≫
              HomologicalComplex.extend.d K a' b' =
            HomologicalComplex.extend.d K a b ≫
              (eqToIso (congrArg (HomologicalComplex.extend.X K) hb)).hom := by
        subst a'
        subst b'
        simp
      exact h _ _ _ _ (chainCochainEmbedding_r i) (chainCochainEmbedding_r j))

/-- The extension comparison is natural in every map of natural chain complexes. -/
theorem chainCochainExtendIso_naturality
    {K L : ChainComplex (ModuleCat R) ℕ} (φ : K ⟶ L) :
    (ChainComplex.chainToCochain (ModuleCat R)).map
        ((ComplexShape.embeddingDownNatInt.extendFunctor (ModuleCat R)).map φ) ≫
        (chainCochainExtendIso L).hom =
      (chainCochainExtendIso K).hom ≫
        (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat R)).map φ := by
  apply HomologicalComplex.Hom.ext
  funext i
  have h (a b : Option ℕ) (hab : a = b) :
      HomologicalComplex.extend.mapX φ a ≫
          (eqToIso (congrArg (HomologicalComplex.extend.X L) hab)).hom =
        (eqToIso (congrArg (HomologicalComplex.extend.X K) hab)).hom ≫
          HomologicalComplex.extend.mapX φ b := by
    subst b
    simp
  exact h _ _ (chainCochainEmbedding_r i)


private theorem neg_not_image (i : ℤ) (hi : i < 0) :
    ∀ n : ℕ, ComplexShape.embeddingDownNatInt.f n ≠ i := by
  intro n h
  change (n : ℤ) = i at h
  omega

/-- Degreewise comparison between extending a natural homotopy cofiber and taking the
integer homotopy cofiber of the extension. -/
noncomputable def extCofComponent (φ : E →ₗ[R] R) (f : R) (i : ℤ) :
    ((homotopyCofiber (f • 𝟙 (koszulComplex φ))).extend
      ComplexShape.embeddingDownNatInt).X i ≅
    (homotopyCofiber
      (f • 𝟙 ((koszulComplex φ).extend ComplexShape.embeddingDownNatInt))).X i := by
  let e := ComplexShape.embeddingDownNatInt
  let α := f • 𝟙 (koszulComplex φ)
  let β := f • 𝟙 ((koszulComplex φ).extend e)
  exact match i with
  | .ofNat 0 => by
    let hzero : IsZero (((koszulComplex φ).extend e).X (-1 : ℤ)) :=
      HomologicalComplex.isZero_extend_X _ e _ (by
        intro n hn
        change (n : ℤ) = (-1 : ℤ) at hn
        omega)
    exact (HomologicalComplex.extendXIso (homotopyCofiber α) e rfl).trans
      ((homotopyCofiber.XIso α 0 not_rel_zero_next).trans
        ((HomologicalComplex.extendXIso (koszulComplex φ) e rfl).symm.trans
          ((isoZeroBiprod hzero).trans
          (homotopyCofiber.XIsoBiprod
            β 0 (-1)
            (by change (0 : ℤ) = (-1 : ℤ) + 1; rfl)).symm)))
  | .ofNat (n + 1) => by
    let p : (koszulComplex φ).X n ≅
        ((koszulComplex φ).extend e).X n :=
      (HomologicalComplex.extendXIso (koszulComplex φ) e rfl).symm
    let q : (koszulComplex φ).X (n + 1) ≅
        ((koszulComplex φ).extend e).X (n + 1) :=
      (HomologicalComplex.extendXIso (koszulComplex φ) e rfl).symm
    exact (HomologicalComplex.extendXIso (homotopyCofiber α) e rfl).trans
      ((homotopyCofiber.XIsoBiprod α (n + 1) n (rel_succ n)).trans
        ((biprod.mapIso p q).trans
          (homotopyCofiber.XIsoBiprod
            β (n + 1) n
            (by change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; omega)).symm))
  | .negSucc n => by
    exact IsZero.iso
      (HomologicalComplex.isZero_extend_X _ e _ (by
        intro m hm
        change (m : ℤ) = Int.negSucc n at hm
        omega))
      (homotopyCofiber.isZero_X
        β _
        (HomologicalComplex.isZero_extend_X _ e _ (by
          intro m hm
          change (m : ℤ) = Int.negSucc n at hm
          omega))
        (fun j hj => HomologicalComplex.isZero_extend_X _ e j (by
          intro m hm
          have hj' : j + 1 = (Int.negSucc n : ℤ) := by exact hj
          change (m : ℤ) = j at hm
          have hneg : (Int.negSucc n : ℤ) < 0 := by simp
          omega)))

-- The cone's degree objects must be transparent for the coordinate calculation.
set_option allowUnsafeReducibility true in
attribute [local reducible] HomologicalComplex.homotopyCofiber

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem inl_extCofComponent_inv (φ : E →ₗ[R] R) (f : R) (n : ℕ) :
    inlX (f • 𝟙 ((koszulComplex φ).extend ComplexShape.embeddingDownNatInt))
        (n : ℤ) (n + 1) (by change (n : ℤ) + 1 = n + 1; rfl) ≫
        (extCofComponent φ f (n + 1)).inv =
      (HomologicalComplex.extendXIso (koszulComplex φ)
        ComplexShape.embeddingDownNatInt (i := n) rfl).hom ≫
      inlX (f • 𝟙 (koszulComplex φ)) n (n + 1) (rel_succ n) ≫
      (HomologicalComplex.extendXIso (homotopyCofiber (f • 𝟙 (koszulComplex φ)))
        ComplexShape.embeddingDownNatInt (i := n + 1) (by push_cast; rfl)).inv := by
  change inlX (f • 𝟙 ((koszulComplex φ).extend ComplexShape.embeddingDownNatInt))
    (Int.ofNat n) (Int.ofNat (n + 1)) _ ≫
    (extCofComponent φ f (Int.ofNat (n + 1))).inv = _
  simp only [extCofComponent, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    biprod.mapIso_inv]
  erw [inlX_XIsoBiprod_hom_assoc, biprod.inl_map_assoc]
  erw [← inl_XIsoBiprod_inv_assoc (f • 𝟙 (koszulComplex φ)) n (n + 1) (rel_succ n)]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem inr_extCofComponent_inv (φ : E →ₗ[R] R) (f : R) (n : ℕ) :
    inrX (f • 𝟙 ((koszulComplex φ).extend ComplexShape.embeddingDownNatInt)) n ≫
        (extCofComponent φ f n).inv =
      (HomologicalComplex.extendXIso (koszulComplex φ)
        ComplexShape.embeddingDownNatInt (i := n) rfl).hom ≫
      inrX (f • 𝟙 (koszulComplex φ)) n ≫
      (HomologicalComplex.extendXIso (homotopyCofiber (f • 𝟙 (koszulComplex φ)))
        ComplexShape.embeddingDownNatInt (i := n) rfl).inv := by
  cases n with
  | zero =>
      change inrX (f • 𝟙 ((koszulComplex φ).extend ComplexShape.embeddingDownNatInt))
        (Int.ofNat 0) ≫ (extCofComponent φ f (Int.ofNat 0)).inv = _
      simp only [extCofComponent, Iso.trans_inv, Iso.symm_inv, isoZeroBiprod_inv,
        Category.assoc]
      erw [inrX_XIsoBiprod_hom_assoc, biprod.inr_snd_assoc]
      try rfl
  | succ n =>
      change inrX (f • 𝟙 ((koszulComplex φ).extend ComplexShape.embeddingDownNatInt))
        (Int.ofNat (n + 1)) ≫
        (extCofComponent φ f (Int.ofNat (n + 1))).inv = _
      simp only [extCofComponent, Iso.trans_inv, Iso.symm_inv, Category.assoc,
        biprod.mapIso_inv]
      erw [inrX_XIsoBiprod_hom_assoc, biprod.inr_map_assoc]
      erw [← inr_XIsoBiprod_inv_assoc (f • 𝟙 (koszulComplex φ)) n (n + 1) (rel_succ n)]

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise extension comparison commutes with differentials, including the
boundary at degree zero and the negative degrees outside the extension image. -/
theorem extCofComponent_commSq (φ : E →ₗ[R] R) (f : R) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) :
    (extCofComponent φ f i).hom ≫
        (homotopyCofiber (f • 𝟙 ((koszulComplex φ).extend
          ComplexShape.embeddingDownNatInt))).d i j =
      ((homotopyCofiber (f • 𝟙 (koszulComplex φ))).extend
        ComplexShape.embeddingDownNatInt).d i j ≫
        (extCofComponent φ f j).hom := by
  have hi : i = j + 1 := hij.symm
  subst i
  cases j with
  | negSucc n =>
      apply IsZero.eq_of_tgt
      exact (HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingDownNatInt _
        (neg_not_image _ (by simp))).of_iso (extCofComponent φ f (Int.negSucc n)).symm
  | ofNat n =>
      rw [← cancel_epi (extCofComponent φ f ((n : ℤ) + 1)).inv,
        ← cancel_mono (extCofComponent φ f (n : ℤ)).inv]
      simp only [← Category.assoc]
      erw [Iso.inv_hom_id, Category.id_comp]
      simp only [Category.assoc]
      erw [Iso.hom_inv_id, Category.comp_id]
      have hrel : (ComplexShape.down ℤ).Rel ((n : ℤ) + 1) n := rfl
      apply ext_from_X (f • 𝟙 ((koszulComplex φ).extend
        ComplexShape.embeddingDownNatInt)) (n : ℤ) (n + 1) hrel
      · simp only [← Category.assoc, inl_extCofComponent_inv]
        cases n with
        | zero =>
            erw [inlX_d _ _ _ (-1) hrel
              (by change (-1 : ℤ) + 1 = 0; rfl)]
            erw [HomologicalComplex.extend_d_from_eq_zero _ _ _ _ 0 rfl
              not_rel_zero_next]
            simp only [Preadditive.neg_comp, zero_comp, neg_zero, zero_add,
              Category.assoc, inr_extCofComponent_inv]
            erw [HomologicalComplex.extend_d_eq _ _ (i := 1) (j := 0) rfl rfl]
            simp [← Category.assoc, inlX_d' _ _ _ (rel_succ 0) not_rel_zero_next]
        | succ n =>
            erw [inlX_d _ _ _ (n : ℤ) hrel
              (by change (n : ℤ) + 1 = (n + 1 : ℕ); omega)]
            erw [HomologicalComplex.extend_d_eq _ _ (i := n + 1) (j := n) rfl rfl,
              HomologicalComplex.extend_d_eq _ _ (i := n + 1 + 1) (j := n + 1) rfl rfl]
            simp only [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc]
            erw [inl_extCofComponent_inv φ f n, inr_extCofComponent_inv φ f (n + 1)]
            simp only [Category.assoc]
            erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
              inlX_d_assoc _ _ _ _ (rel_succ (n + 1)) (rel_succ n)]
            simp [Category.assoc, Preadditive.comp_add, Preadditive.add_comp]
      · simp only [← Nat.cast_add_one, ← Category.assoc, inr_extCofComponent_inv]
        erw [inrX_d]
        erw [HomologicalComplex.extend_d_eq _ _ (i := n + 1) (j := n) rfl rfl,
          HomologicalComplex.extend_d_eq _ _ (i := n + 1) (j := n) rfl rfl]
        simp only [Category.assoc]
        erw [inr_extCofComponent_inv_assoc φ f (n + 1), inr_extCofComponent_inv φ f n]
        simp only [Category.assoc]
        erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, inrX_d_assoc]

/-- Integer extension of the Koszul scalar splitting. -/
@[stacks 0628 "integer extension of the Koszul-cofiber comparison"]
noncomputable def coprodScalarIntIso (φ : E →ₗ[R] R) (f : R) :
    (koszulComplex (koszulCoprodScalarLinearMap φ f)).extend
        ComplexShape.embeddingDownNatInt ≅
      homotopyCofiber (f • 𝟙 ((koszulComplex φ).extend
        ComplexShape.embeddingDownNatInt)) := by
  let F := ComplexShape.embeddingDownNatInt.extendFunctor (ModuleCat R)
  exact F.mapIso (coprodScalarIso φ f) ≪≫
    HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ extCofComponent φ f i)
      (fun i j hij ↦ (extCofComponent_commSq φ f i j hij))

end Cofiber

/-- Lemma 15.28.10: after adjoining scalar multiplication by `f`, `g`, and `f * g` to a linear
form `φ`, the Koszul complex for `f * g` is homotopy equivalent to the cofiber of a map from the
degree-one shift of the `f`-complex to the `g`-complex.

The comparison takes place among integer-indexed chain complexes: the Koszul complexes are
extended along `ComplexShape.embeddingDownNatInt`, and `⟦(1 : ℤ)⟧` is the chain shift with
`K⟦1⟧_n = K_{n+1}`, so degree `0` of the cofiber contains both `K_0(φ'_f)` and `K_0(φ'_g)`. -/
@[stacks 062B "Lemma 15.28.10"]
theorem coprodScalarMul_exists_homotopyEquiv {E : Type u} [AddCommGroup E] [Module R E]
    (φ : E →ₗ[R] R) (f g : R) :
    ∃ α :
        ((koszulComplex (koszulCoprodScalarLinearMap φ f)).extend
            ComplexShape.embeddingDownNatInt)⟦(1 : ℤ)⟧ ⟶
          (koszulComplex (koszulCoprodScalarLinearMap φ g)).extend
            ComplexShape.embeddingDownNatInt,
      Nonempty
        (HomotopyEquiv
          ((koszulComplex (koszulCoprodScalarLinearMap φ (f * g))).extend
            ComplexShape.embeddingDownNatInt)
          (homotopyCofiber α)) := by
  let A := (koszulComplex φ).extend ComplexShape.embeddingDownNatInt
  let e (a : R) := Cofiber.coprodScalarIntIso φ a
  obtain ⟨α, ⟨hα⟩⟩ :=
    ChainComplex.homotopyCofiber.exists_homotopyEquiv_smul_mul A f g
  let ef := (shiftFunctor _ (1 : ℤ)).mapIso (e f)
  let β := ef.hom ≫ α ≫ (e g).inv
  refine ⟨β, ⟨(HomotopyEquiv.ofIso (e (f * g))).trans
    (hα.trans ?_)⟩⟩
  apply HomotopyEquiv.ofIso
  exact homotopyCofiber.mapArrowIso α β
    (fun j ↦ ⟨j + 1, ComplexShape.down_mk (j + 1) j rfl⟩)
    (Arrow.isoMk ef.symm (e g).symm (by
      change ef.inv ≫ β = α ≫ (e g).inv
      simp only [β, ← Category.assoc, ef.inv_hom_id, Category.id_comp]))

namespace Family

/-- Lemma 15.28.11: for a finite family `fs`, the Koszul complex on
`Fin.snoc fs (f * g)` is homotopy equivalent to the cofiber of a map from the degree-one shift
of the complex on `Fin.snoc fs f` to the complex on `Fin.snoc fs g`, all extended to
integer-indexed chain complexes along `ComplexShape.embeddingDownNatInt`. -/
@[stacks 062C "Lemma 15.28.11"]
theorem snocMul_exists_homotopyEquiv {r : ℕ} (fs : Fin r → R) (f g : R) :
    ∃ α :
        ((family (Fin.snoc fs f)).extend ComplexShape.embeddingDownNatInt)⟦(1 : ℤ)⟧ ⟶
          (family (Fin.snoc fs g)).extend ComplexShape.embeddingDownNatInt,
      Nonempty
        (HomotopyEquiv
          ((family (Fin.snoc fs (f * g))).extend ComplexShape.embeddingDownNatInt)
          (homotopyCofiber α)) := by
  let F := ComplexShape.embeddingDownNatInt.extendFunctor (ModuleCat R)
  let e (a : R) := F.mapIso (snocCoprodIso fs a)
  obtain ⟨α, ⟨hα⟩⟩ := coprodScalarMul_exists_homotopyEquiv (koszulLinearForm fs) f g
  let ef := (shiftFunctor _ (1 : ℤ)).mapIso (e f)
  let β := ef.hom ≫ α ≫ (e g).inv
  refine ⟨β, ⟨(HomotopyEquiv.ofIso (e (f * g))).trans (hα.trans ?_)⟩⟩
  apply HomotopyEquiv.ofIso
  exact homotopyCofiber.mapArrowIso α β
    (fun j ↦ ⟨j + 1, ComplexShape.down_mk (j + 1) j rfl⟩)
    (Arrow.isoMk ef.symm (e g).symm (by
      change ef.inv ≫ β = α ≫ (e g).inv
      calc
        ef.inv ≫ β = (ef.inv ≫ ef.hom) ≫ α ≫ (e g).inv := by
          simp only [β, Category.assoc]
        _ = α ≫ (e g).inv := by
          rw [ef.inv_hom_id, Category.id_comp]
          rfl))

end Family
end KoszulComplex
