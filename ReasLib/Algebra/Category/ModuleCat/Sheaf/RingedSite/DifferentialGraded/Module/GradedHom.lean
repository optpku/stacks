module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Preadditive
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact

/-!
# Graded Hom objects for differential graded module sheaves

This leaf owns homogeneous right-linear maps between differential graded module sheaves and the
standard Hom differential, identity, and composition. The DG-category instance is installed in a
separate leaf.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.DifferentialGradedModule

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

/-- Reassociate the target degree in the action law for a homogeneous map. -/
theorem gradedHom_action_index (n m k : ℤ) :
    (n + k) + m = (n + m) + k := by
  omega

/-- Reassociate the target of the post-differential term in the Hom differential. -/
theorem gradedHom_differential_left_index (n k : ℤ) :
    (n + k) + 1 = n + (k + 1) := by
  omega

/-- Reassociate the target of the pre-differential term in the Hom differential. -/
theorem gradedHom_differential_right_index (n k : ℤ) :
    (n + 1) + k = n + (k + 1) := by
  omega

/-- Reassociate the target degree of a composite of homogeneous maps. -/
theorem gradedHom_comp_index (n i j : ℤ) :
    (n + i) + j = n + (i + j) := by
  omega

/-- A degree-`k` homogeneous right-linear map between differential graded module sheaves. -/
@[ext]
structure GradedHom (𝒜 : DGA(𝒪)) (L M : Mod(𝒜, d)) (k : ℤ) where
  /-- The degreewise maps, shifting the target degree by `k`. -/
  hom : ∀ n : ℤ, L.toComplex.X n ⟶ M.toComplex.X (n + k)
  /-- Compatibility with the right action of the differential graded algebra. -/
  comm :
    ∀ n m : ℤ,
      L.smul n m ≫ hom (n + m) =
        (hom n ▷ 𝒜.toComplex.X m) ≫
          M.smul (n + k) m ≫
          eqToHom
            (congrArg M.toComplex.X (gradedHom_action_index n m k))

/-- A homogeneous map evaluates to its degreewise family. -/
instance gradedHomCoeFun {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)} {k : ℤ} :
    CoeFun (GradedHom 𝒜 L M k)
      (fun _ ↦ ∀ n : ℤ, L.toComplex.X n ⟶ M.toComplex.X (n + k)) where
  coe f := f.hom

/-- Evaluation of a homogeneous map is its stored degreewise map. -/
@[simp]
theorem gradedHom_coe_apply {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)} {k : ℤ}
    (f : GradedHom 𝒜 L M k) (n : ℤ) :
    f n = f.hom n := rfl

/-- The degreewise family determines a homogeneous map. -/
theorem gradedHom_hom_injective {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)} {k : ℤ} :
    Function.Injective (fun f : GradedHom 𝒜 L M k ↦ f.hom) := by
  intro f g h
  exact GradedHom.ext h

-- base-11 (2026-11-15): the `comm` simp below exceeds the default recursion depth on the current tree
set_option maxRecDepth 4096 in
/-- The zero homogeneous map is zero in every degree. -/
instance gradedHomZero {𝒜 : DGA(𝒪)} (L M : Mod(𝒜, d)) (k : ℤ) :
    Zero (GradedHom 𝒜 L M k) where
  zero :=
    { hom := fun _ ↦ 0
      comm := by
        intro n m
        simp only [MonoidalPreadditive.zero_whiskerRight, CategoryTheory.Limits.comp_zero,
          CategoryTheory.Limits.zero_comp] }

/-- Addition of homogeneous maps is computed degreewise. -/
instance gradedHomAdd {𝒜 : DGA(𝒪)} (L M : Mod(𝒜, d)) (k : ℤ) :
    Add (GradedHom 𝒜 L M k) where
  add f g :=
    { hom := fun n ↦ f.hom n + g.hom n
      comm := by
        intro n m
        simp only [Preadditive.comp_add, MonoidalPreadditive.add_whiskerRight,
          Preadditive.add_comp, f.comm, g.comm] }

/-- Negation of homogeneous maps is computed degreewise. -/
instance gradedHomNeg {𝒜 : DGA(𝒪)} (L M : Mod(𝒜, d)) (k : ℤ) :
    Neg (GradedHom 𝒜 L M k) where
  neg f :=
    { hom := fun n ↦ -f.hom n
      comm := by
        intro n m
        have h : (-f.hom n) ▷ 𝒜.toComplex.X m = -(f.hom n ▷ 𝒜.toComplex.X m) :=
          (tensorRight (𝒜.toComplex.X m)).map_neg
        simp only [Preadditive.comp_neg, h, Preadditive.neg_comp, f.comm] }

/-- Subtraction of homogeneous maps is computed degreewise. -/
instance gradedHomSub {𝒜 : DGA(𝒪)} (L M : Mod(𝒜, d)) (k : ℤ) :
    Sub (GradedHom 𝒜 L M k) where
  sub f g :=
    { hom := fun n ↦ f.hom n - g.hom n
      comm := by
        intro n m
        have h : (f.hom n - g.hom n) ▷ 𝒜.toComplex.X m = (f.hom n ▷ 𝒜.toComplex.X m) - (g.hom n ▷ 𝒜.toComplex.X m) :=
          (tensorRight (𝒜.toComplex.X m)).map_sub
        simp only [Preadditive.comp_sub, h, Preadditive.sub_comp, f.comm, g.comm] }

/-- Natural scalar multiplication of homogeneous maps is computed degreewise. -/
instance gradedHomSMulNat {𝒜 : DGA(𝒪)} (L M : Mod(𝒜, d)) (k : ℤ) :
    SMul ℕ (GradedHom 𝒜 L M k) where
  smul a f :=
    { hom := fun n ↦ a • f.hom n
      comm := by
        intro n m
        have h : (a • f.hom n) ▷ 𝒜.toComplex.X m = a • (f.hom n ▷ 𝒜.toComplex.X m) :=
          (tensorRight (𝒜.toComplex.X m)).map_nsmul
        simp only [Preadditive.comp_nsmul, h, Preadditive.nsmul_comp, f.comm] }

/-- Integer scalar multiplication of homogeneous maps is computed degreewise. -/
instance gradedHomSMulInt {𝒜 : DGA(𝒪)} (L M : Mod(𝒜, d)) (k : ℤ) :
    SMul ℤ (GradedHom 𝒜 L M k) where
  smul a f :=
    { hom := fun n ↦ a • f.hom n
      comm := by
        intro n m
        have h : (a • f.hom n) ▷ 𝒜.toComplex.X m = a • (f.hom n ▷ 𝒜.toComplex.X m) :=
          (tensorRight (𝒜.toComplex.X m)).map_zsmul
        simp only [Preadditive.comp_zsmul, h, Preadditive.zsmul_comp, f.comm] }

/-- Homogeneous right-linear maps form an additive commutative group. -/
instance gradedHomAddCommGroup {𝒜 : DGA(𝒪)} (L M : Mod(𝒜, d)) (k : ℤ) :
    AddCommGroup (GradedHom 𝒜 L M k) :=
  Function.Injective.addCommGroup
    (fun f : GradedHom 𝒜 L M k ↦ f.hom)
    gradedHom_hom_injective
    rfl
    (fun _ _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- The zero homogeneous map evaluates to zero. -/
@[simp]
theorem gradedHom_zero_apply {𝒜 : DGA(𝒪)} (L M : Mod(𝒜, d)) (k n : ℤ) :
    (0 : GradedHom 𝒜 L M k).hom n = 0 := rfl

/-- A sum of homogeneous maps is evaluated degreewise. -/
@[simp]
theorem gradedHom_add_apply {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)} {k : ℤ}
    (f g : GradedHom 𝒜 L M k) (n : ℤ) :
    (f + g).hom n = f.hom n + g.hom n := rfl

/-- The differential on the graded Hom object. -/
def gradedHomDifferential {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)} (k : ℤ) :
    GradedHom 𝒜 L M k → GradedHom 𝒜 L M (k + 1) :=
  fun f ↦
    { hom := fun n ↦
        f.hom n ≫
            M.toComplex.d (n + k) (n + k + 1) ≫
            eqToHom
              (congrArg M.toComplex.X
                (gradedHom_differential_left_index n k)) -
          k.negOnePow •
            (L.toComplex.d n (n + 1) ≫
              f.hom (n + 1) ≫
              eqToHom
                (congrArg M.toComplex.X
                  (gradedHom_differential_right_index n k)))
      comm := by
        intro n m
        -- Both Leibniz expansions have the same term involving the algebra differential.
        let a :=
          ((f.hom n ≫ M.toComplex.d (n + k) (n + k + 1) ≫
            eqToHom (congrArg M.toComplex.X
              (gradedHom_differential_left_index n k))) ▷ 𝒜.toComplex.X m) ≫
            M.smul (n + (k + 1)) m ≫
            eqToHom (congrArg M.toComplex.X (gradedHom_action_index n m (k + 1)))
        let b :=
          ((L.toComplex.d n (n + 1) ≫ f.hom (n + 1) ≫
            eqToHom (congrArg M.toComplex.X
              (gradedHom_differential_right_index n k))) ▷ 𝒜.toComplex.X m) ≫
            M.smul (n + (k + 1)) m ≫
            eqToHom (congrArg M.toComplex.X (gradedHom_action_index n m (k + 1)))
        let c :=
          (L.toComplex.X n ◁ 𝒜.toComplex.d m (m + 1)) ≫
            (f.hom n ▷ 𝒜.toComplex.X (m + 1)) ≫
            M.smul (n + k) (m + 1) ≫
            eqToHom (congrArg M.toComplex.X
              (show (n + k) + (m + 1) = (n + m) + (k + 1) by omega))
        have hpost :
            L.smul n m ≫ f.hom (n + m) ≫
                M.toComplex.d (n + m + k) (n + m + k + 1) ≫
                eqToHom (congrArg M.toComplex.X
                  (gradedHom_differential_left_index (n + m) k)) =
              a + (n + k).negOnePow • c := by
          rw [← Category.assoc, f.comm]
          simp only [Category.assoc]
          rw [← eqToHom_naturality_assoc (fun p ↦ M.toComplex.d p (p + 1))
            (gradedHom_action_index n m k)]
          rw [← Category.assoc (M.smul (n + k) m), M.d_smul]
          dsimp only [a, c]
          simp only [comp_whiskerRight, eqToHom_whiskerRight, Category.assoc,
            Units.smul_def, Preadditive.comp_add, Preadditive.add_comp,
            Preadditive.comp_zsmul, Preadditive.zsmul_comp]
          rw [← eqToHom_naturality_assoc (fun p ↦ M.smul p m)
            (gradedHom_differential_left_index n k)]
          simp only [Category.assoc, eqToHom_trans]
          rw [← whisker_exchange_assoc]
        have hpre :
            L.smul n m ≫ L.toComplex.d (n + m) (n + m + 1) ≫
                f.hom (n + m + 1) ≫
                eqToHom (congrArg M.toComplex.X
                  (gradedHom_differential_right_index (n + m) k)) =
              b + n.negOnePow • c := by
          rw [← Category.assoc, L.d_smul]
          simp only [Category.assoc, Units.smul_def,
            Preadditive.add_comp, Preadditive.zsmul_comp]
          rw [← eqToHom_naturality_assoc f.hom
              (show (n + 1) + m = n + m + 1 by omega),
            ← eqToHom_naturality_assoc f.hom
              (show n + (m + 1) = n + m + 1 by omega)]
          rw [← Category.assoc (L.smul (n + 1) m), f.comm,
            ← Category.assoc (L.smul n (m + 1)), f.comm]
          dsimp only [b, c]
          simp only [comp_whiskerRight, eqToHom_whiskerRight, Category.assoc]
          rw [← eqToHom_naturality_assoc (fun p ↦ M.smul p m)
            (gradedHom_differential_right_index n k)]
          simp only [Category.assoc, eqToHom_trans]
        have hsub : ∀ {X Y : ringedSiteModuleCategory J 𝒪} (x y : X ⟶ Y),
            (x - y) ▷ 𝒜.toComplex.X m =
              (x ▷ 𝒜.toComplex.X m) - (y ▷ 𝒜.toComplex.X m) :=
          fun _ _ ↦ (tensorRight (𝒜.toComplex.X m)).map_sub
        have hsmul : ∀ {X Y : ringedSiteModuleCategory J 𝒪} (x : X ⟶ Y),
            ((k.negOnePow : ℤ) • x) ▷ 𝒜.toComplex.X m =
              (k.negOnePow : ℤ) • (x ▷ 𝒜.toComplex.X m) :=
          fun _ ↦ (tensorRight (𝒜.toComplex.X m)).map_zsmul
        simp only [Units.smul_def] at hpost hpre ⊢
        simp only [Preadditive.comp_sub, Preadditive.comp_zsmul, hsub, hsmul,
          Preadditive.sub_comp, Preadditive.zsmul_comp, Category.assoc]
        rw [hpost, hpre]
        change a + ((n + k).negOnePow : ℤ) • c -
          (k.negOnePow : ℤ) • (b + (n.negOnePow : ℤ) • c) =
            a - (k.negOnePow : ℤ) • b
        simp only [Int.negOnePow_add, Units.val_mul, smul_add, smul_smul]
        rw [mul_comm (k.negOnePow : ℤ) (n.negOnePow : ℤ)]
        abel }

/-- The Hom differential is the signed commutator with the module differentials. -/
@[simp]
theorem gradedHomDifferential_apply
    {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)} (k : ℤ)
    (f : GradedHom 𝒜 L M k) (n : ℤ) :
    (gradedHomDifferential k f).hom n =
      f.hom n ≫
          M.toComplex.d (n + k) (n + k + 1) ≫
          eqToHom
            (congrArg M.toComplex.X
              (gradedHom_differential_left_index n k)) -
        k.negOnePow •
          (L.toComplex.d n (n + 1) ≫
            f.hom (n + 1) ≫
            eqToHom
              (congrArg M.toComplex.X
                (gradedHom_differential_right_index n k))) := rfl

/-- The degree-zero identity homogeneous map. -/
def gradedHomId {𝒜 : DGA(𝒪)} (L : Mod(𝒜, d)) :
    GradedHom 𝒜 L L 0 where
  hom := fun n ↦ eqToHom (congrArg L.toComplex.X (add_zero n).symm)
  comm := by
    intro n m
    rw [eqToHom_whiskerRight]
    rw [← eqToHom_naturality_assoc (fun p ↦ L.smul p m) (add_zero n).symm]
    simp only [eqToHom_trans]

/-- The homogeneous identity is the canonical degree-zero reindexing. -/
@[simp]
theorem gradedHomId_apply {𝒜 : DGA(𝒪)} (L : Mod(𝒜, d)) (n : ℤ) :
    (gradedHomId L).hom n =
      eqToHom (congrArg L.toComplex.X (add_zero n).symm) := rfl

/-- Composition of homogeneous right-linear maps. -/
def gradedHomComp {𝒜 : DGA(𝒪)} {K L M : Mod(𝒜, d)} {i j : ℤ}
    (g : GradedHom 𝒜 L M j) (f : GradedHom 𝒜 K L i) :
    GradedHom 𝒜 K M (i + j) where
  hom := fun n ↦
    f.hom n ≫
      g.hom (n + i) ≫
      eqToHom (congrArg M.toComplex.X (gradedHom_comp_index n i j))
  comm := by
    intro n m
    simp only [comp_whiskerRight, eqToHom_whiskerRight, Category.assoc]
    rw [← Category.assoc, f.comm]
    simp only [Category.assoc]
    rw [← eqToHom_naturality_assoc g.hom (gradedHom_action_index n m i)]
    rw [← Category.assoc (L.smul (n + i) m), g.comm]
    simp only [Category.assoc, eqToHom_trans]
    rw [← eqToHom_naturality_assoc (fun p ↦ M.smul p m) (gradedHom_comp_index n i j)]
    simp only [Category.assoc, eqToHom_trans]

/-- Homogeneous composition is computed degreewise. -/
@[simp]
theorem gradedHomComp_apply
    {𝒜 : DGA(𝒪)} {K L M : Mod(𝒜, d)} {i j : ℤ}
    (g : GradedHom 𝒜 L M j) (f : GradedHom 𝒜 K L i) (n : ℤ) :
    (gradedHomComp g f).hom n =
      f.hom n ≫
        g.hom (n + i) ≫
        eqToHom (congrArg M.toComplex.X (gradedHom_comp_index n i j)) := rfl

end

end SheafOfModules.RingedSite.DifferentialGradedModule
