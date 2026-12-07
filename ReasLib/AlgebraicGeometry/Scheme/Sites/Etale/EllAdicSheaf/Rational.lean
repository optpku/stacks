module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.NumberTheory.Padics.RingHoms
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization

/-!
# Torsion ℤ_[ℓ]-sheaves and Hom of ℚ_[ℓ]-sheaves

A `ℤ_[ℓ]`-sheaf is torsion when some power `ℓ ^ n • 𝟙` vanishes. Morphisms of
`ℚ_[ℓ]`-sheaves are morphisms of `ℤ_[ℓ]`-sheaves after extending scalars from
`ℤ_[ℓ]` to `ℚ_[ℓ]`; the quotient functor is the identity on objects and this
scalar extension on morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped ChangeOfRings TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace ZEllSheaf

variable {X : Scheme.{u}} {ℓ : ℕ} [Fact (Nat.Prime ℓ)] [IsNoetherian X]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/-- The endomorphism `ℓ ^ n : F ⟶ F` of a `ℤ_[ℓ]`-sheaf. -/
def nsmulHom (F : ZEllSheaf X ℓ) (n : ℕ) : Hom F F :=
  (ℓ ^ n) • 𝟙 F

/-- Stage components of `ℓ ^ n : F ⟶ F` are multiplication by `ℓ ^ n` on each stage. -/
theorem nsmulHom_app (F : ZEllSheaf X ℓ) (n k : ℕ) :
    hom_app (nsmulHom F n) k = (ℓ ^ n) • 𝟙 (F.stage k) := by
  rfl

/-- A `ℤ_[ℓ]`-sheaf is torsion when `ℓ ^ n : F ⟶ F` vanishes for some `n`. -/
def IsTorsion (F : ZEllSheaf X ℓ) : Prop :=
  ∃ n : ℕ, nsmulHom F n = 0

/-- Torsion is vanishing of some power `ℓ ^ n • 𝟙` on every stage. -/
theorem isTorsion_iff (F : ZEllSheaf X ℓ) :
    F.IsTorsion ↔ ∃ n : ℕ, ∀ k : ℕ, (ℓ ^ n) • 𝟙 (F.stage k) = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun k ↦ congrArg (fun α ↦ hom_app α k) hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply ZEllSheaf.homEquiv F F |>.injective
    apply NatTrans.ext
    funext k
    exact hn k.unop

/-- The object property of torsion `ℤ_[ℓ]`-sheaves. -/
def torsion : ObjectProperty (ZEllSheaf X ℓ) :=
  fun F ↦ F.IsTorsion

/-- The torsion object property is the predicate `IsTorsion`. -/
theorem torsion_iff (F : ZEllSheaf X ℓ) :
    torsion F ↔ F.IsTorsion := Iff.rfl

/-- Natural-number scalar multiplication into stage `n` depends only on the
scalar modulo `ℓ ^ (n + 1)`. -/
theorem stage_nsmul_mod (F : ZEllSheaf X ℓ) (n : ℕ)
    {A : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (f : A ⟶ F.stage n) (k : ℕ) :
    k • f = (k % ℓ ^ (n + 1)) • f := by
  apply nsmul_eq_mod_nsmul
  calc
    (ℓ ^ (n + 1)) • f = f ≫ ((ℓ ^ (n + 1)) • 𝟙 (F.stage n)) := by
      simp only [comp_nsmul, Category.comp_id]
    _ = 0 := by rw [F.isKilled n, comp_zero]

omit [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}] in
/-- Representatives of the compatible padic residues agree after reduction. -/
theorem toZModPow_val_mod (a : ℤ_[ℓ]) {m n : ℕ} (h : m ≤ n) :
    (PadicInt.toZModPow (n + 1) a).val % ℓ ^ (m + 1) =
      (PadicInt.toZModPow (m + 1) a).val := by
  letI : NeZero ℓ := ⟨(Fact.out : Nat.Prime ℓ).ne_zero⟩
  simpa only [ZMod.cast_eq_val, ZMod.val_natCast] using
    congrArg ZMod.val (PadicInt.cast_toZModPow (m + 1) (n + 1)
      (Nat.add_le_add_right h 1) a)

/-- Scalar multiplication by a `ℤ_[ℓ]`-integer on a morphism of `ℤ_[ℓ]`-sheaves,
via compatible residue nsmul on each stage. -/
def homSMul {F G : ZEllSheaf X ℓ} (a : ℤ_[ℓ]) (f : Hom F G) : Hom F G :=
  homMk
    { app := fun n ↦ (PadicInt.toZModPow (n.unop + 1) a).val • (hom f).app n
      naturality := by
        intro n m h
        rw [comp_nsmul, nsmul_comp, (hom f).naturality h]
        rw [G.stage_nsmul_mod m.unop _ (PadicInt.toZModPow (n.unop + 1) a).val,
          toZModPow_val_mod a (leOfHom h.unop)] }

/-- Stage components of padic scalar multiplication are residue nsmul of the
stage maps. -/
theorem homSMul_app {F G : ZEllSheaf X ℓ} (a : ℤ_[ℓ]) (f : Hom F G) (n : ℕ) :
    (hom (homSMul a f)).app (op n) =
      (PadicInt.toZModPow (n + 1) a).val • (hom f).app (op n) := rfl

/-- Hom-groups of `ℤ_[ℓ]`-sheaves are `ℤ_[ℓ]`-modules via residue nsmul. -/
instance instModuleHom (F G : ZEllSheaf X ℓ) : Module ℤ_[ℓ] (Hom F G) where
  smul := homSMul
  one_smul f := by
    apply (homEquiv F G).injective
    apply NatTrans.ext
    funext n
    change (PadicInt.toZModPow (n.unop + 1) 1).val • (hom f).app n = (hom f).app n
    rw [map_one, ZMod.val_one_eq_one_mod, ← G.stage_nsmul_mod n.unop _ 1, one_nsmul]
  mul_smul a b f := by
    apply (homEquiv F G).injective
    apply NatTrans.ext
    funext n
    change (PadicInt.toZModPow (n.unop + 1) (a * b)).val • (hom f).app n =
      (PadicInt.toZModPow (n.unop + 1) a).val •
        ((PadicInt.toZModPow (n.unop + 1) b).val • (hom f).app n)
    rw [map_mul, ZMod.val_mul, ← G.stage_nsmul_mod, mul_smul]
  smul_zero a := by
    apply (homEquiv F G).injective
    apply NatTrans.ext
    funext n
    change (PadicInt.toZModPow (n.unop + 1) a).val • (0 : F.stage n.unop ⟶ G.stage n.unop) = 0
    exact smul_zero _
  smul_add a f g := by
    apply (homEquiv F G).injective
    apply NatTrans.ext
    funext n
    change (PadicInt.toZModPow (n.unop + 1) a).val • ((hom f).app n + (hom g).app n) =
      (PadicInt.toZModPow (n.unop + 1) a).val • (hom f).app n +
        (PadicInt.toZModPow (n.unop + 1) a).val • (hom g).app n
    exact smul_add _ _ _
  add_smul a b f := by
    letI : NeZero ℓ := ⟨(Fact.out : Nat.Prime ℓ).ne_zero⟩
    apply (homEquiv F G).injective
    apply NatTrans.ext
    funext n
    change (PadicInt.toZModPow (n.unop + 1) (a + b)).val • (hom f).app n =
      (PadicInt.toZModPow (n.unop + 1) a).val • (hom f).app n +
        (PadicInt.toZModPow (n.unop + 1) b).val • (hom f).app n
    rw [map_add, ZMod.val_add, ← G.stage_nsmul_mod, add_smul]
  zero_smul f := by
    apply (homEquiv F G).injective
    apply NatTrans.ext
    funext n
    change (PadicInt.toZModPow (n.unop + 1) 0).val • (hom f).app n = 0
    simp

/-- The category of `ℤ_[ℓ]`-sheaves is `ℤ_[ℓ]`-linear. -/
instance instLinear : Linear ℤ_[ℓ] (ZEllSheaf X ℓ) where
  homModule := instModuleHom
  smul_comp F G H a f g := by
    apply (homEquiv F H).injective
    apply NatTrans.ext
    funext n
    change ((PadicInt.toZModPow (n.unop + 1) a).val • (hom f).app n) ≫ (hom g).app n =
      (PadicInt.toZModPow (n.unop + 1) a).val • ((hom f).app n ≫ (hom g).app n)
    exact nsmul_comp _ _ _
  comp_smul F G H f a g := by
    apply (homEquiv F H).injective
    apply NatTrans.ext
    funext n
    change (hom f).app n ≫ ((PadicInt.toZModPow (n.unop + 1) a).val • (hom g).app n) =
      (PadicInt.toZModPow (n.unop + 1) a).val • ((hom f).app n ≫ (hom g).app n)
    exact comp_nsmul _ _ _

open ZeroObject in
/-- Torsion `ℤ_[ℓ]`-sheaves form a Serre class, once the ambient category is abelian. -/
instance instIsSerreClass_torsion [Abelian (ZEllSheaf X ℓ)] :
    (torsion : ObjectProperty (ZEllSheaf X ℓ)).IsSerreClass := by
  rename_i hAb
  letI : Preadditive (ZEllSheaf X ℓ) := hAb.toPreadditive
  letI : HasZeroMorphisms (ZEllSheaf X ℓ) := preadditiveHasZeroMorphisms
  letI : HasBinaryBiproducts (ZEllSheaf X ℓ) := Abelian.hasBinaryBiproducts
  have hP : hAb.toPreadditive = Preadditive.fullSubcategory
      (fun G : SequentialInverseSystem (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ↦
        IsZEllSheafSystem X ℓ G) := Subsingleton.elim _ _
  rcases hAb with @⟨P, hMono, hEpi, hFinite, hKernels, hCokernels⟩
  dsimp only at hP
  subst P
  letI : Abelian (ZEllSheaf X ℓ) := {
    toPreadditive := Preadditive.fullSubcategory _
    toIsNormalMonoCategory := hMono
    toIsNormalEpiCategory := hEpi
    has_finite_products := hFinite
    has_kernels := hKernels
    has_cokernels := hCokernels }
  exact {
    exists_zero := ⟨0, isZero_zero _, 0, Subsingleton.elim _ _⟩
    prop_of_mono {F G} f _ hG := by
      obtain ⟨n, hn⟩ := hG
      refine ⟨n, (cancel_mono f).1 ?_⟩
      calc
        nsmulHom F n ≫ f = f ≫ nsmulHom G n := by simp [nsmulHom]
        _ = 0 ≫ f := by rw [hn, comp_zero, zero_comp]
    prop_of_epi {F G} f _ hF := by
      obtain ⟨n, hn⟩ := hF
      refine ⟨n, (cancel_epi f).1 ?_⟩
      calc
        f ≫ nsmulHom G n = nsmulHom F n ≫ f := by simp [nsmulHom]
        _ = f ≫ 0 := by rw [hn, zero_comp, comp_zero]
    prop_X₂_of_shortExact {S} hS h₁ h₃ := by
      obtain ⟨n, hn⟩ := h₁
      obtain ⟨m, hm⟩ := h₃
      have hz : nsmulHom S.X₂ m ≫ S.g = 0 := by
        calc
          nsmulHom S.X₂ m ≫ S.g = S.g ≫ nsmulHom S.X₃ m := by simp [nsmulHom]
          _ = 0 := by rw [hm, comp_zero]
      obtain ⟨k, hk⟩ := KernelFork.IsLimit.lift' hS.fIsKernel (nsmulHom S.X₂ m) hz
      change S.X₂ ⟶ S.X₁ at k
      change k ≫ S.f = nsmulHom S.X₂ m at hk
      refine ⟨n + m, ?_⟩
      change (ℓ ^ (n + m)) • 𝟙 S.X₂ = 0
      calc
        (ℓ ^ (n + m)) • 𝟙 S.X₂ = (ℓ ^ n) • nsmulHom S.X₂ m := by
          rw [nsmulHom, pow_add, mul_smul]
        _ = (ℓ ^ n) • (k ≫ S.f) := congrArg (fun f ↦ (ℓ ^ n) • f) hk.symm
        _ = k ≫ (nsmulHom S.X₁ n ≫ S.f) := by
          simp only [nsmulHom, nsmul_comp, comp_nsmul, Category.id_comp]
        _ = 0 := by rw [hn, zero_comp, comp_zero]
  }

/-- The Hom-object of `ℚ_[ℓ]`-sheaves, as `Hom_{ℤ_[ℓ]}(F, G) ⊗[ℤ_[ℓ]] ℚ_[ℓ]`. -/
def qellHom (F G : ZEllSheaf X ℓ) : ModuleCat ℚ_[ℓ] :=
  (ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj
    (ModuleCat.of ℤ_[ℓ] (Hom F G))

/-- Unfolding of `qellHom` as extension of scalars of the `ℤ_[ℓ]`-Hom module. -/
theorem qellHom_eq (F G : ZEllSheaf X ℓ) :
    qellHom F G =
      (ModuleCat.extendScalars (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj
        (ModuleCat.of ℤ_[ℓ] (Hom F G)) := rfl

/-- Induction on rationalized morphisms, retaining the bundled Hom module in
the motive and in the additive step. -/
@[elab_as_elim]
theorem qellHom_induction_on {F G : ZEllSheaf X ℓ} {P : qellHom F G → Prop}
    (x : qellHom F G) (zero : P 0)
    (tmul : ∀ (a : ℚ_[ℓ]) (f : F ⟶ G),
      P (a ⊗ₜ[ℤ_[ℓ],algebraMap ℤ_[ℓ] ℚ_[ℓ]] f))
    (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  TensorProduct.induction_on x zero tmul add

/-- The quotient functor `F ↦ F ⊗ ℚ_[ℓ]` on morphisms, sending `f` to `1 ⊗ₜ f`. -/
def tensorQEll {F G : ZEllSheaf X ℓ} (f : Hom F G) : qellHom F G :=
  (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] f

/-- `tensorQEll f` is the canonical image of `f` in `Hom ⊗[ℤ_[ℓ]] ℚ_[ℓ]`. -/
theorem tensorQEll_apply {F G : ZEllSheaf X ℓ} (f : Hom F G) :
    tensorQEll f = (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] f := rfl

end ZEllSheaf
end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme.Etale

/-- Rational ℓ-adic sheaves are represented by integral ℓ-adic sheaves,
with morphisms extended to the fraction field of the ℓ-adic integers. -/
def QEllSheaf (X : Scheme.{u}) (ℓ : ℕ) [Fact (Nat.Prime ℓ)] [IsNoetherian X]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [∀ (Y : Scheme.{u}) (V : Y.Etale),
      HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}] :=
  ZEllSheaf X ℓ

variable {X : Scheme.{u}} {ℓ : ℕ} [Fact (Nat.Prime ℓ)] [IsNoetherian X]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

namespace ZEllSheaf

/-- Bilinear extension of composition to the rationalized Hom modules. -/
def qellComp (F G H : ZEllSheaf X ℓ) (f : qellHom F G) (g : qellHom G H) :
    qellHom F H :=
  (TensorProduct.map₂ (LinearMap.mul ℤ_[ℓ] ℚ_[ℓ]) (Linear.comp F G H) :
    (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (F ⟶ G)) →ₗ[ℤ_[ℓ]]
      (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (G ⟶ H)) →ₗ[ℤ_[ℓ]]
        (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (F ⟶ H))) f g

/-- On pure tensors, composition multiplies coefficients and composes sheaf maps. -/
theorem qellComp_tmul {F G H : ZEllSheaf X ℓ} (a b : ℚ_[ℓ])
    (f : F ⟶ G) (g : G ⟶ H) :
    qellComp F G H
        (a ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] f)
        (b ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] g) =
      (a * b) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] (f ≫ g) := by
  rfl

@[simp] theorem qellComp_zero_left (F G H : ZEllSheaf X ℓ) (g : qellHom G H) :
    qellComp F G H 0 g = 0 := by
  exact (TensorProduct.map₂ (LinearMap.mul ℤ_[ℓ] ℚ_[ℓ]) (Linear.comp F G H) :
    (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (F ⟶ G)) →ₗ[ℤ_[ℓ]]
      (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (G ⟶ H)) →ₗ[ℤ_[ℓ]]
        (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (F ⟶ H))).map_zero₂ g

@[simp] theorem qellComp_zero_right (F G H : ZEllSheaf X ℓ) (f : qellHom F G) :
    qellComp F G H f 0 = 0 := by
  exact map_zero _

theorem qellComp_add_left (F G H : ZEllSheaf X ℓ)
    (f f' : qellHom F G) (g : qellHom G H) :
    qellComp F G H (f + f') g = qellComp F G H f g + qellComp F G H f' g := by
  exact (TensorProduct.map₂ (LinearMap.mul ℤ_[ℓ] ℚ_[ℓ]) (Linear.comp F G H) :
    (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (F ⟶ G)) →ₗ[ℤ_[ℓ]]
      (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (G ⟶ H)) →ₗ[ℤ_[ℓ]]
        (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (F ⟶ H))).map_add₂ f f' g

theorem qellComp_add_right (F G H : ZEllSheaf X ℓ)
    (f : qellHom F G) (g g' : qellHom G H) :
    qellComp F G H f (g + g') = qellComp F G H f g + qellComp F G H f g' := by
  exact map_add _ _ _

theorem qellComp_smul_left (F G H : ZEllSheaf X ℓ) (r : ℚ_[ℓ])
    (f : qellHom F G) (g : qellHom G H) :
    qellComp F G H (r • f) g = r • qellComp F G H f g := by
  induction f using ZEllSheaf.qellHom_induction_on with
  | zero => simp only [smul_zero, qellComp_zero_left]
  | add f f' hf hf' => simp only [smul_add, qellComp_add_left, hf, hf']
  | tmul a f =>
      induction g using ZEllSheaf.qellHom_induction_on with
      | zero => simp only [qellComp_zero_right, smul_zero]
      | add g g' hg hg' => simp only [qellComp_add_right, smul_add, hg, hg']
      | tmul b g =>
          change ((r * a) * b) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] (f ≫ g) =
            (r * (a * b)) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] (f ≫ g)
          rw [mul_assoc]

theorem qellComp_smul_right (F G H : ZEllSheaf X ℓ) (f : qellHom F G)
    (r : ℚ_[ℓ]) (g : qellHom G H) :
    qellComp F G H f (r • g) = r • qellComp F G H f g := by
  induction g using ZEllSheaf.qellHom_induction_on with
  | zero => simp only [smul_zero, qellComp_zero_right]
  | add g g' hg hg' => simp only [smul_add, qellComp_add_right, hg, hg']
  | tmul b g =>
      induction f using ZEllSheaf.qellHom_induction_on with
      | zero => simp only [qellComp_zero_left, smul_zero]
      | add f f' hf hf' => simp only [qellComp_add_left, smul_add, hf, hf']
      | tmul a f =>
          change (a * (r * b)) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] (f ≫ g) =
            (r * (a * b)) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] (f ≫ g)
          rw [mul_left_comm]

end ZEllSheaf

namespace QEllSheaf

/-- The integral sheaf representing an object of the rationalized category. -/
def toZEllSheaf (F : QEllSheaf X ℓ) : ZEllSheaf X ℓ := F

/-- Regard an integral sheaf as an object of the rationalized category. -/
def ofZEllSheaf (F : ZEllSheaf X ℓ) : QEllSheaf X ℓ := F

/-- Rationalization retains the integral representative on objects. -/
theorem toZEllSheaf_ofZEllSheaf (F : ZEllSheaf X ℓ) :
    toZEllSheaf (ofZEllSheaf F) = F := rfl

/-- Every rational sheaf is represented by its underlying integral sheaf. -/
theorem ofZEllSheaf_toZEllSheaf (F : QEllSheaf X ℓ) :
    ofZEllSheaf (toZEllSheaf F) = F := rfl

/-- Hom groups are extended from ℤ_[ℓ] to ℚ_[ℓ],
with identity `1 ⊗ 𝟙` and composition induced by integral composition. -/
instance instCategory : Category (QEllSheaf X ℓ) where
  Hom F G := ZEllSheaf.qellHom (toZEllSheaf F) (toZEllSheaf G)
  id F := ZEllSheaf.tensorQEll (𝟙 (toZEllSheaf F))
  comp {F G H} f g := ZEllSheaf.qellComp (toZEllSheaf F) (toZEllSheaf G) (toZEllSheaf H) f g
  id_comp {F G} f := by
    induction f using ZEllSheaf.qellHom_induction_on with
    | zero => exact ZEllSheaf.qellComp_zero_right _ _ _ _
    | tmul a f =>
        change (1 * a) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] (𝟙 _ ≫ f) =
          a ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] f
        rw [one_mul, Category.id_comp]
    | add f g hf hg =>
        simp only [ZEllSheaf.qellComp_add_right, hf, hg]
  comp_id {F G} f := by
    induction f using ZEllSheaf.qellHom_induction_on with
    | zero => exact ZEllSheaf.qellComp_zero_left _ _ _ _
    | tmul a f =>
        change (a * 1) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] (f ≫ 𝟙 _) =
          a ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] f
        rw [mul_one, Category.comp_id]
    | add f g hf hg =>
        simp only [ZEllSheaf.qellComp_add_left, hf, hg]
  assoc {F G H I} f g h := by
    induction f using ZEllSheaf.qellHom_induction_on with
    | zero => simp only [ZEllSheaf.qellComp_zero_left]
    | add f f' hf hf' =>
        simp only [ZEllSheaf.qellComp_add_left, hf, hf']
    | tmul a f =>
        induction g using ZEllSheaf.qellHom_induction_on with
        | zero => simp only [ZEllSheaf.qellComp_zero_left, ZEllSheaf.qellComp_zero_right]
        | add g g' hg hg' =>
            simp only [ZEllSheaf.qellComp_add_left, ZEllSheaf.qellComp_add_right, hg, hg']
        | tmul b g =>
            induction h using ZEllSheaf.qellHom_induction_on with
            | zero => simp only [ZEllSheaf.qellComp_zero_right]
            | add h h' hh hh' =>
                simp only [ZEllSheaf.qellComp_add_right, hh, hh']
            | tmul c h =>
                change ((a * b) * c) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] ((f ≫ g) ≫ h) =
                  (a * (b * c)) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] (f ≫ (g ≫ h))
                rw [mul_assoc, Category.assoc]

/-- The Hom groups carry the additive structure of their tensor products. -/
instance instPreadditive : Preadditive (QEllSheaf X ℓ) where
  homGroup F G := inferInstanceAs
    (AddCommGroup (ZEllSheaf.qellHom (toZEllSheaf F) (toZEllSheaf G)))
  add_comp _ _ _ := ZEllSheaf.qellComp_add_left _ _ _
  comp_add _ _ _ := ZEllSheaf.qellComp_add_right _ _ _

/-- Rationalized composition is ℚ_[ℓ]-bilinear. -/
instance instLinear : Linear ℚ_[ℓ] (QEllSheaf X ℓ) where
  homModule F G := inferInstanceAs
    (Module ℚ_[ℓ] (ZEllSheaf.qellHom (toZEllSheaf F) (toZEllSheaf G)))
  smul_comp _ _ _ := ZEllSheaf.qellComp_smul_left _ _ _
  comp_smul _ _ _ := ZEllSheaf.qellComp_smul_right _ _ _

/-- The identity in the rationalized category is the image of the integral identity. -/
theorem id_eq (F : QEllSheaf X ℓ) :
    𝟙 F = ZEllSheaf.tensorQEll (𝟙 (toZEllSheaf F)) := rfl

/-- Composition of pure-tensor morphisms in the rationalized category. -/
theorem comp_tmul {F G H : QEllSheaf X ℓ} (a b : ℚ_[ℓ])
    (f : toZEllSheaf F ⟶ toZEllSheaf G) (g : toZEllSheaf G ⟶ toZEllSheaf H) :
    ((a ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] f : F ⟶ G) ≫
        (b ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] g : G ⟶ H) : F ⟶ H) =
      (a * b) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] (f ≫ g) := by
  exact ZEllSheaf.qellComp_tmul a b f g

end QEllSheaf

namespace ZEllSheaf

/-- The quotient functor `F ↦ F ⊗ ℚ_[ℓ]`,
retaining objects and sending a morphism `f` to `1 ⊗ f`. -/
def tensorQEllFunctor : ZEllSheaf X ℓ ⥤ QEllSheaf X ℓ where
  obj := QEllSheaf.ofZEllSheaf
  map f := tensorQEll f
  map_id F := rfl
  map_comp f g := by
    change tensorQEll (f ≫ g) = qellComp _ _ _ (tensorQEll f) (tensorQEll g)
    change (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] (f ≫ g) =
      (1 * 1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ], algebraMap ℤ_[ℓ] ℚ_[ℓ]] (f ≫ g)
    rw [one_mul]

/-- On objects the quotient functor keeps the same integral representative. -/
theorem tensorQEllFunctor_obj (F : ZEllSheaf X ℓ) :
    (tensorQEllFunctor : ZEllSheaf X ℓ ⥤ QEllSheaf X ℓ).obj F =
      QEllSheaf.ofZEllSheaf F := rfl

/-- The quotient functor acts on morphisms by the existing tensor map. -/
theorem tensorQEllFunctor_map {F G : ZEllSheaf X ℓ} (f : F ⟶ G) :
    (tensorQEllFunctor : ZEllSheaf X ℓ ⥤ QEllSheaf X ℓ).map f = tensorQEll f := rfl

/-- The rationalization functor preserves addition of morphisms. -/
instance tensorQEllFunctor_additive :
    (tensorQEllFunctor : ZEllSheaf X ℓ ⥤ QEllSheaf X ℓ).Additive where
  map_add {F G f g} := by
    change tensorQEll (f + g) = tensorQEll f + tensorQEll g
    exact TensorProduct.tmul_add _ _ _

/-- Rationalization is localization at morphisms with torsion kernel and cokernel. -/
instance tensorQEllFunctor_isLocalization :
    (tensorQEllFunctor : ZEllSheaf X ℓ ⥤ QEllSheaf X ℓ).IsLocalization
      (torsion : ObjectProperty (ZEllSheaf X ℓ)).isoModSerre := sorry

end ZEllSheaf

namespace QEllSheaf

/-- Rational ℓ-adic sheaves form an abelian category, as the Serre quotient by torsion. -/
instance instAbelian : Abelian (QEllSheaf X ℓ) :=
  ObjectProperty.SerreClassLocalization.abelian
    (ZEllSheaf.tensorQEllFunctor : ZEllSheaf X ℓ ⥤ QEllSheaf X ℓ)
    (ZEllSheaf.torsion : ObjectProperty (ZEllSheaf X ℓ))

end QEllSheaf
end AlgebraicGeometry.Scheme.Etale
