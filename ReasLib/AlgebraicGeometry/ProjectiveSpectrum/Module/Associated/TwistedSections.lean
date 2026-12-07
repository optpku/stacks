module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Category
public import ReasLib.Algebra.DirectSum.NatToInt
public import ReasLib.Algebra.Module.Graded.Reindex
public import ReasLib.Algebra.Module.Graded.Decomposition
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Sections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GlobalSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated twisted sections

The integral twists of a module on a projective spectrum assemble into a graded module.  This
file keeps the underlying maps explicit and records their algebraic laws separately.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u v

namespace AlgebraicGeometry.Proj.TwistedSections

section IntegralBase

variable {R : Type v} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

namespace Integral

/-- The degree-`n` integral twisted global sections of `F`. -/
abbrev degree (F : (Proj 𝒜).Modules) (n : ℤ) : Type u :=
  Γ(ProjTwistFamily.tensorTwist
    (AssociatedModule.twistingSheaf (R := R) (A := A) 𝒜) F n, ⊤)

end Integral

/-- Multiplication by `p` sends the shift by `n` into the shift by `(m : ℤ) + n`. -/
theorem mulMapsTo {m : ℕ} (p : 𝒜 m) (n i : ℤ) (g : A)
    (hg : g ∈ GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading 𝒜) n i) :
    LinearMap.mulLeft A p.1 g ∈ GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading 𝒜) ((m : ℤ) + n) i := by
  simp only [GradedModule.shiftGrading, Equiv.addRight_symm_apply, neg_neg] at hg ⊢
  change p.1 * g ∈ DirectSum.Decomposition.natToIntGrading 𝒜 (i + ((m : ℤ) + n))
  by_cases hn : 0 ≤ i + n
  · simp only [DirectSum.Decomposition.natToIntGrading, if_pos hn] at hg
    have ht : 0 ≤ i + ((m : ℤ) + n) := by omega
    simp only [DirectSum.Decomposition.natToIntGrading, if_pos ht]
    have he : (i + ((m : ℤ) + n)).toNat = m + (i + n).toNat := by omega
    rw [he]
    exact SetLike.mul_mem_graded p.2 hg
  · simp only [DirectSum.Decomposition.natToIntGrading, if_neg hn,
      Submodule.mem_bot] at hg
    subst g
    simp only [mul_zero]
    exact Submodule.zero_mem _

/-- The morphism of twisting sheaves induced by multiplication by a homogeneous element. -/
@[stacks 0BXF, stacks 01CV "homogeneous multiplication between twisting sheaves"]
noncomputable def twistMap {m : ℕ} (p : 𝒜 m) (n : ℤ) :
    AssociatedModule.twistingSheaf (R := R) (A := A) 𝒜 n ⟶
      AssociatedModule.twistingSheaf (R := R) (A := A) 𝒜 ((m : ℤ) + n) :=
  AssociatedModule.map
    (𝒜 := 𝒜)
    (ℳ := GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading 𝒜) n)
    (ℵ := GradedModule.shiftGrading
      (DirectSum.Decomposition.natToIntGrading 𝒜) ((m : ℤ) + n))
    (φ := LinearMap.mulLeft A p.1)
    (hφ := mulMapsTo 𝒜 p n)

/-- Tensoring `F` with the twist multiplication map. -/
@[stacks 0BXF, stacks 01CV "tensor twist multiplication map"]
noncomputable def actionMap (F : (Proj 𝒜).Modules) {m : ℕ} (p : 𝒜 m) (n : ℤ) :
    tensorObj F (AssociatedModule.twistingSheaf (R := R) (A := A) 𝒜 n) ⟶
      tensorObj F (AssociatedModule.twistingSheaf (R := R) (A := A) 𝒜 ((m : ℤ) + n)) :=
  𝟙 F ⊗ₘ twistMap 𝒜 p n

namespace Integral

/-- The homogeneous action on integral twisted global sections. -/
@[stacks 0BXF, stacks 01CV "homogeneous action on twisted global sections"]
noncomputable def smul (F : (Proj 𝒜).Modules) {m : ℕ} {n : ℤ}
    (p : 𝒜 m) (x : degree 𝒜 F n) : degree 𝒜 F ((m : ℤ) + n) :=
  (Scheme.Modules.globalSectionsMap (actionMap 𝒜 F p n)).hom x

/-- Integral twisted sections have their explicit graded scalar multiplication. -/
noncomputable instance instGSMul (F : (Proj 𝒜).Modules) :
    GradedMonoid.GSMul (fun m : ℕ ↦ 𝒜 m) (degree 𝒜 F) where
  smul := fun p x ↦ smul 𝒜 F p x

/-- The degree-zero unit acts trivially on integral twisted sections. -/
theorem one_smul (F : (Proj 𝒜).Modules) (x : GradedMonoid (degree 𝒜 F)) :
    (1 : GradedMonoid (fun m : ℕ ↦ 𝒜 m)) • x = x := by
  rcases x with ⟨n, x⟩
  have hid (h : ∀ i : ℤ, Set.MapsTo (LinearMap.mulLeft A (1 : A))
      (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n i)
      (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n i)) :
      AssociatedModule.map (𝒜 := 𝒜)
        (ℳ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n)
        (ℵ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n)
        (φ := LinearMap.mulLeft A (1 : A)) (hφ := h) =
      𝟙 (AssociatedModule.twistingSheaf (R := R) (A := A) 𝒜 n) := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext y
    apply Subtype.ext
    change LocalizedModule.map _ (LinearMap.mulLeft A (1 : A)) (s.1 y).1 = (s.1 y).1
    have hm : LinearMap.mulLeft A (1 : A) = LinearMap.id := by
      apply LinearMap.ext
      intro a
      exact one_mul a
    rw [hm]
    simp
  have hunit (k : ℤ) (hk : k = n)
      (h : ∀ i : ℤ, Set.MapsTo (LinearMap.mulLeft A (1 : A))
        (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n i)
        (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) k i)) :
      HEq ((Scheme.Modules.globalSectionsMap
        (𝟙 F ⊗ₘ AssociatedModule.map (𝒜 := 𝒜)
          (ℳ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n)
          (ℵ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) k)
          (φ := LinearMap.mulLeft A (1 : A)) (hφ := h))).hom x) x := by
    subst k
    rw [hid]
    change HEq (((𝟙 F ⊗ₘ 𝟙 (AssociatedModule.twistingSheaf (R := R) (A := A) 𝒜 n)).val.app
      (Opposite.op ⊤)).hom x) x
    rw [id_tensorHom_id]
    rfl
  apply Sigma.ext (show (0 : ℕ) +ᵥ n = n from zero_add n)
  exact hunit _ (zero_add n) (mulMapsTo 𝒜 (1 : 𝒜 0) n)

/-- Successive homogeneous actions compose as multiplication. -/
theorem mul_smul (F : (Proj 𝒜).Modules)
    (a b : GradedMonoid (fun m : ℕ ↦ 𝒜 m)) (x : GradedMonoid (degree 𝒜 F)) :
    (a * b) • x = a • b • x := by
  rcases a with ⟨i, p⟩
  rcases b with ⟨j, q⟩
  rcases x with ⟨n, x⟩
  let ℳ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n
  let ℵ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) ((j : ℤ) + n)
  let ℘ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜)
    ((i : ℤ) + ((j : ℤ) + n))
  have hcomp
      (hq : ∀ k : ℤ, Set.MapsTo (LinearMap.mulLeft A q.1) (ℳ k) (ℵ k))
      (hp : ∀ k : ℤ, Set.MapsTo (LinearMap.mulLeft A p.1) (ℵ k) (℘ k))
      (hpq : ∀ k : ℤ, Set.MapsTo (LinearMap.mulLeft A (p.1 * q.1)) (ℳ k) (℘ k)) :
      AssociatedModule.map (𝒜 := 𝒜) (ℳ := ℳ) (ℵ := ℘)
        (φ := LinearMap.mulLeft A (p.1 * q.1)) (hφ := hpq) =
      AssociatedModule.map (𝒜 := 𝒜) (ℳ := ℳ) (ℵ := ℵ)
        (φ := LinearMap.mulLeft A q.1) (hφ := hq) ≫
      AssociatedModule.map (𝒜 := 𝒜) (ℳ := ℵ) (ℵ := ℘)
        (φ := LinearMap.mulLeft A p.1) (hφ := hp) := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext y
    apply Subtype.ext
    change LocalizedModule.map _ (LinearMap.mulLeft A (p.1 * q.1)) (s.1 y).1 =
      LocalizedModule.map _ (LinearMap.mulLeft A p.1)
        (LocalizedModule.map _ (LinearMap.mulLeft A q.1) (s.1 y).1)
    have hm : LinearMap.mulLeft A (p.1 * q.1) =
        (LinearMap.mulLeft A p.1).comp (LinearMap.mulLeft A q.1) := by
      apply LinearMap.ext
      intro a
      exact mul_assoc _ _ _
    rw [hm]
    exact congrArg
      (fun h : LocalizedModule _ A →ₗ[A] LocalizedModule _ A ↦ h (s.1 y).1)
      (IsLocalizedModule.map_comp' _ (LocalizedModule.mkLinearMap _ A)
        (LocalizedModule.mkLinearMap _ A) (LocalizedModule.mkLinearMap _ A)
        (LinearMap.mulLeft A q.1) (LinearMap.mulLeft A p.1))
  have haction (k : ℤ) (hk : k = (i : ℤ) + ((j : ℤ) + n))
      (h : ∀ l : ℤ, Set.MapsTo (LinearMap.mulLeft A (p.1 * q.1)) (ℳ l)
        (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) k l)) :
      HEq ((Scheme.Modules.globalSectionsMap
        (𝟙 F ⊗ₘ AssociatedModule.map (𝒜 := 𝒜) (ℳ := ℳ)
          (ℵ := GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) k)
          (φ := LinearMap.mulLeft A (p.1 * q.1)) (hφ := h))).hom x)
        (smul 𝒜 F p (smul 𝒜 F q x)) := by
    subst k
    rw [hcomp (mulMapsTo 𝒜 q n) (mulMapsTo 𝒜 p ((j : ℤ) + n)) h]
    change HEq ((Scheme.Modules.globalSectionsMap
      (𝟙 F ⊗ₘ (twistMap 𝒜 q n ≫ twistMap 𝒜 p ((j : ℤ) + n)))).hom x)
      (smul 𝒜 F p (smul 𝒜 F q x))
    rw [← Category.id_comp (𝟙 F), ← tensorHom_comp_tensorHom]
    rfl
  have hindex : ((i + j : ℕ) : ℤ) + n = (i : ℤ) + ((j : ℤ) + n) := by
    rw [Nat.cast_add, add_assoc]
  apply Sigma.ext hindex
  exact haction _ hindex
    (mulMapsTo 𝒜 (⟨p.1 * q.1, SetLike.mul_mem_graded p.2 q.2⟩ : 𝒜 (i + j)) n)

/-- A homogeneous scalar distributes over addition of integral twisted sections. -/
theorem smul_add (F : (Proj 𝒜).Modules) {m : ℕ} {n : ℤ}
    (p : 𝒜 m) (x y : degree 𝒜 F n) :
    smul 𝒜 F p (x + y) = smul 𝒜 F p x + smul 𝒜 F p y := by
  exact map_add (Scheme.Modules.globalSectionsMap (actionMap 𝒜 F p n)).hom x y

/-- A homogeneous scalar sends zero integral twisted section to zero. -/
theorem smul_zero (F : (Proj 𝒜).Modules) {m : ℕ} {n : ℤ} (p : 𝒜 m) :
    smul 𝒜 F p (0 : degree 𝒜 F n) = 0 := by
  exact map_zero (Scheme.Modules.globalSectionsMap (actionMap 𝒜 F p n)).hom

/-- Addition of homogeneous scalars distributes through the integral action. -/
theorem add_smul (F : (Proj 𝒜).Modules) {m : ℕ} {n : ℤ}
    (p q : 𝒜 m) (x : degree 𝒜 F n) :
    smul 𝒜 F (p + q) x = smul 𝒜 F p x + smul 𝒜 F q x := by
  have ht : twistMap 𝒜 (p + q) n = twistMap 𝒜 p n + twistMap 𝒜 q n := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    apply Subtype.ext
    change LocalizedModule.map _ (LinearMap.mulLeft A (p.1 + q.1)) (s.1 x).1 =
      LocalizedModule.map _ (LinearMap.mulLeft A p.1) (s.1 x).1 +
        LocalizedModule.map _ (LinearMap.mulLeft A q.1) (s.1 x).1
    have hm : LinearMap.mulLeft A (p.1 + q.1) =
        LinearMap.mulLeft A p.1 + LinearMap.mulLeft A q.1 := by
      apply LinearMap.ext
      intro a
      exact add_mul _ _ _
    rw [hm]
    exact congrArg (fun h ↦ h (s.1 x).1)
      ((IsLocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl
        (LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl A)
        (LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl A)).map_add
          (LinearMap.mulLeft A p.1) (LinearMap.mulLeft A q.1))
  unfold smul actionMap
  rw [ht, MonoidalPreadditive.tensor_add]
  rfl

/-- The zero homogeneous scalar acts by zero on integral twisted sections. -/
theorem zero_smul (F : (Proj 𝒜).Modules) {m : ℕ} {n : ℤ} (x : degree 𝒜 F n) :
    smul 𝒜 F (0 : 𝒜 m) x = 0 := by
  have ht : twistMap 𝒜 (0 : 𝒜 m) n = 0 := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    apply Subtype.ext
    change LocalizedModule.map _ (LinearMap.mulLeft A (0 : A)) (s.1 x).1 = 0
    have hm : LinearMap.mulLeft A (0 : A) = 0 := by
      apply LinearMap.ext
      intro a
      exact zero_mul a
    rw [hm]
    exact congrArg (fun h ↦ h (s.1 x).1)
      ((IsLocalizedModule.map x.1.asHomogeneousIdeal.toIdeal.primeCompl
        (LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl A)
        (LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl A)).map_zero)
  unfold smul actionMap
  rw [ht, MonoidalPreadditive.tensor_zero]
  rfl

/-- Integral twisted sections form a graded multiplicative action. -/
noncomputable instance instGMulAction (F : (Proj 𝒜).Modules) :
    GradedMonoid.GMulAction (fun m : ℕ ↦ 𝒜 m) (degree 𝒜 F) where
  one_smul := one_smul 𝒜 F
  mul_smul := mul_smul 𝒜 F

/-- Integral twisted sections form a graded distributive multiplicative action. -/
noncomputable instance instGdistribMulAction (F : (Proj 𝒜).Modules) :
    DirectSum.GdistribMulAction (fun m : ℕ ↦ 𝒜 m) (degree 𝒜 F) where
  smul_add := smul_add 𝒜 F
  smul_zero := smul_zero 𝒜 F

/-- Integral twisted sections form a graded module over `𝒜`. -/
noncomputable instance instGmodule (F : (Proj 𝒜).Modules) :
    DirectSum.Gmodule (fun m : ℕ ↦ 𝒜 m) (degree 𝒜 F) where
  add_smul := add_smul 𝒜 F
  zero_smul := zero_smul 𝒜 F

end Integral

namespace Integral

/-- The map on one integral twisted-section degree induced by `f`. -/
noncomputable def mapDegree {F G : (Proj 𝒜).Modules} (f : F ⟶ G) (n : ℤ) :
    degree 𝒜 F n →+ degree 𝒜 G n :=
  (Scheme.Modules.globalSectionsMap
    (f ⊗ₘ 𝟙 (AssociatedModule.twistingSheaf (R := R) (A := A) 𝒜 n))).hom

end Integral

end IntegralBase

section NonnegativeBase

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

namespace Nonnegative

/-- The nonnegative degree-`n` piece of twisted sections. -/
abbrev degree (F : (Proj 𝒜).Modules) (n : ℕ) : Type u :=
  Integral.degree 𝒜 F (n : ℤ)

/-- The direct sum of the nonnegative twisted-section pieces. -/
abbrev carrier (F : (Proj 𝒜).Modules) : Type u :=
  ⨁ n : ℕ, degree 𝒜 F n

/-- The integer grading on the nonnegative twisted-section direct sum. -/
abbrev grading (F : (Proj 𝒜).Modules) : ℤ → Submodule ℤ (carrier 𝒜 F) :=
  DirectSum.natToIntGrading (R := ℤ) (degree 𝒜 F)

/-- 0BXF: Nonnegative twisted sections form the graded module obtained by reindexing the
integral twisted-section action along the canonical inclusion `ℕ → ℤ`. -/
@[stacks 0BXF]
noncomputable instance instGmodule (F : (Proj 𝒜).Modules) :
    DirectSum.Gmodule (fun m : ℕ ↦ 𝒜 m) (degree 𝒜 F) :=
  DirectSum.Gmodule.reindex AddAction.natIntHom (Integral.degree 𝒜 F)

/-- The reindexed homogeneous action is the integral action transported along `Nat.cast_add`. -/
theorem gsmul_eq_integral_smul (F : (Proj 𝒜).Modules) {m n : ℕ}
    (p : 𝒜 m) (x : degree 𝒜 F n) :
    GradedMonoid.GSMul.smul (A := fun i : ℕ ↦ 𝒜 i) (M := degree 𝒜 F) p x =
      Eq.mp (congrArg (Integral.degree 𝒜 F) (Nat.cast_add m n)).symm
        (Integral.smul 𝒜 F p x) := rfl

/-- The module over `A` induced from the graded direct-sum action. -/
noncomputable instance instModule (F : (Proj 𝒜).Modules) : Module A (carrier 𝒜 F) :=
  DirectSum.Gmodule.moduleOfDecomposition 𝒜 (degree 𝒜 F)

/-- The induced `A`-action on pure summands is the homogeneous twisted-section action. -/
theorem smul_of (F : (Proj 𝒜).Modules) {m n : ℕ}
    (p : 𝒜 m) (x : degree 𝒜 F n) :
    (p : A) • DirectSum.of (degree 𝒜 F) n x =
      DirectSum.of (degree 𝒜 F) (m + n)
        (GradedMonoid.GSMul.smul (A := fun i : ℕ ↦ 𝒜 i) (M := degree 𝒜 F) p x) := by
  change (DirectSum.decomposeRingEquiv 𝒜 (p : A)) • DirectSum.of (degree 𝒜 F) n x = _
  rw [show DirectSum.decomposeRingEquiv 𝒜 (p : A) =
    DirectSum.of (fun i ↦ 𝒜 i) m p from DirectSum.decompose_coe 𝒜 p]
  exact DirectSum.Gmodule.of_smul_of (fun i ↦ 𝒜 i) (degree 𝒜 F) p x

/-- The induced `A`-action agrees with the base `ℤ`-module structure. -/
theorem isScalarTower (F : (Proj 𝒜).Modules) :
    IsScalarTower ℤ A (carrier 𝒜 F) := by
  infer_instance

/-- The induced action of a homogeneous scalar preserves the translated direct-sum grading. -/
theorem smulMem (F : (Proj 𝒜).Modules) {m : ℕ} {n : ℤ}
    {p : A} (hp : p ∈ 𝒜 m) {x : carrier 𝒜 F} (hx : x ∈ grading 𝒜 F n) :
    p • x ∈ grading 𝒜 F ((m : ℤ) + n) := by
  change x ∈ DirectSum.natToIntGrading (R := ℤ) (degree 𝒜 F) n at hx
  change p • x ∈ DirectSum.natToIntGrading (R := ℤ) (degree 𝒜 F) ((m : ℤ) + n)
  by_cases hn : 0 ≤ n
  · simp only [DirectSum.natToIntGrading, if_pos hn] at hx
    obtain ⟨y, rfl⟩ := hx
    have ht : 0 ≤ (m : ℤ) + n := by omega
    simp only [DirectSum.natToIntGrading, if_pos ht]
    have he : ((m : ℤ) + n).toNat = m + n.toNat := by omega
    rw [he]
    exact ⟨GradedMonoid.GSMul.smul (A := fun i ↦ 𝒜 i)
      (M := degree 𝒜 F) ⟨p, hp⟩ y, (smul_of 𝒜 F ⟨p, hp⟩ y).symm⟩
  · simp only [DirectSum.natToIntGrading, if_neg hn, Submodule.mem_bot] at hx
    subst x
    simp only [smul_zero]
    exact Submodule.zero_mem _

/-- The direct-sum grading is compatible with the induced `A`-action. -/
noncomputable instance instGradedSMul (F : (Proj 𝒜).Modules) :
    SetLike.GradedSMul 𝒜 (grading 𝒜 F) where
  smul_mem := fun {i} {j} {a} {x} ha hx ↦
    smulMem 𝒜 F (m := i) (n := j) (p := a) (x := x) ha hx

/-- The twisted sections of `F`, bundled as an integer-graded left `𝒜`-module. -/
@[stacks 0BXF]
noncomputable def obj (F : (Proj 𝒜).Modules) : GradedModule.Left 𝒜 ℤ where
  carrier := carrier 𝒜 F
  moduleAlgebra := instModule 𝒜 F
  isScalarTower := isScalarTower 𝒜 F
  grading := grading 𝒜 F
  decomposition := DirectSum.natToIntGradingDecomposition (R := ℤ) (degree 𝒜 F)
  gradedSMul := instGradedSMul 𝒜 F

/-- The map on one nonnegative twisted-section degree induced by `f`. -/
noncomputable def degreeMap {F G : (Proj 𝒜).Modules} (f : F ⟶ G) (n : ℕ) :
    degree 𝒜 F n →+ degree 𝒜 G n :=
  Integral.mapDegree 𝒜 f (n : ℤ)

/-- The additive map on nonnegative direct sums induced degreewise by `f`. -/
noncomputable def mapAddHom {F G : (Proj 𝒜).Modules} (f : F ⟶ G) :
    carrier 𝒜 F →+ carrier 𝒜 G :=
  DirectSum.toAddMonoid fun n ↦
    (DirectSum.of (degree 𝒜 G) n).comp (degreeMap 𝒜 f n)

/-- The componentwise direct-sum map has the expected value on a pure summand. -/
theorem mapAddHom_of {F G : (Proj 𝒜).Modules} (f : F ⟶ G)
    (n : ℕ) (x : degree 𝒜 F n) :
    mapAddHom 𝒜 f (DirectSum.of (degree 𝒜 F) n x) =
      DirectSum.of (degree 𝒜 G) n (degreeMap 𝒜 f n x) := by
  exact DirectSum.toAddMonoid_of _ n x

/-- The componentwise direct-sum map is compatible with the induced `A`-actions. -/
theorem map_smul {F G : (Proj 𝒜).Modules} (f : F ⟶ G)
    (a : A) (x : carrier 𝒜 F) :
    mapAddHom 𝒜 f (a • x) = a • mapAddHom 𝒜 f x := by
  have hcomm {m : ℕ} (p : 𝒜 m) (n : ℤ) (y : Integral.degree 𝒜 F n) :
      Integral.mapDegree 𝒜 f ((m : ℤ) + n) (Integral.smul 𝒜 F p y) =
        Integral.smul 𝒜 G p (Integral.mapDegree 𝒜 f n y) := by
    have h : actionMap 𝒜 F p n ≫ (f ⊗ₘ 𝟙 _) =
        (f ⊗ₘ 𝟙 _) ≫ actionMap 𝒜 G p n := by
      simp only [actionMap, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    change ((actionMap 𝒜 F p n ≫ (f ⊗ₘ 𝟙 _)).val.app (Opposite.op ⊤)).hom y =
      (((f ⊗ₘ 𝟙 _) ≫ actionMap 𝒜 G p n).val.app (Opposite.op ⊤)).hom y
    rw [h]
  have hcast {i j : ℤ} (h : i = j) (y : Integral.degree 𝒜 F i) :
      Integral.mapDegree 𝒜 f j (Eq.mp (congrArg (Integral.degree 𝒜 F) h) y) =
        Eq.mp (congrArg (Integral.degree 𝒜 G) h) (Integral.mapDegree 𝒜 f i y) := by
    cases h
    rfl
  have hdegree {m n : ℕ} (p : 𝒜 m) (y : degree 𝒜 F n) :
      degreeMap 𝒜 f (m + n) (GradedMonoid.GSMul.smul
        (A := fun i ↦ 𝒜 i) (M := degree 𝒜 F) p y) =
      GradedMonoid.GSMul.smul (A := fun i ↦ 𝒜 i) (M := degree 𝒜 G)
        p (degreeMap 𝒜 f n y) := by
    simp only [gsmul_eq_integral_smul, degreeMap]
    rw [hcast ((Nat.cast_add m n).symm), hcomm]
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp only [zero_smul, map_zero]
  | homogeneous p =>
      induction x using DirectSum.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | of n y => rw [smul_of, mapAddHom_of, mapAddHom_of, smul_of, hdegree]
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | add a b ha hb => simp only [add_smul, map_add, ha, hb]

/-- The componentwise direct-sum map as an `A`-linear map. -/
noncomputable def mapLinear {F G : (Proj 𝒜).Modules} (f : F ⟶ G) :
    carrier 𝒜 F →ₗ[A] carrier 𝒜 G where
  toFun := mapAddHom 𝒜 f
  map_add' := (mapAddHom 𝒜 f).map_add
  map_smul' := map_smul 𝒜 f

/-- The componentwise map preserves each integer component of the direct-sum grading. -/
theorem map_mem {F G : (Proj 𝒜).Modules} (f : F ⟶ G)
    (n : ℤ) (x : carrier 𝒜 F) (hx : x ∈ grading 𝒜 F n) :
    mapLinear 𝒜 f x ∈ grading 𝒜 G n := by
  change mapAddHom 𝒜 f x ∈ DirectSum.natToIntGrading (R := ℤ) (degree 𝒜 G) n
  change x ∈ DirectSum.natToIntGrading (R := ℤ) (degree 𝒜 F) n at hx
  by_cases hn : 0 ≤ n
  · simp only [DirectSum.natToIntGrading, if_pos hn] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨degreeMap 𝒜 f n.toNat y, (mapAddHom_of 𝒜 f n.toNat y).symm⟩
  · simp only [DirectSum.natToIntGrading, if_neg hn, Submodule.mem_bot] at hx ⊢
    subst x
    exact map_zero (mapAddHom 𝒜 f)

/-- The graded morphism on twisted sections induced by a module morphism. -/
@[stacks 0BXF]
noncomputable def map {F G : (Proj 𝒜).Modules} (f : F ⟶ G) :
    obj 𝒜 F ⟶ obj 𝒜 G :=
  GradedModule.Left.Hom.ofLinearMap (mapLinear 𝒜 f) (map_mem 𝒜 f)

/-- The graded map has the expected value on a pure nonnegative summand. -/
theorem map_of {F G : (Proj 𝒜).Modules} (f : F ⟶ G)
    (n : ℕ) (x : degree 𝒜 F n) :
    GradedModule.Left.Hom.toLinearMap (map 𝒜 f)
      (DirectSum.of (degree 𝒜 F) n x) =
        DirectSum.of (degree 𝒜 G) n (degreeMap 𝒜 f n x) := by
  exact mapAddHom_of 𝒜 f n x

/-- The graded map induced by the identity module morphism is the identity. -/
theorem map_id (F : (Proj 𝒜).Modules) :
    map 𝒜 (𝟙 F) = 𝟙 (obj 𝒜 F) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change mapAddHom 𝒜 (𝟙 F) x = x
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | of n x =>
      rw [mapAddHom_of]
      congr 1
      change (𝟙 F ⊗ₘ 𝟙 _).val.app (Opposite.op ⊤) x = x
      rw [id_tensorHom_id]
      rfl
  | add x y hx hy => rw [map_add, hx, hy]

/-- The graded map induced by a composite is the composite of the graded maps. -/
theorem map_comp {F G H : (Proj 𝒜).Modules} (f : F ⟶ G) (g : G ⟶ H) :
    map 𝒜 (f ≫ g) = map 𝒜 f ≫ map 𝒜 g := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change mapAddHom 𝒜 (f ≫ g) x = mapAddHom 𝒜 g (mapAddHom 𝒜 f x)
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of n x =>
      simp only [mapAddHom_of]
      congr 1
      change ((f ≫ g) ⊗ₘ 𝟙 _).val.app (Opposite.op ⊤) x =
        (g ⊗ₘ 𝟙 _).val.app (Opposite.op ⊤)
          ((f ⊗ₘ 𝟙 _).val.app (Opposite.op ⊤) x)
      rw [← Category.id_comp (𝟙 _), ← tensorHom_comp_tensorHom]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- 0BXF: Twisted sections as a functor to integer-graded left modules. -/
@[stacks 0BXF]
noncomputable def functor : (Proj 𝒜).Modules ⥤ GradedModule.Left 𝒜 ℤ where
  obj := obj 𝒜
  map := map 𝒜
  map_id := map_id 𝒜
  map_comp := map_comp 𝒜

/-- The twisted-sections functor evaluates through the bundled object constructor. -/
@[simp]
theorem functor_obj (F : (Proj 𝒜).Modules) :
    (functor 𝒜).obj F = obj 𝒜 F := rfl

/-- The twisted-sections functor maps through the bundled graded-map constructor. -/
@[simp]
theorem functor_map {F G : (Proj 𝒜).Modules} (f : F ⟶ G) :
    (functor 𝒜).map f = map 𝒜 f := rfl

section Finite

variable [IsNoetherianRing A]

/-- 0BXF: Twisted sections of a coherent module form a finite `A`-module. -/
@[stacks 0BXF]
theorem finite (F : (Proj 𝒜).Modules) [hF : F.IsCoherent] :
    Module.Finite A (obj 𝒜 F) := sorry

/-- The finitely generated graded module of twisted sections of a coherent module. -/
@[stacks 0BXF]
noncomputable def fgObj (F : RingedSpace.Coh (Proj 𝒜).toRingedSpace) :
    GradedModule.Left.FG 𝒜 ℤ :=
  ⟨obj 𝒜 F.obj, finite 𝒜 F.obj (hF := F.property)⟩

/-- 0BXF: The twisted-sections functor lifted from coherent modules to finitely generated
graded modules. -/
@[stacks 0BXF]
noncomputable def fgFunctor :
    RingedSpace.Coh (Proj 𝒜).toRingedSpace ⥤ GradedModule.Left.FG 𝒜 ℤ :=
  (GradedModule.Left.isFG 𝒜 ℤ).lift
    ((SheafOfModules.isCoherent _).ι ⋙ functor 𝒜)
    (fun F ↦ finite 𝒜 F.obj (hF := F.property))

/-- The finite twisted-sections functor evaluates through `fgObj`. -/
@[simp]
theorem fgFunctor_obj (F : RingedSpace.Coh (Proj 𝒜).toRingedSpace) :
    (fgFunctor 𝒜).obj F = fgObj 𝒜 F := rfl

/-- The finite twisted-sections functor maps through the underlying graded map. -/
@[simp]
theorem fgFunctor_map {F G : RingedSpace.Coh (Proj 𝒜).toRingedSpace} (f : F ⟶ G) :
    ((fgFunctor 𝒜).map f).hom = map 𝒜 f.hom := rfl

end Finite

end Nonnegative

end NonnegativeBase

end AlgebraicGeometry.Proj.TwistedSections
