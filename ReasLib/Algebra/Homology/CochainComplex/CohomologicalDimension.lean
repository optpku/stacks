module

public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import ReasLib.CategoryTheory.Abelian.CohomologicalDimension
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimitsEventuallyConstant
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomological Dimension and Unbounded Cochain Complexes

This file owns the complex-level convergence condition and dimension-lowering replacement
theorems associated with a cohomological-dimension function.  The categorical axioms on the
function itself live in `ReasLib.CategoryTheory.Abelian.CohomologicalDimension`.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.ShiftedDimension

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The shifted dimensions of `K` tend to `-∞` in negative degrees when every integer bound
eventually bounds `n + d (K.X n)`.  The natural-number witness also records that the relevant
values of `d` are finite. -/
@[stacks 07K6]
def TendstoNegInf (K : CochainComplex A ℤ) (d : A → WithTop ℕ) : Prop :=
  ∀ N : ℤ, ∃ n₀ : ℤ, ∀ n ≤ n₀,
    ∃ m : ℕ, d (K.X n) = m ∧ n + m ≤ N

namespace TendstoNegInf

variable {d : A → WithTop ℕ} {K L : CochainComplex A ℤ}

/-- The quantified bound characterizing shifted-dimension convergence. -/
theorem iff : TendstoNegInf K d ↔
    ∀ N : ℤ, ∃ n₀ : ℤ, ∀ n ≤ n₀,
      ∃ m : ℕ, d (K.X n) = m ∧ n + m ≤ N := sorry

/-- Sufficiently far in negative degrees, a complex with shifted dimension tending to `-∞`
has finite dimension values. -/
theorem eventuallyFinite (hK : TendstoNegInf K d) (N : ℤ) :
    ∃ n₀ : ℤ, ∀ n ≤ n₀, ∃ m : ℕ, d (K.X n) = m := sorry

/-- Shifted-dimension convergence is invariant under isomorphisms of complexes when `d` is a
cohomological-dimension function. -/
theorem iffOfIso [CategoryTheory.CohomologicalDimension.IsFunction d] (e : K ≅ L) :
    TendstoNegInf K d ↔ TendstoNegInf L d := sorry

/-- 07K6 (Lemma 13.32.1): a complex whose shifted dimensions tend to `-∞` admits a
quasi-isomorphic replacement in the termwise zero locus of `d`. -/
@[stacks 07K6]
theorem existsQuasiIso [CategoryTheory.CohomologicalDimension.IsFunction d]
    (hK : TendstoNegInf K d) :
    ∃ (L : CochainComplex A ℤ) (α : K ⟶ L),
      QuasiIso α ∧
        CochainComplex.termsIn
          (CategoryTheory.CohomologicalDimension.zeroLocus d) L := sorry

/-- The numerical view of `existsQuasiIso`, exposing zero dimension of every replacement term. -/
theorem existsQuasiIso_zero [CategoryTheory.CohomologicalDimension.IsFunction d]
    (hK : TendstoNegInf K d) :
    ∃ (L : CochainComplex A ℤ) (α : K ⟶ L),
      QuasiIso α ∧ ∀ n : ℤ, d (L.X n) = 0 := sorry

end TendstoNegInf

end CochainComplex.ShiftedDimension

namespace CochainComplex.ShiftedDimension

open CategoryTheory.Limits

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A zero-dimensional epi cover lowers the dimension of the adjacent kernel term.
The two numerical estimates are unbundled so this step needs neither chosen covers
nor a second dimension-function class. -/
theorem epi_kernel_step_le
    {d : A → WithTop ℕ}
    (h_biprod : ∀ X Y : A, d (X ⊞ Y) ≤ max (d X) (d Y))
    (h_kernel : ∀ {S : ShortComplex A}, S.ShortExact →
      d S.X₁ ≤ max (d S.X₃ - 1) (d S.X₂))
    {X Y P : A} (π : P ⟶ X) [Epi π] (f : Y ⟶ X) (hP : d P = 0) :
    d (kernel (biprod.desc π f)) ≤ max (d X - 1) (d Y) := by
  let S := ShortComplex.mk (kernel.ι (biprod.desc π f)) (biprod.desc π f)
    (kernel.condition _)
  have hS : S.ShortExact := { exact := S.exact_of_f_is_kernel (kernelIsKernel _) }
  have h := (h_kernel hS).trans (max_le_max le_rfl (h_biprod P Y))
  simpa [S, hP] using h

/-- The epi/kernel step preserves the zero locus. -/
theorem epi_kernel_step_eq_zero
    {d : A → WithTop ℕ}
    (h_biprod : ∀ X Y : A, d (X ⊞ Y) ≤ max (d X) (d Y))
    (h_kernel : ∀ {S : ShortComplex A}, S.ShortExact →
      d S.X₁ ≤ max (d S.X₃ - 1) (d S.X₂))
    {X Y P : A} (π : P ⟶ X) [Epi π] (f : Y ⟶ X)
    (hX : d X = 0) (hY : d Y = 0) (hP : d P = 0) :
    d (kernel (biprod.desc π f)) = 0 := by
  apply le_antisymm _ zero_le
  simpa [hX, hY] using epi_kernel_step_le h_biprod h_kernel π f hP

/-- Enough zero-dimensional epi covers supply the input to one left replacement step.
The cover witness is eliminated only in this existence proof. -/
theorem exists_epi_kernel_step
    {d : A → WithTop ℕ}
    [ObjectProperty.HasEpiCover (CategoryTheory.CohomologicalDimension.zeroLocus d)]
    (h_biprod : ∀ X Y : A, d (X ⊞ Y) ≤ max (d X) (d Y))
    (h_kernel : ∀ {S : ShortComplex A}, S.ShortExact →
      d S.X₁ ≤ max (d S.X₃ - 1) (d S.X₂))
    {X Y : A} (f : Y ⟶ X) :
    ∃ (P : A) (π : P ⟶ X), Epi π ∧ d P = 0 ∧
      d (kernel (biprod.desc π f)) ≤ max (d X - 1) (d Y) := by
  obtain ⟨P, hP, π, hπ⟩ := ObjectProperty.HasEpiCover.exists_epi
    (P := CategoryTheory.CohomologicalDimension.zeroLocus d) X
  letI := hπ
  exact ⟨P, π, hπ, hP, epi_kernel_step_le h_biprod h_kernel π f hP⟩

end CochainComplex.ShiftedDimension


namespace CochainComplex.ShiftedDimension

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The convergence condition for epi/kernel replacements: `n - d (K.X n)` tends
to `+∞` as `n` tends to `+∞`. The witnesses require finite dimensions on the tail. -/
def TendstoPosInf (K : CochainComplex A ℤ) (d : A → WithTop ℕ) : Prop :=
  ∀ N : ℤ, ∃ n₀ : ℤ, ∀ n, n₀ ≤ n →
    ∃ m : ℕ, d (K.X n) = m ∧ N ≤ n - m

namespace TendstoPosInf

/-- A uniform finite bound implies the convergence needed for left replacements. -/
theorem of_uniform_bound {K : CochainComplex A ℤ} {d : A → WithTop ℕ}
    (b : ℕ) (hb : ∀ n, d (K.X n) ≤ (b : WithTop ℕ)) : TendstoPosInf K d := by
  intro N
  refine ⟨N + b, fun n hn => ?_⟩
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (by simp) (hb n))
  have hmb : m ≤ b := WithTop.coe_le_coe.mp (by simpa [← hm] using hb n)
  exact ⟨m, hm.symm, by omega⟩

end TendstoPosInf

/- The local epi/kernel step. The kernel is taken of `(π, -f)`, so its two
projections give a commuting square over the old differential `f`. No cover is chosen here. -/
namespace LeftStep

open CategoryTheory.Limits

variable (S : ShortComplex A) {P : A} (π : P ⟶ S.X₂)

/-- The adjacent term in an elementary left replacement. -/
noncomputable abbrev adjacent := kernel (biprod.desc π (-S.f))

/-- Projection to the new term in the replaced degree. -/
noncomputable def toCover : adjacent S π ⟶ P :=
  kernel.ι (biprod.desc π (-S.f)) ≫ biprod.fst

/-- The component of the comparison to the old adjacent term. -/
noncomputable def toOld : adjacent S π ⟶ S.X₁ :=
  kernel.ι (biprod.desc π (-S.f)) ≫ biprod.snd

/-- The defining kernel equation is precisely differential compatibility. -/
@[reassoc]
theorem square : toCover S π ≫ π = toOld S π ≫ S.f := by
  have hdesc : biprod.desc π (-S.f) = biprod.fst ≫ π - biprod.snd ≫ S.f := by
    simp [biprod.desc_eq, sub_eq_add_neg]
  apply sub_eq_zero.mp
  have h := (congrArg (fun f => kernel.ι (biprod.desc π (-S.f)) ≫ f) hdesc).symm.trans
    (kernel.condition (biprod.desc π (-S.f)))
  simpa only [Preadditive.comp_sub, Category.assoc, toCover, toOld] using h

/-- The three affected terms, with the actual new differentials. -/
noncomputable def shortComplex : ShortComplex A :=
  ShortComplex.mk (toCover S π) (π ≫ S.g) (by
    rw [← Category.assoc, square, Category.assoc, S.zero, comp_zero])

/-- The local comparison points from the replacement to the original complex. -/
noncomputable def comparison : shortComplex S π ⟶ S where
  τ₁ := toOld S π
  τ₂ := π
  τ₃ := 𝟙 S.X₃
  comm₁₂ := (square S π).symm
  comm₂₃ := by simp [shortComplex]

/-- The previous differential lifts explicitly to the new adjacent term. -/
noncomputable def incoming {W : A} (a : W ⟶ S.X₁) (ha : a ≫ S.f = 0) :
    W ⟶ adjacent S π :=
  kernel.lift _ (biprod.lift 0 a) (by simp [ha])

@[reassoc (attr := simp)]
theorem incoming_toCover {W : A} (a : W ⟶ S.X₁) (ha : a ≫ S.f = 0) :
    incoming S π a ha ≫ toCover S π = 0 := by
  simp [incoming, toCover]

@[reassoc (attr := simp)]
theorem incoming_toOld {W : A} (a : W ⟶ S.X₁) (ha : a ≫ S.f = 0) :
    incoming S π a ha ≫ toOld S π = a := by
  simp [incoming, toOld]

/-- The explicit adjacent term satisfies the epi/kernel dimension estimate. -/
theorem adjacent_dimension_le {d : A → WithTop ℕ}
    (hshort : ∀ {T : ShortComplex A}, T.ShortExact →
      d T.X₁ ≤ max (d T.X₃ - 1) (d T.X₂))
    (hbiprod : ∀ X Y : A, d (X ⊞ Y) ≤ max (d X) (d Y)) [Epi π]
    (hP : d P = 0) :
    d (adjacent S π) ≤ max (d S.X₂ - 1) (d S.X₁) := by
  let T := ShortComplex.mk (kernel.ι (biprod.desc π (-S.f))) (biprod.desc π (-S.f))
    (kernel.condition _)
  have hT : T.ShortExact := { exact := T.exact_of_f_is_kernel (kernelIsKernel _) }
  have h := (hshort hT).trans (max_le_max le_rfl (hbiprod P S.X₁))
  simpa [T, adjacent, hP] using h

end LeftStep

end CochainComplex.ShiftedDimension

namespace CochainComplex.LeftReplacement

open scoped ZeroObject

open CategoryTheory.Limits HomologicalComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A degreewise epimorphism with acyclic kernel is a quasi-isomorphism. -/
theorem quasiIso_of_epi_of_acyclic_kernel {K L : CochainComplex A ℤ}
    (f : K ⟶ L) [Epi f] (h : (kernel f).Acyclic) : QuasiIso f := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact := { exact := S.exact_of_f_is_kernel (kernelIsKernel f) }
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h₀ := (h i).isZero_homology
  have h₁ := (h (i + 1)).isZero_homology
  have hm : Mono (homologyMap f i) :=
    (ShortComplex.exact_iff_mono _ (h₀.eq_of_src _ _)).mp (hS.homology_exact₂ i)
  have he : Epi (homologyMap f i) :=
    (ShortComplex.exact_iff_epi _ (h₁.eq_of_tgt _ _)).mp
      (hS.homology_exact₃ i (i + 1) rfl)
  exact isIso_of_mono_of_epi _

/-- The projection of a pullback of an epimorphic quasi-isomorphism is a
quasi-isomorphism. The kernel comparison is the canonical map of the square. -/
theorem pullback_fst_quasiIso {K D E : CochainComplex A ℤ}
    (u : K ⟶ D) (p : E ⟶ D) [Epi p] [QuasiIso p] :
    QuasiIso (pullback.fst u p) := by
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact := { exact := S.exact_of_f_is_kernel (kernelIsKernel p) }
  have hk : (kernel p).Acyclic := hS.acyclic_X₁ inferInstance
  have hi := isIso_kernel_map_of_isPullback (IsPullback.of_hasPullback u p)
  apply quasiIso_of_epi_of_acyclic_kernel
  intro i
  exact (hk i).of_iso
    (asIso (kernel.map (pullback.fst u p) p (pullback.snd u p) u
      (pullback.condition (f := u) (g := p)))).symm


/-- The two disk degrees are adjacent in the cochain shape. -/
theorem diskRel (n : ℤ) : (ComplexShape.up ℤ).Rel (n - 1) n := by
  change n - 1 + 1 = n
  omega

/-- The contractible complex `X --id--> X` in degrees `n - 1` and `n`. -/
noncomputable abbrev disk (X : A) (n : ℤ) : CochainComplex A ℤ :=
  HomologicalComplex.double (𝟙 X) (diskRel n)

/-- The degreewise components of the canonical map to the disk on `K.X n`. -/
noncomputable def toDiskComponent (K : CochainComplex A ℤ) (n i : ℤ) :
    K.X i ⟶ (disk (K.X n) n).X i := by
  classical
  by_cases h₀ : i = n - 1
  · subst i
    exact K.d (n - 1) n ≫ (doubleXIso₀ _ (diskRel n)).inv
  · by_cases h₁ : i = n
    · subst i
      exact (doubleXIso₁ _ (diskRel n) (show n - 1 ≠ n by omega)).inv
    · exact 0

@[simp]
theorem toDiskComponent_lower (K : CochainComplex A ℤ) (n : ℤ) :
    toDiskComponent K n (n - 1) = K.d (n - 1) n ≫ (doubleXIso₀ _ (diskRel n)).inv := by
  simp [toDiskComponent]

@[simp]
theorem toDiskComponent_upper (K : CochainComplex A ℤ) (n : ℤ) :
    toDiskComponent K n n = (doubleXIso₁ _ (diskRel n) (show n - 1 ≠ n by omega)).inv := by
  simp [toDiskComponent, show n ≠ n - 1 by omega]

theorem toDiskComponent_other (K : CochainComplex A ℤ) (n i : ℤ)
    (h₀ : i ≠ n - 1) (h₁ : i ≠ n) : toDiskComponent K n i = 0 := by
  simp [toDiskComponent, h₀, h₁]

/-- The canonical map to the disk on `K.X n` uses the identity in degree `n`
and the differential in degree `n - 1`. -/
noncomputable def toDisk (K : CochainComplex A ℤ) (n : ℤ) :
    K ⟶ disk (K.X n) n :=
  CochainComplex.ofHom (toDiskComponent K n) (by
    intro i
    by_cases h₀ : i = n - 1
    · subst i
      rw [show n - 1 + 1 = n by omega, toDiskComponent_lower, toDiskComponent_upper,
        double_d _ _ (show n - 1 ≠ n by omega)]
      simp
    · by_cases h₁ : i = n - 2
      · subst i
        rw [show n - 2 + 1 = n - 1 by omega,
          toDiskComponent_other K n (n - 2) h₀ (by omega), toDiskComponent_lower]
        simp [← Category.assoc]
      · have hi₀ : i + 1 ≠ n - 1 := by omega
        have hi₁ : i + 1 ≠ n := by omega
        rw [toDiskComponent_other K n (i + 1) hi₀ hi₁, comp_zero]
        by_cases h₂ : i = n
        · subst i
          rw [double_d_eq_zero₀ _ _ _ _ (by omega), comp_zero]
        · rw [toDiskComponent_other K n i h₀ h₂, zero_comp])

/-- Applying a morphism to both nonzero terms of a disk. -/
noncomputable def diskMap {X Y : A} (f : X ⟶ Y) (n : ℤ) :
    disk X n ⟶ disk Y n :=
  HomologicalComplex.mkHomFromDouble (c := ComplexShape.up ℤ) (i₀ := n - 1) (i₁ := n)
    (by change n - 1 + 1 = n; omega) (by omega)
    (f ≫ (doubleXIso₀ _ (diskRel n)).inv) (f ≫ (doubleXIso₁ _ (diskRel n) (show n - 1 ≠ n by omega)).inv)
    (by simp [disk, double_d _ _ (show n - 1 ≠ n by omega)])
    (by intro k hk; rw [double_d_eq_zero₀ _ _ _ _ (show n ≠ n - 1 by omega),
        comp_zero])

/-- Each disk is acyclic, with no boundedness assumption on the ambient complex. -/
theorem disk_acyclic (X : A) (n : ℤ) : (disk X n).Acyclic := by
  intro i
  by_cases h₀ : i = n - 1
  · subst i
    rw [HomologicalComplex.exactAt_iff' _ (n - 2) (n - 1) n
      (by simp; omega) (by simp)]
    apply (ShortComplex.exact_iff_mono _ ?_).mpr
    · change Mono ((disk X n).d (n - 1) n)
      rw [double_d _ _ (show n - 1 ≠ n by omega)]
      infer_instance
    · change (disk X n).d (n - 2) (n - 1) = 0
      exact double_d_eq_zero₁ _ _ _ _ (by omega)
  · by_cases h₁ : i = n
    · subst i
      rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1)
        (by simp) (by simp)]
      apply (ShortComplex.exact_iff_epi _ ?_).mpr
      · change Epi ((disk X n).d (n - 1) n)
        rw [double_d _ _ (show n - 1 ≠ n by omega)]
        infer_instance
      · change (disk X n).d n (n + 1) = 0
        exact double_d_eq_zero₀ _ _ _ _ (by omega)
    · exact HomologicalComplex.ExactAt.of_isZero
        (isZero_double_X _ _ i h₀ h₁)

/-- A map of disks is a quasi-isomorphism, since both disks are acyclic. -/
theorem diskMap_quasiIso {X Y : A} (f : X ⟶ Y) (n : ℤ) :
    QuasiIso (diskMap f n) := by
  rw [quasiIso_iff]
  intro i
  exact (quasiIsoAt_iff_exactAt (diskMap f n) i (disk_acyclic X n i)).mpr
    (disk_acyclic Y n i)

/-- An epimorphism induces an epimorphism of disks. -/
theorem diskMap_epi {X Y : A} (f : X ⟶ Y) [Epi f] (n : ℤ) :
    Epi (diskMap f n) := by
  apply HomologicalComplex.epi_of_epi_f
  intro i
  by_cases h₀ : i = n - 1
  · subst i
    dsimp only [diskMap]
    rw [HomologicalComplex.mkHomFromDouble_f₀]
    infer_instance
  · by_cases h₁ : i = n
    · subst i
      dsimp only [diskMap]
      rw [HomologicalComplex.mkHomFromDouble_f₁]
      infer_instance
    · have : IsIso ((diskMap f n).f i) :=
        (isZero_double_X _ _ i h₀ h₁).isIso
          (isZero_double_X _ _ i h₀ h₁) _
      infer_instance

/-- The elementary left replacement is the pullback of disks along the canonical
map from `K`. Its differentials are induced by the categorical pullback. -/
noncomputable def elementary (K : CochainComplex A ℤ) (n : ℤ)
    {P : A} (π : P ⟶ K.X n) : CochainComplex A ℤ :=
  pullback (toDisk K n) (diskMap π n)

/-- The comparison of the elementary left replacement with the original complex. -/
noncomputable def elementaryTo (K : CochainComplex A ℤ) (n : ℤ)
    {P : A} (π : P ⟶ K.X n) : elementary K n π ⟶ K :=
  pullback.fst (toDisk K n) (diskMap π n)

/-- An elementary left replacement is quasi-isomorphic to the original complex. -/
theorem elementaryTo_quasiIso (K : CochainComplex A ℤ) (n : ℤ)
    {P : A} (π : P ⟶ K.X n) [Epi π] : QuasiIso (elementaryTo K n π) := by
  have := diskMap_epi π n
  have := diskMap_quasiIso π n
  exact pullback_fst_quasiIso _ _


/-- Away from the two changed degrees the elementary comparison is invertible. -/
theorem elementaryTo_isIso_f (K : CochainComplex A ℤ) (n : ℤ)
    {P : A} (π : P ⟶ K.X n) (i : ℤ) (h₀ : i ≠ n - 1) (h₁ : i ≠ n) :
    IsIso ((elementaryTo K n π).f i) := by
  have hd : IsIso ((diskMap π n).f i) :=
    (isZero_double_X _ _ i h₀ h₁).isIso (isZero_double_X _ _ i h₀ h₁) _
  exact (IsPullback.map (HomologicalComplex.eval A (ComplexShape.up ℤ) i)
    (IsPullback.of_hasPullback (toDisk K n) (diskMap π n))).isIso_fst_of_isIso hd


/-- In the replaced degree the pullback is canonically the chosen cover object. -/
noncomputable def elementaryAtIso (K : CochainComplex A ℤ) (n : ℤ)
    {P : A} (π : P ⟶ K.X n) : (elementary K n π).X n ≅ P := by
  have ht : IsIso ((toDisk K n).f n) := by
    change IsIso (toDiskComponent K n n)
    rw [toDiskComponent_upper]
    infer_instance
  have hs := (IsPullback.map (HomologicalComplex.eval A (ComplexShape.up ℤ) n)
    (IsPullback.of_hasPullback (toDisk K n) (diskMap π n))).isIso_snd_of_isIso ht
  letI : IsIso ((pullback.snd (toDisk K n) (diskMap π n)).f n) := hs
  exact @asIso _ _ _ _ ((pullback.snd (toDisk K n) (diskMap π n)).f n) hs ≪≫
    doubleXIso₁ _ (diskRel n) (show n - 1 ≠ n by omega)

@[simp]
theorem elementaryAtIso_hom (K : CochainComplex A ℤ) (n : ℤ)
    {P : A} (π : P ⟶ K.X n) :
    (elementaryAtIso K n π).hom =
      (pullback.snd (toDisk K n) (diskMap π n)).f n ≫
        (doubleXIso₁ (𝟙 P) (diskRel n) (show n - 1 ≠ n by omega)).hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The degree-`n` comparison is exactly the specified epi cover after the canonical
identification; it is not an arbitrary isomorphic replacement map. -/
@[reassoc]
theorem elementaryAtIso_hom_comp (K : CochainComplex A ℤ) (n : ℤ)
    {P : A} (π : P ⟶ K.X n) :
    (elementaryAtIso K n π).hom ≫ π = (elementaryTo K n π).f n := by
  rw [elementaryAtIso_hom]
  apply (cancel_mono (doubleXIso₁ (𝟙 (K.X n)) (diskRel n) (show n - 1 ≠ n by omega)).inv).mp
  have hw := HomologicalComplex.congr_hom
    (pullback.condition (f := toDisk K n) (g := diskMap π n)) n
  change (elementaryTo K n π).f n ≫ toDiskComponent K n n =
    (pullback.snd (toDisk K n) (diskMap π n)).f n ≫ (diskMap π n).f n at hw
  rw [toDiskComponent_upper] at hw
  dsimp only [diskMap] at hw
  rw [HomologicalComplex.mkHomFromDouble_f₁] at hw
  simpa only [diskMap, Category.assoc] using hw.symm


set_option backward.isDefEq.respectTransparency false in
/-- In the preceding degree the square is the pullback of the original
differential and the specified cover, with both maps explicitly identified. -/
theorem elementaryPrev_isPullback (K : CochainComplex A ℤ) (n : ℤ)
    {P : A} (π : P ⟶ K.X n) :
    IsPullback
      ((pullback.snd (toDisk K n) (diskMap π n)).f (n - 1) ≫
        (doubleXIso₀ (𝟙 P) (diskRel n)).hom)
      ((elementaryTo K n π).f (n - 1)) π (K.d (n - 1) n) := by
  have hs := IsPullback.map (HomologicalComplex.eval A (ComplexShape.up ℤ) (n - 1))
    (IsPullback.of_hasPullback (toDisk K n) (diskMap π n))
  apply IsPullback.flip
  apply hs.of_iso (Iso.refl _) (Iso.refl _) (doubleXIso₀ (𝟙 P) (diskRel n))
    (doubleXIso₀ (𝟙 (K.X n)) (diskRel n))
  · simp [elementaryTo]
  · simp
  · change toDiskComponent K n (n - 1) ≫ (doubleXIso₀ _ (diskRel n)).hom =
      𝟙 _ ≫ K.d (n - 1) n
    rw [toDiskComponent_lower]
    simp
  · change (diskMap π n).f (n - 1) ≫ (doubleXIso₀ _ (diskRel n)).hom =
      (doubleXIso₀ _ (diskRel n)).hom ≫ π
    dsimp only [diskMap]
    rw [HomologicalComplex.mkHomFromDouble_f₀]
    simp

/-- The preceding replacement term is the canonical kernel in the epi/kernel step. -/
noncomputable def elementaryPrevKernelIso (K : CochainComplex A ℤ) (n : ℤ)
    {P : A} (π : P ⟶ K.X n) :
    (elementary K n π).X (n - 1) ≅ kernel (biprod.desc π (-K.d (n - 1) n)) :=
  by
    let e := IsLimit.conePointUniqueUpToIso (elementaryPrev_isPullback K n π).isLimitKernelFork
      (kernelIsKernel (biprod.desc π (-K.d (n - 1) n)))
    exact e

set_option backward.isDefEq.respectTransparency false in
/-- The kernel identification commutes with the two defining projections. -/
@[reassoc]
theorem elementaryPrevKernelIso_hom_ι (K : CochainComplex A ℤ) (n : ℤ)
    {P : A} (π : P ⟶ K.X n) :
    (elementaryPrevKernelIso K n π).hom ≫ kernel.ι _ =
      biprod.lift
        ((pullback.snd (toDisk K n) (diskMap π n)).f (n - 1) ≫
          (doubleXIso₀ (𝟙 P) (diskRel n)).hom)
        ((elementaryTo K n π).f (n - 1)) := by
  simpa [elementaryPrevKernelIso, CommSq.kernelFork] using
    IsLimit.conePointUniqueUpToIso_hom_comp
      (elementaryPrev_isPullback K n π).isLimitKernelFork
      (kernelIsKernel (biprod.desc π (-K.d (n - 1) n))) WalkingParallelPair.zero

private theorem dimension_eq_of_iso_of_zero
    {d : A → WithTop ℕ}
    (h_kernel : ∀ {S : ShortComplex A}, S.ShortExact →
      d S.X₁ ≤ max (d S.X₃ - 1) (d S.X₂))
    {P : A} (hP : d P = 0) {X Y : A} (e : X ≅ Y) : d X = d Y := by
  have hzero : d (0 : A) = 0 := by
    let S : ShortComplex A := ShortComplex.mk (0 : 0 ⟶ P) (𝟙 P) (by simp)
    have hS : S.ShortExact := { exact := (S.exact_iff_mono rfl).mpr inferInstance }
    apply le_antisymm _ zero_le
    simpa [S, hP] using h_kernel hS
  have hle {X Y : A} (e : X ≅ Y) : d X ≤ d Y := by
    let S : ShortComplex A := ShortComplex.mk e.hom (0 : Y ⟶ 0) (by simp)
    have hS : S.ShortExact := { exact := (S.exact_iff_epi rfl).mpr inferInstance }
    simpa [S, hzero] using h_kernel hS
  exact le_antisymm (hle e) (hle e.symm)

/-- The two changed terms satisfy the leftward dimension estimate. -/
theorem elementary_dimension_step
    {d : A → WithTop ℕ}
    (h_biprod : ∀ X Y : A, d (X ⊞ Y) ≤ max (d X) (d Y))
    (h_kernel : ∀ {S : ShortComplex A}, S.ShortExact →
      d S.X₁ ≤ max (d S.X₃ - 1) (d S.X₂))
    (K : CochainComplex A ℤ) (n : ℤ) {P : A} (π : P ⟶ K.X n)
    [Epi π] (hP : d P = 0) :
    d ((elementary K n π).X n) = 0 ∧
      d ((elementary K n π).X (n - 1)) ≤ max (d (K.X n) - 1) (d (K.X (n - 1))) := by
  constructor
  · rw [dimension_eq_of_iso_of_zero h_kernel hP (elementaryAtIso K n π), hP]
  · rw [dimension_eq_of_iso_of_zero h_kernel hP (elementaryPrevKernelIso K n π)]
    exact ShiftedDimension.epi_kernel_step_le h_biprod h_kernel π (-K.d (n - 1) n) hP


/-- A single left elementary replacement, including its chain map, quasi-isomorphism,
dimension change, and unchanged terms. Cover witnesses are used only in this Prop proof. -/
theorem exists_elementary
    {d : A → WithTop ℕ}
    [ObjectProperty.HasEpiCover (CategoryTheory.CohomologicalDimension.zeroLocus d)]
    (h_biprod : ∀ X Y : A, d (X ⊞ Y) ≤ max (d X) (d Y))
    (h_kernel : ∀ {S : ShortComplex A}, S.ShortExact →
      d S.X₁ ≤ max (d S.X₃ - 1) (d S.X₂))
    (K : CochainComplex A ℤ) (n : ℤ) :
    ∃ (L : CochainComplex A ℤ) (α : L ⟶ K), QuasiIso α ∧
      d (L.X n) = 0 ∧
      d (L.X (n - 1)) ≤ max (d (K.X n) - 1) (d (K.X (n - 1))) ∧
      ∀ i : ℤ, i ≠ n - 1 → i ≠ n → IsIso (α.f i) := by
  obtain ⟨P, hP, π, hπ⟩ := ObjectProperty.HasEpiCover.exists_epi
    (P := CategoryTheory.CohomologicalDimension.zeroLocus d) (K.X n)
  letI := hπ
  have hd := elementary_dimension_step h_biprod h_kernel K n π hP
  exact ⟨elementary K n π, elementaryTo K n π, elementaryTo_quasiIso K n π,
    hd.1, hd.2, elementaryTo_isIso_f K n π⟩


/-- The elementary dimension estimates specialized to the existing homological-dimension
interface. No additional cover or dimension-function structure is introduced. -/
theorem elementary_dimension_step_of_isHomologicalFunction
    {d : A → WithTop ℕ} [CategoryTheory.CohomologicalDimension.IsHomologicalFunction d]
    (K : CochainComplex A ℤ) (n : ℤ) {P : A} (π : P ⟶ K.X n)
    [Epi π] (hP : d P = 0) :
    d ((elementary K n π).X n) = 0 ∧
      d ((elementary K n π).X (n - 1)) ≤ max (d (K.X n) - 1) (d (K.X (n - 1))) :=
  elementary_dimension_step
    (CategoryTheory.CohomologicalDimension.IsHomologicalFunction.biprod_le_max (d := d))
    (fun hS => CategoryTheory.CohomologicalDimension.IsHomologicalFunction.shortExact_left_le_max
      (d := d) hS) K n π hP

/-- Enough zero-dimensional covers in the existing interface supply an elementary replacement.
The witness is eliminated in Prop rather than selected to define a complex. -/
theorem exists_elementary_of_isHomologicalFunction
    {d : A → WithTop ℕ} [CategoryTheory.CohomologicalDimension.IsHomologicalFunction d]
    (K : CochainComplex A ℤ) (n : ℤ) :
    ∃ (L : CochainComplex A ℤ) (α : L ⟶ K), QuasiIso α ∧
      d (L.X n) = 0 ∧
      d (L.X (n - 1)) ≤ max (d (K.X n) - 1) (d (K.X (n - 1))) ∧
      ∀ i : ℤ, i ≠ n - 1 → i ≠ n → IsIso (α.f i) :=
  exists_elementary
    (CategoryTheory.CohomologicalDimension.IsHomologicalFunction.biprod_le_max (d := d))
    (fun hS => CategoryTheory.CohomologicalDimension.IsHomologicalFunction.shortExact_left_le_max
      (d := d) hS) K n

section Stabilization

universe vJ uJ

variable {J : Type uJ} [Category.{vJ} J] [IsCofiltered J]
    (F : J ⥤ CochainComplex A ℤ)
    (h : ∀ q : ℤ, ∃ j : J,
      (F ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q).IsEventuallyConstantTo j)

include h

/-- A specified degreewise eventually constant system has a limit in every degree. -/
theorem hasLimitEval (q : ℤ) :
    HasLimit (F ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q) := by
  obtain ⟨j, hj⟩ := h q
  exact hj.hasLimit

/-- The stable complex and its coherent comparison maps, formed from the
canonical degreewise limits. Only the supplied, proved stabilization is used. -/
noncomputable def stableCone : Cone F := by
  letI (q : ℤ) := hasLimitEval F h q
  exact HomologicalComplex.coneOfHasLimitEval F

/-- The construction is independent of the proof of stabilization. -/
theorem stableCone_eq
    (h' : ∀ q : ℤ, ∃ j : J,
      (F ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q).IsEventuallyConstantTo j) :
    stableCone F h = stableCone F h' := rfl

/-- The degreewise limit construction is a limit in the category of complexes. -/
noncomputable def stableConeIsLimit : IsLimit (stableCone F h) := by
  letI (q : ℤ) := hasLimitEval F h q
  exact HomologicalComplex.isLimitConeOfHasLimitEval F

/-- The complex obtained by stabilizing a specified system. -/
noncomputable abbrev stableComplex : CochainComplex A ℤ := (stableCone F h).pt

/-- Its canonical chain map to a stage of the specified system. -/
noncomputable abbrev stableπ (j : J) : stableComplex F h ⟶ F.obj j :=
  (stableCone F h).π.app j

/-- The comparison maps agree with every transition of the system. -/
@[reassoc]
theorem stableπ_transition {i j : J} (f : i ⟶ j) :
    stableπ F h i ≫ F.map f = stableπ F h j :=
  (stableCone F h).w f

/-- Compatibility of the stabilized differential with each stage differential. -/
@[reassoc]
theorem stableπ_d (j : J) (p q : ℤ) :
    (stableComplex F h).d p q ≫ (stableπ F h j).f q =
      (stableπ F h j).f p ≫ (F.obj j).d p q :=
  ((stableπ F h j).comm p q).symm

/-- Once a degree has stabilized, the canonical comparison in that degree is invertible. -/
theorem stableπ_isIso_f (q : ℤ) (j : J)
    (hj : (F ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q).IsEventuallyConstantTo j) :
    IsIso ((stableπ F h j).f q) := by
  letI (q : ℤ) := hasLimitEval F h q
  exact HomologicalComplex.isIso_π_f_of_isLimit_of_isEventuallyConstantTo F
    (stableConeIsLimit F h) q j hj

/-- A degreewise stable system of quasi-isomorphisms has quasi-isomorphic
projections to all its stages. Three neighboring stable degrees suffice. -/
theorem stableπ_quasiIso
    (hm : ∀ ⦃i j : J⦄ (f : i ⟶ j), QuasiIso (F.map f)) (j : J) :
    QuasiIso (stableπ F h j) := by
  letI (q : ℤ) := hasLimitEval F h q
  rw [quasiIso_iff]
  intro q
  obtain ⟨j₀, h₀⟩ := h (q - 1)
  obtain ⟨j₁, h₁⟩ := h q
  obtain ⟨j₂, h₂⟩ := h (q + 1)
  let k := IsCofiltered.min (IsCofiltered.min j₀ j₁) (IsCofiltered.min j₂ j)
  let a₀ : k ⟶ j₀ := IsCofiltered.minToLeft _ _ ≫ IsCofiltered.minToLeft _ _
  let a₁ : k ⟶ j₁ := IsCofiltered.minToLeft _ _ ≫ IsCofiltered.minToRight _ _
  let a₂ : k ⟶ j₂ := IsCofiltered.minToRight _ _ ≫ IsCofiltered.minToLeft _ _
  let a : k ⟶ j := IsCofiltered.minToRight _ _ ≫ IsCofiltered.minToRight _ _
  have hk : QuasiIsoAt (stableπ F h k) q :=
    HomologicalComplex.quasiIsoAt_π_of_isLimit_of_isEventuallyConstantTo F
      (stableConeIsLimit F h) (q - 1) q (q + 1) (by simp) (by simp) k
      (h₀.precomp a₀) (h₁.precomp a₁) (h₂.precomp a₂)
  have ha := (hm a).quasiIsoAt q
  rw [← stableπ_transition F h a]
  infer_instance


/-- An isomorphism-invariant property of the stable terms can be checked at
an independently chosen stable stage in each degree. -/
theorem stable_termsIn (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
    (ht : ∀ q : ℤ, ∃ j : J,
      (F ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q).IsEventuallyConstantTo j ∧
        P ((F.obj j).X q)) :
    CochainComplex.termsIn P (stableComplex F h) := by
  intro q
  obtain ⟨j, hj, hP⟩ := ht q
  have hi := stableπ_isIso_f F h q j hj
  exact P.prop_of_iso (asIso ((stableπ F h j).f q)).symm hP

/-- A specified stable diagram of quasi-isomorphisms supplies a termwise model
of any stage, with its comparison given by the canonical limit projection. -/
theorem exists_stable_quasiIsoFrom (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
    (hm : ∀ ⦃i j : J⦄ (f : i ⟶ j), QuasiIso (F.map f))
    (ht : ∀ q : ℤ, ∃ j : J,
      (F ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q).IsEventuallyConstantTo j ∧
        P ((F.obj j).X q)) (j : J) :
    ∃ (L : CochainComplex.TermsIn ℤ P) (α : L.obj ⟶ F.obj j), QuasiIso α := by
  exact ⟨⟨stableComplex F h, stable_termsIn F h P ht⟩,
    stableπ F h j, stableπ_quasiIso F h hm j⟩


end Stabilization

/-! Actual cover maps are inputs to the construction. Round `s` scans
`s, s - 1, …, -s`, skipping terms already of dimension zero. -/
namespace ForwardSystem

variable (d : A → WithTop ℕ) (cover : A → A) (π : ∀ X, cover X ⟶ X)

/-- A left replacement that leaves a zero-dimensional term alone. -/
noncomputable def step (K : CochainComplex A ℤ) (n : ℤ) : CochainComplex A ℤ := by
  classical
  exact if d (K.X n) = 0 then K else elementary K n (π (K.X n))

/-- The actual comparison, including the identity in the skipped case. -/
noncomputable def stepTo (K : CochainComplex A ℤ) (n : ℤ) :
    step d cover π K n ⟶ K := by
  classical
  exact if h : d (K.X n) = 0 then
    (by simpa [step, h] using 𝟙 K) else
    (by simpa [step, h] using elementaryTo K n (π (K.X n)))

/-- A finite descending scan and its composite comparison. -/
noncomputable def sweep : (K : CochainComplex A ℤ) → ℤ → ℕ →
    Σ L : CochainComplex A ℤ, L ⟶ K
  | K, _, 0 => ⟨K, 𝟙 K⟩
  | K, n, l + 1 =>
    let S := sweep (step d cover π K n) (n - 1) l
    ⟨S.1, S.2 ≫ stepTo d cover π K n⟩

/-- The successive finite scans, starting with the given complex. -/
noncomputable def stage (K : CochainComplex A ℤ) : ℕ → CochainComplex A ℤ
  | 0 => K
  | s + 1 => (sweep d cover π (stage K s) (s : ℤ) (2 * s + 1)).1

/-- Transition from the next scan back to the previous one. -/
noncomputable def transition (K : CochainComplex A ℤ) (s : ℕ) :
    stage d cover π K (s + 1) ⟶ stage d cover π K s :=
  (sweep d cover π (stage d cover π K s) (s : ℤ) (2 * s + 1)).2

/-- The compatible inverse system of elementary left replacements. -/
noncomputable def diagram (K : CochainComplex A ℤ) : ℕᵒᵖ ⥤ CochainComplex A ℤ :=
  Functor.ofOpSequence (transition d cover π K)

@[simp]
theorem diagram_succ (K : CochainComplex A ℤ) (s : ℕ) :
    (diagram d cover π K).map (homOfLE (Nat.le_succ s)).op =
      transition d cover π K s :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

variable {d cover π}
variable [CategoryTheory.CohomologicalDimension.IsHomologicalFunction d]
    (hπ : ∀ X, Epi (π X)) (hcover : ∀ X, d (cover X) = 0)

include hcover in
private theorem dimension_iso {X Y : A} (e : X ≅ Y) : d X = d Y :=
  dimension_eq_of_iso_of_zero
    (fun hS => CategoryTheory.CohomologicalDimension.IsHomologicalFunction.shortExact_left_le_max
      (d := d) hS) (hcover X) e

omit [CategoryTheory.CohomologicalDimension.IsHomologicalFunction d] in
include hπ in
theorem step_quasiIso (K : CochainComplex A ℤ) (n : ℤ) :
    QuasiIso (stepTo d cover π K n) := by
  classical
  by_cases hn : d (K.X n) = 0
  · simp only [step, hn, stepTo, ↓reduceDIte, eq_mpr_eq_cast, ↓reduceIte,
      congrArg_cast_hom_left, Category.comp_id]
    infer_instance
  · letI := hπ (K.X n)
    haveI := elementaryTo_quasiIso K n (π (K.X n))
    simp only [step, hn, stepTo, ↓reduceDIte, eq_mpr_eq_cast, ↓reduceIte,
      congrArg_cast_hom_left]
    infer_instance

include hπ hcover in
theorem step_zero (K : CochainComplex A ℤ) (n : ℤ) :
    d ((step d cover π K n).X n) = 0 := by
  classical
  by_cases hn : d (K.X n) = 0
  · simpa [step, hn] using hn
  · letI := hπ (K.X n)
    simpa [step, hn] using
      (elementary_dimension_step_of_isHomologicalFunction K n (π (K.X n))
        (hcover (K.X n))).1

include hπ hcover in
theorem step_adjacent_le (K : CochainComplex A ℤ) (n : ℤ) :
    d ((step d cover π K n).X (n - 1)) ≤
      max (d (K.X n) - 1) (d (K.X (n - 1))) := by
  classical
  by_cases hn : d (K.X n) = 0
  · simp [step, hn]
  · letI := hπ (K.X n)
    simpa [step, hn] using
      (elementary_dimension_step_of_isHomologicalFunction K n (π (K.X n))
        (hcover (K.X n))).2

omit [CategoryTheory.CohomologicalDimension.IsHomologicalFunction d] in
theorem step_isIso_f (K : CochainComplex A ℤ) (n q : ℤ)
    (h₀ : q ≠ n - 1) (h₁ : q ≠ n) :
    IsIso ((stepTo d cover π K n).f q) := by
  classical
  by_cases hn : d (K.X n) = 0
  · simp only [step, hn, stepTo, ↓reduceDIte, eq_mpr_eq_cast, ↓reduceIte,
      congrArg_cast_hom_left, Category.comp_id, HomologicalComplex.eqToHom_f]
    infer_instance
  · haveI := elementaryTo_isIso_f K n (π (K.X n)) q h₀ h₁
    simp only [step, hn, stepTo, ↓reduceDIte, eq_mpr_eq_cast, ↓reduceIte,
      congrArg_cast_hom_left, HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f,
      isIso_comp_left_iff, MorphismProperty.isomorphisms.iff]
    infer_instance

omit [CategoryTheory.CohomologicalDimension.IsHomologicalFunction d] in
include hπ in
theorem sweep_quasiIso (K : CochainComplex A ℤ) (n : ℤ) (l : ℕ) :
    QuasiIso (sweep d cover π K n l).2 := by
  induction l generalizing K n with
  | zero => exact inferInstanceAs (QuasiIso (𝟙 K))
  | succ l ih =>
    haveI := ih (step d cover π K n) (n - 1)
    haveI := step_quasiIso (d := d) hπ K n
    change QuasiIso ((sweep d cover π (step d cover π K n) (n - 1) l).2 ≫
      stepTo d cover π K n)
    infer_instance

omit [CategoryTheory.CohomologicalDimension.IsHomologicalFunction d] in
theorem sweep_above_isIso (K : CochainComplex A ℤ) (n : ℤ) (l : ℕ)
    (q : ℤ) (hq : n < q) : IsIso ((sweep d cover π K n l).2.f q) := by
  induction l generalizing K n with
  | zero => exact inferInstanceAs (IsIso (𝟙 (K.X q)))
  | succ l ih =>
    haveI := ih (step d cover π K n) (n - 1) (by omega)
    haveI := step_isIso_f (d := d) (cover := cover) (π := π) K n q (by omega) (by omega)
    change IsIso ((sweep d cover π (step d cover π K n) (n - 1) l).2.f q ≫
      (stepTo d cover π K n).f q)
    infer_instance

include hπ hcover in
/-- Every term visited by a completed descending scan has dimension zero. -/
theorem sweep_zero (K : CochainComplex A ℤ) (n : ℤ) (l : ℕ)
    (q : ℤ) (hlo : n - l < q) (hhi : q ≤ n) :
    d ((sweep d cover π K n l).1.X q) = 0 := by
  induction l generalizing K n with
  | zero => omega
  | succ l ih =>
    change d ((sweep d cover π (step d cover π K n) (n - 1) l).1.X q) = 0
    by_cases hq : q = n
    · subst q
      haveI := sweep_above_isIso (d := d) (cover := cover) (π := π)
        (step d cover π K n) (n - 1) l n (by omega)
      rw [dimension_iso hcover
        (asIso ((sweep d cover π (step d cover π K n) (n - 1) l).2.f n))]
      exact step_zero hπ hcover K n
    · exact ih _ _ (by omega) (by omega)

include hπ hcover in
/-- A numerical barrier preventing dimensions above `q` from propagating to `q`.
Both degrees that could change `q`, namely `q` and `q + 1`, are zero. -/
def Safe (K : CochainComplex A ℤ) (q : ℤ) : Prop :=
  ∀ i : ℤ, q ≤ i → d (K.X i) ≤ ((i - q - 1).toNat : WithTop ℕ)

include hπ hcover in
theorem step_safe {K : CochainComplex A ℤ} {q : ℤ} (hK : Safe (d := d) K q)
    (n : ℤ) : Safe (d := d) (step d cover π K n) q := by
  intro i hi
  by_cases h₁ : i = n
  · subst i
    rw [step_zero hπ hcover]
    exact zero_le
  · by_cases h₀ : i = n - 1
    · subst i
      apply (step_adjacent_le hπ hcover K n).trans
      apply max_le _ (hK _ hi)
      apply (tsub_le_tsub_right (hK n (by omega)) 1).trans
      change (WithTop.some (n - q - 1).toNat - WithTop.some (1 : ℕ) : WithTop ℕ) ≤
        WithTop.some (n - 1 - q - 1).toNat
      rw [← WithTop.coe_sub]
      exact WithTop.coe_le_coe.mpr (show (n - q - 1).toNat - 1 ≤
        (n - 1 - q - 1).toNat from by omega)
    · haveI := step_isIso_f (d := d) (cover := cover) (π := π) K n i h₀ h₁
      rw [dimension_iso hcover (asIso ((stepTo d cover π K n).f i))]
      exact hK i hi

omit [CategoryTheory.CohomologicalDimension.IsHomologicalFunction d] in
theorem step_safe_isIso {K : CochainComplex A ℤ} {q : ℤ}
    (hK : Safe (d := d) K q) (n : ℤ) : IsIso ((stepTo d cover π K n).f q) := by
  classical
  by_cases hn : d (K.X n) = 0
  · simp only [step, hn, stepTo, ↓reduceDIte, eq_mpr_eq_cast, ↓reduceIte,
      congrArg_cast_hom_left, Category.comp_id, HomologicalComplex.eqToHom_f]
    infer_instance
  · apply step_isIso_f
    · intro hq
      have h := hK n (by omega)
      have hz : (n - q - 1).toNat = 0 := by omega
      exact hn (le_antisymm (by simpa [hz] using h) zero_le)
    · intro hq
      have h := hK n (by omega)
      have hz : (n - q - 1).toNat = 0 := by omega
      exact hn (le_antisymm (by simpa [hz] using h) zero_le)

include hπ hcover in
theorem sweep_safe {K : CochainComplex A ℤ} {q : ℤ} (hK : Safe (d := d) K q)
    (n : ℤ) (l : ℕ) : Safe (d := d) (sweep d cover π K n l).1 q := by
  induction l generalizing K n with
  | zero => exact hK
  | succ l ih => exact ih (step_safe hπ hcover hK n) (n - 1)

include hπ hcover in
theorem sweep_safe_isIso {K : CochainComplex A ℤ} {q : ℤ} (hK : Safe (d := d) K q)
    (n : ℤ) (l : ℕ) : IsIso ((sweep d cover π K n l).2.f q) := by
  induction l generalizing K n with
  | zero => exact inferInstanceAs (IsIso (𝟙 (K.X q)))
  | succ l ih =>
    haveI := ih (step_safe hπ hcover hK n) (n - 1)
    haveI := step_safe_isIso (d := d) (cover := cover) (π := π) hK n
    change IsIso ((sweep d cover π (step d cover π K n) (n - 1) l).2.f q ≫
      (stepTo d cover π K n).f q)
    infer_instance

include hcover in
theorem stage_dimension_above (K : CochainComplex A ℤ) (s : ℕ) (i : ℤ)
    (hi : (s : ℤ) ≤ i) : d ((stage d cover π K s).X i) = d (K.X i) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    haveI := sweep_above_isIso (d := d) (cover := cover) (π := π)
      (stage d cover π K s) s (2 * s + 1) i (by omega)
    change d ((sweep d cover π (stage d cover π K s) s (2 * s + 1)).1.X i) = _
    rw [dimension_iso hcover
      (asIso ((sweep d cover π (stage d cover π K s) s (2 * s + 1)).2.f i))]
    exact ih (by omega)

include hπ hcover in
/-- Convergence produces a safe stage in every degree. -/
theorem exists_safe_stage (K : CochainComplex A ℤ)
    (hK : ShiftedDimension.TendstoPosInf K d) (q : ℤ) :
    ∃ s : ℕ, Safe (d := d) (stage d cover π K s) q ∧
      d ((stage d cover π K s).X q) = 0 := by
  obtain ⟨n₀, hn₀⟩ := hK (q + 1)
  let R : ℕ := (max n₀ (-q)).toNat
  have hR₀ : n₀ ≤ (R : ℤ) := by dsimp [R]; omega
  have hRq : -(R : ℤ) ≤ q := by dsimp [R]; omega
  have hs : Safe (d := d) (stage d cover π K (R + 1)) q := by
    intro i hi
    by_cases hhi : i ≤ (R : ℤ)
    · have hz := sweep_zero hπ hcover (stage d cover π K R) (R : ℤ)
        (2 * R + 1) i (by omega) hhi
      change d ((sweep d cover π (stage d cover π K R) R (2 * R + 1)).1.X i) ≤ _
      rw [hz]
      exact zero_le
    · rw [stage_dimension_above hcover K (R + 1) i (by omega)]
      obtain ⟨m, hm, hmi⟩ := hn₀ i (by omega)
      rw [hm]
      exact WithTop.coe_le_coe.mpr (show m ≤ (i - q - 1).toNat from by omega)
  exact ⟨R + 1, hs, le_antisymm (by simpa using hs q le_rfl) zero_le⟩

include hπ hcover in
theorem stage_safe_of_le (K : CochainComplex A ℤ) {q : ℤ} {s : ℕ}
    (hs : Safe (d := d) (stage d cover π K s) q) {t : ℕ} (hst : s ≤ t) :
    Safe (d := d) (stage d cover π K t) q := by
  induction t, hst using Nat.le_induction with
  | base => exact hs
  | succ t ht ih => exact sweep_safe hπ hcover ih t (2 * t + 1)

omit [CategoryTheory.CohomologicalDimension.IsHomologicalFunction d] in
include hπ in
theorem diagram_quasiIso (K : CochainComplex A ℤ) {i j : ℕᵒᵖ} (f : i ⟶ j) :
    QuasiIso ((diagram d cover π K).map f) := by
  have aux (s t : ℕ) (hst : s ≤ t) :
      QuasiIso ((diagram d cover π K).map (homOfLE hst).op) := by
    induction t, hst using Nat.le_induction with
    | base =>
      simpa using (inferInstance : QuasiIso (𝟙 ((diagram d cover π K).obj (Opposite.op s))))
    | succ t ht ih =>
      rw [← homOfLE_comp ht (Nat.le_succ t), op_comp, Functor.map_comp]
      haveI := ih
      haveI : QuasiIso ((diagram d cover π K).map (homOfLE (Nat.le_succ t)).op) := by
        rw [diagram_succ]
        exact sweep_quasiIso (d := d) hπ _ _ _
      infer_instance
  have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
  rw [hf]
  exact aux _ _ _

include hπ hcover in
theorem diagram_safe_isEventuallyConstant (K : CochainComplex A ℤ) {q : ℤ} {s : ℕ}
    (hs : Safe (d := d) (stage d cover π K s) q) :
    (diagram d cover π K ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q).IsEventuallyConstantTo (Opposite.op s) := by
  have aux (t : ℕ) (hst : s ≤ t) :
      IsIso (((diagram d cover π K).map (homOfLE hst).op).f q) := by
    induction t, hst using Nat.le_induction with
    | base =>
      simpa using (inferInstance :
        IsIso (𝟙 (((diagram d cover π K).obj (Opposite.op s)).X q)))
    | succ t ht ih =>
      rw [← homOfLE_comp ht (Nat.le_succ t), op_comp, Functor.map_comp,
        HomologicalComplex.comp_f]
      haveI := ih
      haveI : IsIso (((diagram d cover π K).map (homOfLE (Nat.le_succ t)).op).f q) := by
        rw [diagram_succ]
        exact sweep_safe_isIso hπ hcover (stage_safe_of_le hπ hcover K hs ht) _ _
      infer_instance
  intro i f
  have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
  change IsIso (((diagram d cover π K).map f).f q)
  rw [hf]
  exact aux _ _

include hπ hcover in
/-- Each degree of the explicit system stabilizes at a zero-dimensional term. -/
theorem diagram_stabilizes (K : CochainComplex A ℤ)
    (hK : ShiftedDimension.TendstoPosInf K d) (q : ℤ) :
    ∃ j : ℕᵒᵖ,
      (diagram d cover π K ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q).IsEventuallyConstantTo j ∧
        d (((diagram d cover π K).obj j).X q) = 0 := by
  obtain ⟨s, hs, hz⟩ := exists_safe_stage hπ hcover K hK q
  exact ⟨Opposite.op s, diagram_safe_isEventuallyConstant hπ hcover K hs, hz⟩

include hπ hcover in
/-- The proved degreewise stabilization consumed by the limit construction. -/
theorem diagram_eventuallyConstant (K : CochainComplex A ℤ)
    (hK : ShiftedDimension.TendstoPosInf K d) :
    ∀ q : ℤ, ∃ j : ℕᵒᵖ,
      (diagram d cover π K ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) q).IsEventuallyConstantTo j := by
  intro q
  obtain ⟨j, hj, _⟩ := diagram_stabilizes hπ hcover K hK q
  exact ⟨j, hj⟩

/-- The stable complex of the explicitly constructed system. -/
noncomputable def replacement (K : CochainComplex A ℤ)
    (hK : ShiftedDimension.TendstoPosInf K d) : CochainComplex A ℤ :=
  stableComplex (diagram d cover π K) (diagram_eventuallyConstant hπ hcover K hK)

/-- The comparison with `K` is the canonical projection to stage zero. -/
noncomputable def replacementTo (K : CochainComplex A ℤ)
    (hK : ShiftedDimension.TendstoPosInf K d) : replacement hπ hcover K hK ⟶ K :=
  stableπ (diagram d cover π K) (diagram_eventuallyConstant hπ hcover K hK) (Opposite.op 0)

include hπ hcover in
theorem replacementTo_quasiIso (K : CochainComplex A ℤ)
    (hK : ShiftedDimension.TendstoPosInf K d) :
    QuasiIso (replacementTo hπ hcover K hK) :=
  stableπ_quasiIso (diagram d cover π K) (diagram_eventuallyConstant hπ hcover K hK)
    (fun {_ _} f => diagram_quasiIso (d := d) hπ K f) (Opposite.op 0)

include hπ hcover in
/-- Every term of the stable replacement has dimension zero. -/
theorem replacement_zero (K : CochainComplex A ℤ)
    (hK : ShiftedDimension.TendstoPosInf K d) (q : ℤ) :
    d ((replacement hπ hcover K hK).X q) = 0 := by
  obtain ⟨j, hj, hz⟩ := diagram_stabilizes hπ hcover K hK q
  haveI := stableπ_isIso_f (diagram d cover π K)
    (diagram_eventuallyConstant hπ hcover K hK) q j hj
  exact (dimension_iso hcover (asIso ((stableπ (diagram d cover π K)
    (diagram_eventuallyConstant hπ hcover K hK) j).f q))).trans hz

end ForwardSystem

end CochainComplex.LeftReplacement

namespace CochainComplex.ShiftedDimension.TendstoPosInf

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The epi/kernel dual of Stacks 07K6: a forward-convergent complex is the
target of a quasi-isomorphism from a termwise zero-dimensional complex.
Cover witnesses are eliminated only in this existence proof; the reusable
data construction `LeftReplacement.ForwardSystem.replacement` takes actual
cover maps as inputs. -/
theorem existsQuasiIsoFrom {d : A → WithTop ℕ}
    [CategoryTheory.CohomologicalDimension.IsHomologicalFunction d]
    {K : CochainComplex A ℤ} (hK : TendstoPosInf K d) :
    ∃ (L : CochainComplex A ℤ) (α : L ⟶ K),
      QuasiIso α ∧ ∀ q : ℤ, d (L.X q) = 0 := by
  classical
  have hc := ObjectProperty.HasEpiCover.exists_epi
    (P := CategoryTheory.CohomologicalDimension.zeroLocus d)
  choose cover hcover π hπ using hc
  exact ⟨LeftReplacement.ForwardSystem.replacement hπ hcover K hK,
    LeftReplacement.ForwardSystem.replacementTo hπ hcover K hK,
    LeftReplacement.ForwardSystem.replacementTo_quasiIso hπ hcover K hK,
    LeftReplacement.ForwardSystem.replacement_zero hπ hcover K hK⟩

end CochainComplex.ShiftedDimension.TendstoPosInf
