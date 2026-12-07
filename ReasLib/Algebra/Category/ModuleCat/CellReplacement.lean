module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Algebra.Category.ModuleCat.Graded.Colimits
import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.Monoidal
import ReasLib.Algebra.Homology.CochainComplex.KFlat.QuasiIso
import ReasLib.Algebra.Homology.CochainComplex.KFlat.Colimit
import ReasLib.Algebra.Homology.CochainComplex.KFlat.ShortExact
import ReasLib.Algebra.Homology.CochainComplex.KFlat.Isomorphism
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# A displayed cell replacement of an unbounded complex of modules

Given a map of complexes `φ : F ⟶ K`, attach in degree `n` the free module on the pairs `(x, y)`
with `x ∈ K^n`, `y ∈ F^{n+1}`, `dx = φ(y)` and `dy = 0`. The new differential sends the
generator to `y` and the new augmentation sends it to `x`. Starting from zero and taking the
sequential colimit gives an explicit semi-free complex with its specified augmentation to the
original (arbitrary, unbounded) input. No complex, map or generator is selected from a
resolution-existence theorem.

The free modules have coefficients `Shrink.{v} R`, so the construction lives in
`ModuleCat.{v} R` whenever `R` is `v`-small; this holds automatically when `v` is at least the
universe of `R`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ComplexShape
open scoped ZeroObject

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe v u

namespace ModuleCat.CellReplacement

variable {R : Type u} [Ring R] [Small.{v} R]

/-- Unbounded cochain complexes of `R`-modules. -/
abbrev Complex (R : Type u) [Ring R] := CochainComplex (ModuleCat.{v} R) ℤ

variable {F K : Complex.{v} R} (φ : F ⟶ K)

/-- The literal attaching data: a target element together with a source cycle bounding it. -/
structure Cell (n : ℤ) : Type v where
  /-- The coordinate sent to the original target by the augmentation. -/
  x : K.X n
  /-- The coordinate hit by the differential of the new generator. -/
  y : F.X (n + 1)
  dx : (K.d n (n + 1)).hom x = (φ.f (n + 1)).hom y
  dy : (F.d (n + 1) ((n + 1) + 1)).hom y = 0

/-- The free `R`-module on the cells, with `v`-small coefficients. -/
def freeCells (n : ℤ) : ModuleCat.{v} R := ModuleCat.of R (Cell φ n →₀ Shrink.{v} R)

/-- The standard basis of the free module on the cells. -/
def cellBasis (n : ℤ) : Module.Basis (Cell φ n) R (freeCells φ n) :=
  ⟨Finsupp.mapRange.linearEquiv (Shrink.linearEquiv R R)⟩

/-- Send each free generator to its target coordinate `x`. -/
def evaluateX (n : ℤ) : freeCells φ n ⟶ K.X n :=
  ModuleCat.ofHom ((cellBasis φ n).constr ℕ fun c => c.x)

/-- Send each free generator to its boundary coordinate `y`. -/
def evaluateY (n : ℤ) : freeCells φ n ⟶ F.X (n + 1) :=
  ModuleCat.ofHom ((cellBasis φ n).constr ℕ fun c => c.y)

/-- The term of the attached-cell complex: old term plus the new free generators. -/
def nextTerm (n : ℤ) : ModuleCat.{v} R := F.X n ⊞ freeCells φ n

/-- The attached-cell differential: old differential on the first summand, the specified `y`
on the new generators, and no new-component contribution. -/
def nextDifferential (n : ℤ) : nextTerm φ n ⟶ nextTerm φ (n + 1) :=
  biprod.desc (F.d n (n + 1) ≫ biprod.inl) (evaluateY φ n ≫ biprod.inl)

theorem nextDifferential_sq (n : ℤ) :
    nextDifferential φ n ≫ nextDifferential φ (n + 1) = 0 := by
  apply biprod.hom_ext'
  · dsimp only [nextDifferential]
    rw [biprod.inl_desc_assoc, Category.assoc, biprod.inl_desc, ← Category.assoc, F.d_comp_d]
    simp
  · have hy : evaluateY φ n ≫ F.d (n + 1) ((n + 1) + 1) = 0 := by
      apply ModuleCat.hom_ext
      apply (cellBasis φ n).ext
      intro c
      change (F.d (n + 1) ((n + 1) + 1)).hom (((cellBasis φ n).constr ℕ (fun c => c.y)) ((cellBasis φ n) c)) = 0
      rw [Module.Basis.constr_basis]
      exact c.dy
    dsimp only [nextDifferential]
    rw [biprod.inr_desc_assoc, Category.assoc, biprod.inl_desc, ← Category.assoc, hy]
    simp

/-- The complex obtained by attaching all cells of `φ`. -/
def nextComplex : Complex.{v} R :=
  CochainComplex.of (nextTerm φ) (nextDifferential φ) (nextDifferential_sq φ)

/-- The augmentation of the attached-cell complex: `φ` on old terms and `x` on new generators. -/
def nextAugmentation : nextComplex φ ⟶ K where
  f n := biprod.desc (φ.f n) (evaluateX φ n)
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    change biprod.desc (φ.f i) (evaluateX φ i) ≫ K.d i (i + 1) =
      CochainComplex.of.d (nextTerm φ) (nextDifferential φ) i (i + 1) ≫ biprod.desc (φ.f (i + 1)) (evaluateX φ (i + 1))
    rw [CochainComplex.of_d]
    apply biprod.hom_ext'
    · simpa [nextDifferential, Category.assoc, biprod.inl_desc_assoc] using φ.comm i (i + 1)
    · have hx : evaluateX φ i ≫ K.d i (i + 1) = evaluateY φ i ≫ φ.f (i + 1) := by
        apply ModuleCat.hom_ext
        apply (cellBasis φ i).ext
        intro c
        change (K.d i (i + 1)).hom (((cellBasis φ i).constr ℕ (fun c => c.x)) ((cellBasis φ i) c)) = (φ.f (i + 1)).hom (((cellBasis φ i).constr ℕ (fun c => c.y)) ((cellBasis φ i) c))
        simpa only [Module.Basis.constr_basis] using c.dx
      simpa [nextDifferential, Category.assoc, biprod.inr_desc_assoc, biprod.inl_desc_assoc] using hx

/-- The old complex is a subcomplex of the attached-cell complex. -/
def inclusion : F ⟶ nextComplex φ where
  f _ := biprod.inl
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    change biprod.inl ≫ CochainComplex.of.d (nextTerm φ) (nextDifferential φ) i (i + 1) = F.d i (i + 1) ≫ biprod.inl
    simp [nextDifferential]

theorem inclusion_augmentation : inclusion φ ≫ nextAugmentation φ = φ := by
  ext n : 1
  exact biprod.inl_desc (φ.f n) (evaluateX φ n)

/-- The augmentation sends every new generator to its prescribed `x`. -/
theorem augmentation_generator (n : ℤ) (c : Cell φ n) :
    ((biprod.inr : freeCells φ n ⟶ nextTerm φ n) ≫ (nextAugmentation φ).f n).hom
      (cellBasis φ n c) = c.x := by
  change ((biprod.inr ≫ biprod.desc (φ.f n) (evaluateX φ n)).hom) _ = _
  rw [biprod.inr_desc]
  exact (cellBasis φ n).constr_basis ℕ (fun c => c.x) c

/-- The actual new-cell quotient, with its zero differential. -/
def layer : Complex.{v} R :=
  CochainComplex.of (freeCells φ) (fun _ => 0) (by intro n; simp)

/-- Projection to the new cells is a chain map because every new boundary is old. -/
def layerProjection : nextComplex φ ⟶ layer φ where
  f _ := biprod.snd
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    change biprod.snd ≫ CochainComplex.of.d (freeCells φ) (fun _ => 0) i (i + 1) =
      CochainComplex.of.d (nextTerm φ) (nextDifferential φ) i (i + 1) ≫ biprod.snd
    simp only [CochainComplex.of_d, comp_zero]
    apply biprod.hom_ext' <;> simp [nextDifferential, Category.assoc,
      biprod.inl_desc_assoc, biprod.inr_desc_assoc]

/-- The old stage, the attached stage, and the actual free quotient. -/
def layerShortComplex : ShortComplex (Complex.{v} R) :=
  ShortComplex.mk (inclusion φ) (layerProjection φ) (by ext n : 1; exact biprod.inl_snd)

/-- The splitting in degree `n` is the displayed biproduct splitting.
It is a graded splitting; the new-cell section need not be a chain map. -/
def layerSplitting (n : ℤ) :
    ((layerShortComplex φ).map (HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ) n)).Splitting :=
  ShortComplex.Splitting.ofHasBinaryBiproduct (F.X n) (freeCells φ n)

/-- Every cell attachment is a short exact sequence with a specified degreewise splitting. -/
theorem layerShortExact : (layerShortComplex φ).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun n => (layerSplitting φ n).shortExact)

/-- A stage stores its actual complex and its actual map to the original `K`. -/
structure Stage (K : Complex.{v} R) where
  /-- The stage complex. -/
  complex : Complex.{v} R
  /-- The stage augmentation. -/
  augmentation : complex ⟶ K

/-- Attach all cells of the current augmentation. -/
def Stage.next (s : Stage K) : Stage K :=
  ⟨nextComplex s.augmentation, nextAugmentation s.augmentation⟩

/-- The zero seed stage. -/
def seed (K : Complex.{v} R) : Stage K := ⟨0, 0⟩

/-- The recursive attaching tower. -/
def stage (K : Complex.{v} R) : ℕ → Stage K
  | 0 => seed K
  | n + 1 => (stage K n).next

/-- The old-summand inclusion between consecutive stages. -/
def transition (K : Complex.{v} R) (n : ℕ) :
    (stage K n).complex ⟶ (stage K (n + 1)).complex :=
  inclusion (stage K n).augmentation

/-- The sequential attaching diagram. -/
def diagram (K : Complex.{v} R) : ℕ ⥤ Complex.{v} R := Functor.ofSequence (transition K)

/-- The explicit colimit of the displayed attaching tower. -/
def replacement (K : Complex.{v} R) : Complex.{v} R := colimit (diagram K)

/-! ### Explicit graded truncation projections

These maps forget cells attached after a specified stage. They are maps of
modules in each degree, not maps of complexes: a later cell can have an earlier
cell as its boundary.
-/

/-- Projection from a finite stage to stage `a`, extending the transition maps
below `a` and recursively forgetting the new summand above `a`. -/
def stageTruncation (K : Complex.{v} R) (a : ℕ) (i : ℤ) :
    (b : ℕ) → (stage K b).complex.X i ⟶ (stage K a).complex.X i
  | 0 => ((diagram K).map (homOfLE (Nat.zero_le a))).f i
  | b + 1 => if h : b + 1 ≤ a then ((diagram K).map (homOfLE h)).f i
      else (biprod.fst : nextTerm (stage K b).augmentation i ⟶ _) ≫
        stageTruncation K a i b

theorem stageTruncation_of_le (K : Complex.{v} R) (a b : ℕ) (i : ℤ)
    (h : b ≤ a) :
    stageTruncation K a i b = ((diagram K).map (homOfLE h)).f i := by
  cases b with
  | zero => rfl
  | succ b => simp only [stageTruncation, dif_pos h]

theorem stageTruncation_self (K : Complex.{v} R) (a : ℕ) (i : ℤ) :
    stageTruncation K a i a = 𝟙 _ := by
  rw [stageTruncation_of_le K a a i le_rfl]
  simp
  rfl

/-- Compatibility is the old-summand/fst identity above the cutoff. -/
theorem transition_stageTruncation (K : Complex.{v} R) (a b : ℕ) (i : ℤ) :
    (transition K b).f i ≫ stageTruncation K a i (b + 1) =
      stageTruncation K a i b := by
  by_cases h : b + 1 ≤ a
  · rw [stageTruncation_of_le K a (b + 1) i h,
      stageTruncation_of_le K a b i ((Nat.le_succ b).trans h)]
    have hw := (diagram K).map_comp (homOfLE (Nat.le_succ b)) (homOfLE h)
    dsimp only [diagram] at hw
    rw [Functor.ofSequence_map_homOfLE_succ] at hw
    exact (congrArg (fun f => f.f i) hw).symm
  · simp only [stageTruncation, dif_neg h]
    change biprod.inl ≫ (biprod.fst ≫ _) = _
    simp

/-- The compatible, explicitly specified finite-stage projections. -/
def truncationCocone (K : Complex.{v} R) (a : ℕ) (i : ℤ) :
    Cocone (diagram K ⋙ HomologicalComplex.eval (ModuleCat.{v} R) (up ℤ) i) where
  pt := (stage K a).complex.X i
  ι := NatTrans.ofSequence (stageTruncation K a i) (by
    intro b
    change ((Functor.ofSequence (transition K)).map (homOfLE (Nat.le_succ b))).f i ≫
      stageTruncation K a i (b + 1) = stageTruncation K a i b ≫ 𝟙 _
    rw [Functor.ofSequence_map_homOfLE_succ, Category.comp_id]
    exact transition_stageTruncation K a b i)

/-- The graded projection of the actual replacement onto a finite attaching
stage, obtained by the colimit universal property, without choosing representatives. -/
def truncation (K : Complex.{v} R) (a : ℕ) (i : ℤ) :
    (replacement K).X i ⟶ (stage K a).complex.X i :=
  (isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{v} R) (up ℤ) i)
    (colimit.isColimit (diagram K))).desc (truncationCocone K a i)

@[reassoc]
theorem stage_ι_truncation (K : Complex.{v} R) (a b : ℕ) (i : ℤ) :
    (colimit.ι (diagram K) b).f i ≫ truncation K a i = stageTruncation K a i b :=
  (isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{v} R) (up ℤ) i)
    (colimit.isColimit (diagram K))).fac (truncationCocone K a i) b

/-- The specified stage inclusion has the specified degreewise left inverse. -/
@[reassoc]
theorem stage_ι_truncation_self (K : Complex.{v} R) (a : ℕ) (i : ℤ) :
    (colimit.ι (diagram K) a).f i ≫ truncation K a i = 𝟙 _ := by
  rw [stage_ι_truncation, stageTruncation_self]
  rfl

/-- The actual summand of cells attached at step `a`, inside the replacement. -/
def cellInclusion (K : Complex.{v} R) (a : ℕ) (i : ℤ) :
    freeCells (stage K a).augmentation i ⟶ (replacement K).X i :=
  (biprod.inr : _ ⟶ nextTerm (stage K a).augmentation i) ≫
    (colimit.ι (diagram K) (a + 1)).f i

/-- Extract the coordinates of exactly the cells attached at step `a`. -/
def cellCoordinate (K : Complex.{v} R) (a : ℕ) (i : ℤ) :
    (replacement K).X i ⟶ freeCells (stage K a).augmentation i :=
  truncation K (a + 1) i ≫ biprod.snd

@[reassoc]
theorem cellInclusion_coordinate (K : Complex.{v} R) (a : ℕ) (i : ℤ) :
    cellInclusion K a i ≫ cellCoordinate K a i = 𝟙 _ := by
  simp only [cellInclusion, cellCoordinate, Category.assoc,
    stage_ι_truncation_self_assoc, Category.id_comp, biprod.inr_snd]


/-- Cells attached at step `a` have zero coordinate on every stage through `a`. -/
@[reassoc]
theorem stage_ι_cellCoordinate_of_le (K : Complex.{v} R) (a b : ℕ) (i : ℤ)
    (h : b ≤ a) :
    (colimit.ι (diagram K) b).f i ≫ cellCoordinate K a i = 0 := by
  dsimp only [cellCoordinate]
  rw [← Category.assoc, stage_ι_truncation,
    stageTruncation_of_le K (a + 1) b i (h.trans (Nat.le_succ a))]
  have hw := (diagram K).map_comp (homOfLE h) (homOfLE (Nat.le_succ a))
  dsimp only [diagram] at hw
  rw [Functor.ofSequence_map_homOfLE_succ] at hw
  rw [show ((diagram K).map (homOfLE (h.trans (Nat.le_succ a)))).f i =
      ((diagram K).map (homOfLE h)).f i ≫ (transition K a).f i from
        congrArg (fun f => f.f i) hw]
  rw [Category.assoc]
  change _ ≫ (biprod.inl ≫ biprod.snd) = 0
  simp

/-- Distinct attaching steps give orthogonal, explicitly extracted cell summands. -/
@[reassoc]
theorem cellInclusion_coordinate_of_ne (K : Complex.{v} R) (a b : ℕ) (i : ℤ)
    (h : b ≠ a) : cellInclusion K b i ≫ cellCoordinate K a i = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · dsimp only [cellInclusion]
    rw [Category.assoc, stage_ι_cellCoordinate_of_le K a (b + 1) i h]
    simp
  · dsimp only [cellInclusion, cellCoordinate]
    rw [Category.assoc, ← Category.assoc ((colimit.ι (diagram K) (b + 1)).f i),
      stage_ι_truncation]
    rw [stageTruncation, dif_neg (show ¬ b + 1 ≤ a + 1 by omega)]
    simp [← Category.assoc]

/-- The finite-stage inclusion is the sum of its earlier cell projections.
The target is the replacement, so all summands have a common codomain. -/
theorem stage_ι_eq_sum_cells (K : Complex.{v} R) (n : ℕ) (i : ℤ) :
    (colimit.ι (diagram K) n).f i =
      ∑ a ∈ Finset.range n, (colimit.ι (diagram K) n).f i ≫
        cellCoordinate K a i ≫ cellInclusion K a i := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have hz : IsZero (((stage K 0).complex).X i) := by
      change IsZero ((HomologicalComplex.eval (ModuleCat.{v} R) (up ℤ) i).obj
        (0 : Complex.{v} R))
      exact Functor.map_isZero _ (isZero_zero _)
    exact hz.eq_of_src _ _
  | succ n ih =>
    have hw : (transition K n).f i ≫ (colimit.ι (diagram K) (n + 1)).f i =
        (colimit.ι (diagram K) n).f i := by
      simpa only [diagram, Functor.ofSequence_map_homOfLE_succ,
        HomologicalComplex.comp_f] using
        congrArg (fun f => f.f i) (colimit.w (diagram K) (homOfLE (Nat.le_succ n)))
    rw [Finset.sum_range_succ]
    apply biprod.hom_ext'
    · change (transition K n).f i ≫ _ = (transition K n).f i ≫ _
      simp only [Preadditive.comp_add, Preadditive.comp_sum, ← Category.assoc, hw]
      rw [stage_ι_cellCoordinate_of_le K n n i le_rfl]
      simpa using ih
    · change cellInclusion K n i =
        (biprod.inr : freeCells (stage K n).augmentation i ⟶ _) ≫ _
      simp only [Preadditive.comp_add, Preadditive.comp_sum, ← Category.assoc]
      change cellInclusion K n i =
        (∑ a ∈ Finset.range n, (cellInclusion K n i ≫ cellCoordinate K a i) ≫
          cellInclusion K a i) +
          (cellInclusion K n i ≫ cellCoordinate K n i) ≫ cellInclusion K n i
      rw [cellInclusion_coordinate]
      have hz : (∑ a ∈ Finset.range n,
          (cellInclusion K n i ≫ cellCoordinate K a i) ≫ cellInclusion K a i) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        rw [cellInclusion_coordinate_of_ne K a n i (by
          have := Finset.mem_range.mp ha
          omega)]
        simp
      simp only [Category.assoc] at hz
      simp only [Category.assoc, hz, zero_add, Category.id_comp]

/-- The identity on a finite stage is a finite sum of cell component projections. -/
theorem stage_id_eq_sum_cells (K : Complex.{v} R) (n : ℕ) (i : ℤ) :
    (𝟙 ((stage K n).complex.X i)) =
      ∑ a ∈ Finset.range n, (colimit.ι (diagram K) n).f i ≫
        cellCoordinate K a i ≫ cellInclusion K a i ≫ truncation K n i := by
  have h := congrArg (fun f => f ≫ truncation K n i) (stage_ι_eq_sum_cells K n i)
  simp only [stage_ι_truncation_self, Preadditive.sum_comp, Category.assoc] at h
  convert h using 1 <;> rfl

/-- The stage augmentations form a cocone over the attaching diagram. -/
def augmentationCocone (K : Complex.{v} R) : Cocone (diagram K) where
  pt := K
  ι := NatTrans.ofSequence (fun n => (stage K n).augmentation) (by
    intro n
    exact (congrArg (fun f => f ≫ (stage K (n + 1)).augmentation)
      (Functor.ofSequence_map_homOfLE_succ (transition K) n)).trans
        ((inclusion_augmentation (stage K n).augmentation).trans (Category.comp_id _).symm))

/-- The canonical comparison to the original input, not an arbitrary quasi-isomorphism. -/
def augmentation (K : Complex.{v} R) : replacement K ⟶ K :=
  colimit.desc (diagram K) (augmentationCocone K)

@[reassoc]
theorem stage_augmentation (K : Complex.{v} R) (n : ℕ) :
    colimit.ι (diagram K) n ≫ augmentation K = (stage K n).augmentation :=
  colimit.ι_desc _ _

/-- A compatible pair is filled by its literal generator in the next stage. -/
theorem next_lift (n : ℤ) (x : K.X n) (y : F.X (n + 1))
    (hx : (K.d n (n + 1)) x = (φ.f (n + 1)) y)
    (hy : (F.d (n + 1) (n + 1 + 1)) y = 0) :
    ∃ z : (nextComplex φ).X n,
      ((nextComplex φ).d n (n + 1)) z = (inclusion φ).f (n + 1) y ∧
      (nextAugmentation φ).f n z = x := by
  let c : Cell φ n := ⟨x, y, hx, hy⟩
  refine ⟨(biprod.inr : freeCells φ n ⟶ nextTerm φ n) (cellBasis φ n c), ?_,
    augmentation_generator φ n c⟩
  change (biprod.inr ≫ CochainComplex.of.d (nextTerm φ) (nextDifferential φ) n (n + 1)) _ = _
  rw [CochainComplex.of_d]
  simp only [nextDifferential, biprod.inr_desc]
  change (biprod.inl : F.X (n + 1) ⟶ nextTerm φ (n + 1))
      (((cellBasis φ n).constr ℕ (fun c => c.y)) (cellBasis φ n c)) = _
  rw [Module.Basis.constr_basis]
  rfl

section BaseUniverse

omit [Small.{v} R]

variable (K : Complex.{u} R)

/-- A cycle in the sequential colimit is represented by a cycle at a finite stage.
The relation making its differential zero already holds at a later stage. -/
theorem cycle_rep (n : ℤ) (x : (replacement K).X n)
    (hx : ((replacement K).d n (n + 1)) x = 0) :
    ∃ (m : ℕ) (y : (stage K m).complex.X n),
      ((stage K m).complex.d n (n + 1)) y = 0 ∧
      (colimit.ι (diagram K) m).f n y = x := by
  letI : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} R)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  let E := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ)
  have hcol (i : ℤ) := isColimitOfPreserves (E i) (colimit.isColimit (diagram K))
  obtain ⟨m, y, rfl⟩ := Concrete.isColimit_exists_rep _ (hcol n) x
  have hz : (colimit.ι (diagram K) m).f (n + 1)
      (((stage K m).complex.d n (n + 1)) y) =
      (colimit.ι (diagram K) m).f (n + 1) 0 := by
    rw [map_zero]
    exact (ConcreteCategory.congr_hom
      ((colimit.ι (diagram K) m).comm n (n + 1)) y).symm.trans hx
  obtain ⟨l, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq _ (hcol (n + 1)) _ _ hz
  refine ⟨l, ((diagram K).map f).f n y, ?_, ?_⟩
  · have hc := ConcreteCategory.congr_hom (((diagram K).map f).comm n (n + 1)) y
    exact hc.trans (hfg.trans (map_zero _))
  · exact ConcreteCategory.congr_hom
      (congrArg (fun h => h.f n) (colimit.w (diagram K) f)) y

/-- The colimit augmentation fills every compatible target element and source cycle. -/
theorem augmentation_lift (n : ℤ) (x : K.X n) (y : (replacement K).X (n + 1))
    (hx : (K.d n (n + 1)) x = (augmentation K).f (n + 1) y)
    (hy : ((replacement K).d (n + 1) (n + 1 + 1)) y = 0) :
    ∃ z : (replacement K).X n,
      ((replacement K).d n (n + 1)) z = y ∧ (augmentation K).f n z = x := by
  obtain ⟨m, y, hcycle, rfl⟩ := cycle_rep K (n + 1) y hy
  have hx' : (K.d n (n + 1)) x = (stage K m).augmentation.f (n + 1) y :=
    hx.trans (ConcreteCategory.congr_hom
      (congrArg (fun h => h.f (n + 1)) (stage_augmentation K m)) y)
  obtain ⟨z, hz, ha⟩ := next_lift (stage K m).augmentation n x y hx' hcycle
  let j : nextComplex (stage K m).augmentation ⟶ replacement K :=
    colimit.ι (diagram K) (m + 1)
  have hj : inclusion (stage K m).augmentation ≫ j = colimit.ι (diagram K) m := by
    have hw := colimit.w (diagram K) (homOfLE (Nat.le_succ m))
    change (Functor.ofSequence (transition K)).map (homOfLE (Nat.le_succ m)) ≫ _ = _ at hw
    rw [Functor.ofSequence_map_homOfLE_succ] at hw
    exact hw
  refine ⟨j.f n z, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (j.comm n (n + 1)) z).trans
      ((congrArg (j.f (n + 1)) hz).trans
        (ConcreteCategory.congr_hom (congrArg (fun h => h.f (n + 1)) hj) y))
  · exact (ConcreteCategory.congr_hom
      (congrArg (fun h => h.f n) (stage_augmentation K (m + 1))) z).trans ha

/-- The usual boundary criterion, using the actual module homology quotient. -/
theorem homologyπ_eq_zero_iff (A : Complex.{u} R) (n : ℤ) (z : A.cycles n) :
    A.homologyπ n z = 0 ↔
      ∃ w : A.X ((ComplexShape.up ℤ).prev n),
        A.d ((ComplexShape.up ℤ).prev n) n w = A.iCycles n z := by
  have he := ConcreteCategory.congr_hom (A.homology_π_ι n) z
  simp only [ModuleCat.comp_apply] at he
  constructor
  · intro hz
    apply ((A.sc n).moduleCat_pOpcycles_eq_zero_iff (A.iCycles n z)).mp
    change A.pOpcycles n (A.iCycles n z) = 0
    rw [← he, hz, map_zero]
  · intro hz
    apply (ModuleCat.mono_iff_injective (A.homologyι n)).mp inferInstance
    rw [map_zero, he]
    exact ((A.sc n).moduleCat_pOpcycles_eq_zero_iff (A.iCycles n z)).mpr hz

/-- The same-universe augmentation is a quasi-isomorphism, by its cell lifting property.
This proof does not use the generic-universe augmentation theorem. -/
theorem augmentation_quasiIso_base : QuasiIso (augmentation K) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hker : ∀ z, HomologicalComplex.homologyMap (augmentation K) n z = 0 → z = 0 := by
    intro z hz
    obtain ⟨p, rfl⟩ : ∃ p : ℤ, n = p + 1 := ⟨n - 1, by omega⟩
    have hb (A : Complex.{u} R) (c : A.cycles (p + 1)) :
        A.homologyπ (p + 1) c = 0 ↔
          ∃ w : A.X p, A.d p (p + 1) w = A.iCycles (p + 1) c := by
      have hp : (ComplexShape.up ℤ).prev (p + 1) = p :=
        (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)
      have hP := congrArg (fun i : ℤ =>
        ∃ w : A.X i, A.d i (p + 1) w = A.iCycles (p + 1) c) hp
      exact (homologyπ_eq_zero_iff A (p + 1) c).trans ⟨Eq.mp hP, Eq.mpr hP⟩
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((replacement K).homologyπ (p + 1))).mp inferInstance z
    have hc : K.homologyπ (p + 1)
        (HomologicalComplex.cyclesMap (augmentation K) (p + 1) c) = 0 := by
      exact (ConcreteCategory.congr_hom
        (HomologicalComplex.homologyπ_naturality (augmentation K) (p + 1)) c).symm.trans hz
    obtain ⟨w, hw⟩ := (hb K _).mp hc
    have hw' : K.d p (p + 1) w = (augmentation K).f (p + 1)
        ((replacement K).iCycles (p + 1) c) :=
      hw.trans (ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (augmentation K) (p + 1)) c)
    have hcycle : (replacement K).d (p + 1) (p + 1 + 1)
        ((replacement K).iCycles (p + 1) c) = 0 := by
      exact ConcreteCategory.congr_hom ((replacement K).iCycles_d (p + 1) (p + 1 + 1)) c
    obtain ⟨a, ha, _⟩ := augmentation_lift K p w _ hw' hcycle
    exact (hb (replacement K) c).mpr ⟨a, ha⟩
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    exact hker (x - y) (by simpa only [map_sub, hxy, sub_self])
  · intro z
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance z
    have hc : K.d n (n + 1) (K.iCycles n c) = 0 := by
      change (K.iCycles n ≫ K.d n (n + 1)) c = 0
      simp
    obtain ⟨w, hw, ha⟩ := augmentation_lift K n (K.iCycles n c) 0
      (by simpa using hc) (by simp)
    let cw := (replacement K).cyclesMk w (n + 1) (by simp) (by simpa using hw)
    have hcw : (replacement K).iCycles n cw = w := by
      exact (replacement K).i_cyclesMk _ _ _ _
    have hmap : HomologicalComplex.cyclesMap (augmentation K) n cw = c := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i,
        ConcreteCategory.comp_apply, hcw, ha]
    refine ⟨(replacement K).homologyπ n cw, ?_⟩
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply, hmap]

end BaseUniverse




/-! The same lifting argument is universe-polymorphic once the module category is
small in the chosen universe.  These copies keep the base-universe facade above
available to callers that do not have a `Small` instance. -/

theorem homologyπ_eq_zero_iff_small (A : Complex.{v} R) (n : ℤ) (z : A.cycles n) :
    A.homologyπ n z = 0 ↔
      ∃ w : A.X ((ComplexShape.up ℤ).prev n),
        A.d ((ComplexShape.up ℤ).prev n) n w = A.iCycles n z := by
  have he := ConcreteCategory.congr_hom (A.homology_π_ι n) z
  simp only [ModuleCat.comp_apply] at he
  constructor
  · intro hz
    apply ((A.sc n).moduleCat_pOpcycles_eq_zero_iff (A.iCycles n z)).mp
    change A.pOpcycles n (A.iCycles n z) = 0
    rw [← he, hz, map_zero]
  · intro hz
    apply (ModuleCat.mono_iff_injective (A.homologyι n)).mp inferInstance
    rw [map_zero, he]
    exact ((A.sc n).moduleCat_pOpcycles_eq_zero_iff (A.iCycles n z)).mpr hz

/-- Filtered colimits of modules remain filtered colimits after forgetting the
underlying type, uniformly in the chosen module universe.  The library only
registers the same-universe instance; this named proposition is the universe
transport boundary used by the explicit replacement proof. -/
theorem forget_preservesFilteredColimits_small :
    PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{v} R)) := by
  let e := ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (Shrink.ringEquiv R : Shrink.{v} R ≃+* R)
  letI : PreservesFilteredColimitsOfSize.{0, 0}
      (forget (ModuleCat.{v} (Shrink.{v} R))) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  letI : PreservesFilteredColimitsOfSize.{0, 0}
      (e.functor ⋙ forget (ModuleCat.{v} (Shrink.{v} R))) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  exact inferInstanceAs (PreservesFilteredColimitsOfSize.{0, 0}
    (e.functor ⋙ forget (ModuleCat.{v} (Shrink.{v} R))))

theorem cycle_rep_small (K : Complex.{v} R) (n : ℤ) (x : (replacement K).X n)
    (hx : ((replacement K).d n (n + 1)) x = 0) :
    ∃ (m : ℕ) (y : (stage K m).complex.X n),
      ((stage K m).complex.d n (n + 1)) y = 0 ∧
      (colimit.ι (diagram K) m).f n y = x := by
  letI : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{v} R)) :=
    forget_preservesFilteredColimits_small (R := R)
  let E := HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ)
  have hcol (i : ℤ) := isColimitOfPreserves (E i) (colimit.isColimit (diagram K))
  obtain ⟨m, y, rfl⟩ := Concrete.isColimit_exists_rep _ (hcol n) x
  have hz : (colimit.ι (diagram K) m).f (n + 1)
      (((stage K m).complex.d n (n + 1)) y) = (colimit.ι (diagram K) m).f (n + 1) 0 := by
    rw [map_zero]
    exact (ConcreteCategory.congr_hom
      ((colimit.ι (diagram K) m).comm n (n + 1)) y).symm.trans hx
  obtain ⟨l, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq _ (hcol (n + 1)) _ _ hz
  refine ⟨l, ((diagram K).map f).f n y, ?_, ?_⟩
  · have hc := ConcreteCategory.congr_hom (((diagram K).map f).comm n (n + 1)) y
    exact hc.trans (hfg.trans (map_zero _))
  · exact ConcreteCategory.congr_hom
      (congrArg (fun h => h.f n) (colimit.w (diagram K) f)) y

theorem augmentation_lift_small (K : Complex.{v} R) (n : ℤ) (x : K.X n)
    (y : (replacement K).X (n + 1))
    (hx : (K.d n (n + 1)) x = (augmentation K).f (n + 1) y)
    (hy : ((replacement K).d (n + 1) (n + 1 + 1)) y = 0) :
    ∃ z : (replacement K).X n,
      ((replacement K).d n (n + 1)) z = y ∧ (augmentation K).f n z = x := by
  obtain ⟨m, y, hcycle, rfl⟩ := cycle_rep_small K (n + 1) y hy
  have hx' : (K.d n (n + 1)) x = (stage K m).augmentation.f (n + 1) y :=
    hx.trans (ConcreteCategory.congr_hom
      (congrArg (fun h => h.f (n + 1)) (stage_augmentation K m)) y)
  obtain ⟨z, hz, ha⟩ := next_lift (stage K m).augmentation n x y hx' hcycle
  let j : nextComplex (stage K m).augmentation ⟶ replacement K :=
    colimit.ι (diagram K) (m + 1)
  have hj : inclusion (stage K m).augmentation ≫ j = colimit.ι (diagram K) m := by
    have hw := colimit.w (diagram K) (homOfLE (Nat.le_succ m))
    change (Functor.ofSequence (transition K)).map (homOfLE (Nat.le_succ m)) ≫ _ = _ at hw
    rw [Functor.ofSequence_map_homOfLE_succ] at hw
    exact hw
  refine ⟨j.f n z, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (j.comm n (n + 1)) z).trans
      ((congrArg (j.f (n + 1)) hz).trans
        (ConcreteCategory.congr_hom (congrArg (fun h => h.f (n + 1)) hj) y))
  · exact (ConcreteCategory.congr_hom
      (congrArg (fun h => h.f n) (stage_augmentation K (m + 1))) z).trans ha

/-- Every target cycle is attached at the first stage, and every source cycle in the kernel of
the augmentation is killed by its displayed cell at the following stage; sequential colimits of
modules are exact. -/
@[stacks 064M "displayed cell augmentation is a quasi-isomorphism"]
theorem augmentation_quasiIso (K : Complex.{v} R) : QuasiIso (augmentation K) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hker : ∀ z, HomologicalComplex.homologyMap (augmentation K) n z = 0 → z = 0 := by
    intro z hz
    obtain ⟨p, rfl⟩ : ∃ p : ℤ, n = p + 1 := ⟨n - 1, by omega⟩
    have hb (A : Complex.{v} R) (c : A.cycles (p + 1)) :
        A.homologyπ (p + 1) c = 0 ↔
          ∃ w : A.X p, A.d p (p + 1) w = A.iCycles (p + 1) c := by
      have hp : (ComplexShape.up ℤ).prev (p + 1) = p :=
        (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)
      have hP := congrArg (fun i : ℤ =>
        ∃ w : A.X i, A.d i (p + 1) w = A.iCycles (p + 1) c) hp
      exact (homologyπ_eq_zero_iff_small A (p + 1) c).trans ⟨Eq.mp hP, Eq.mpr hP⟩
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((replacement K).homologyπ (p + 1))).mp inferInstance z
    have hc : K.homologyπ (p + 1)
        (HomologicalComplex.cyclesMap (augmentation K) (p + 1) c) = 0 := by
      exact (ConcreteCategory.congr_hom
        (HomologicalComplex.homologyπ_naturality (augmentation K) (p + 1)) c).symm.trans hz
    obtain ⟨w, hw⟩ := (hb K _).mp hc
    have hw' : K.d p (p + 1) w = (augmentation K).f (p + 1)
        ((replacement K).iCycles (p + 1) c) :=
      hw.trans (ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (augmentation K) (p + 1)) c)
    have hcycle : (replacement K).d (p + 1) (p + 1 + 1)
        ((replacement K).iCycles (p + 1) c) = 0 := by
      exact ConcreteCategory.congr_hom ((replacement K).iCycles_d (p + 1) (p + 1 + 1)) c
    obtain ⟨a, ha, _⟩ := augmentation_lift_small K p w _ hw' hcycle
    exact (hb (replacement K) c).mpr ⟨a, ha⟩
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    exact hker (x - y) (by simpa only [map_sub, hxy, sub_self])
  · intro z
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance z
    have hc : K.d n (n + 1) (K.iCycles n c) = 0 := by
      change (K.iCycles n ≫ K.d n (n + 1)) c = 0
      simp
    obtain ⟨w, hw, ha⟩ := augmentation_lift_small K n (K.iCycles n c) 0
      (by simpa using hc) (by simp)
    let cw := (replacement K).cyclesMk w (n + 1) (by simp) (by simpa using hw)
    have hcw : (replacement K).iCycles n cw = w := by
      exact (replacement K).i_cyclesMk _ _ _ _
    have hmap : HomologicalComplex.cyclesMap (augmentation K) n cw = c := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i,
        ConcreteCategory.comp_apply, hcw, ha]
    refine ⟨(replacement K).homologyπ n cw, ?_⟩
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply, hmap]

/-- A null homotopy on the old cells extends over an attachment when the target is
acyclic. The only lifts used in this proof are boundaries of the displayed cycles. -/
theorem exists_nullHomotopy_extension {L : Complex.{v} R} (hL : L.Acyclic)
    (f : nextComplex φ ⟶ L)
    (h : ∀ i j, (up ℤ).Rel j i → (F.X i ⟶ L.X j))
    (hc : ∀ i, (inclusion φ ≫ f).f i =
      F.d i (i + 1) ≫ h (i + 1) i (by simp) +
        h i (i - 1) (by simp) ≫ L.d (i - 1) i) :
    ∃ h' : ∀ i j, (up ℤ).Rel j i → ((nextComplex φ).X i ⟶ L.X j),
      (∀ i j hij, biprod.inl ≫ h' i j hij = h i j hij) ∧
      (∀ i, f.f i = (nextComplex φ).d i (i + 1) ≫ h' (i + 1) i (by simp) +
        h' i (i - 1) (by simp) ≫ L.d (i - 1) i) := by
  classical
  have hb : ∀ (i j : ℤ) (_ : (up ℤ).Rel j i),
      ∃ t : freeCells φ i ⟶ L.X j,
        t ≫ L.d j i = biprod.inr ≫ f.f i - evaluateY φ i ≫ h (i + 1) i (by simp) := by
    intro i j hij
    have hy : evaluateY φ i ≫ F.d (i + 1) (i + 1 + 1) = 0 := by
      apply ModuleCat.hom_ext
      apply (cellBasis φ i).ext
      intro c
      change (F.d (i + 1) (i + 1 + 1))
        (((cellBasis φ i).constr ℕ (fun c => c.y)) (cellBasis φ i c)) = 0
      simpa only [Module.Basis.constr_basis] using c.dy
    let r : freeCells φ i ⟶ L.X i :=
      biprod.inr ≫ f.f i - evaluateY φ i ≫ h (i + 1) i (by simp)
    have hz : r ≫ L.d i (i + 1) = 0 := by
      have hh := congrArg (fun k => evaluateY φ i ≫ k) (hc (i + 1))
      have hn : i + 1 - 1 = i := by omega
      simp only [Preadditive.comp_add, ← Category.assoc, hy, zero_comp, zero_add] at hh
      have hidx (j : ℤ) (hj : j = i) (hji : (up ℤ).Rel j (i + 1)) :
          (evaluateY φ i ≫ h (i + 1) j hji) ≫ L.d j (i + 1) =
            (evaluateY φ i ≫ h (i + 1) i (by simp)) ≫ L.d i (i + 1) := by
        subst j
        rfl
      have hh' := hh.trans (hidx (i + 1 - 1) hn (by simp))
      dsimp only [r]
      rw [Preadditive.sub_comp, Category.assoc, f.comm i (i + 1)]
      simp only [nextComplex, CochainComplex.of_d, nextDifferential, biprod.inr_desc_assoc]
      apply sub_eq_zero.mpr
      simpa only [HomologicalComplex.comp_f, inclusion, Category.assoc] using hh'
    have he : (L.sc' j i (i + 1)).Exact :=
      (L.exactAt_iff' j i (i + 1) ((up ℤ).prev_eq' hij) (by simp)).mp (hL i)
    have hex (c : Cell φ i) : ∃ z : L.X j,
        L.d j i z = r (cellBasis φ i c) :=
      (ShortComplex.moduleCat_exact_iff _).mp he _
        (by exact (ConcreteCategory.congr_hom hz (cellBasis φ i c)))
    choose b hb using hex
    refine ⟨ModuleCat.ofHom ((cellBasis φ i).constr ℕ b), ?_⟩
    apply ModuleCat.hom_ext
    apply (cellBasis φ i).ext
    intro c
    change L.d j i (((cellBasis φ i).constr ℕ b) (cellBasis φ i c)) = _
    simpa only [Module.Basis.constr_basis] using hb c
  choose t ht using hb
  refine ⟨fun i j hij => biprod.desc (h i j hij) (t i j hij), ?_, ?_⟩
  · intro i j hij
    exact biprod.inl_desc _ _
  · intro i
    apply biprod.hom_ext'
    · simpa only [Preadditive.comp_add, ← Category.assoc, nextComplex, CochainComplex.of_d,
        nextDifferential, biprod.inl_desc_assoc, biprod.inl_desc,
        HomologicalComplex.comp_f, inclusion, Category.assoc] using hc i
    · simp only [Preadditive.comp_add, ← Category.assoc, nextComplex, CochainComplex.of_d,
        nextDifferential, biprod.inr_desc, ht]
      rw [Category.assoc, biprod.inl_desc]
      abel

/-- The displayed replacement is K-projective: it is the colimit of termwise split inclusions
whose quotients are complexes of free modules with zero differential. -/
@[stacks 09KM "displayed cell replacement is K-projective"]
theorem replacement_isKProjective (K : Complex.{v} R) : (replacement K).IsKProjective := by
  classical
  refine ⟨fun {L} f hL => ?_⟩
  let H (n : ℕ) :=
    { h : ∀ i j, (up ℤ).Rel j i → ((stage K n).complex.X i ⟶ L.X j) //
      ∀ i, (colimit.ι (diagram K) n ≫ f).f i =
        (stage K n).complex.d i (i + 1) ≫ h (i + 1) i (by simp) +
          h i (i - 1) (by simp) ≫ L.d (i - 1) i }
  have h0 : H 0 := ⟨fun _ _ _ => 0, by
    intro i
    have hz : IsZero (((stage K 0).complex).X i) := by
      change IsZero ((HomologicalComplex.eval (ModuleCat.{v} R) (up ℤ) i).obj
        (0 : Complex.{v} R))
      exact Functor.map_isZero _ (isZero_zero _)
    exact hz.eq_of_src _ _⟩
  have he (n : ℕ) (h : H n) : ∃ h' : H (n + 1),
      ∀ i j hij, (transition K n).f i ≫ h'.1 i j hij = h.1 i j hij := by
    have hw : inclusion (stage K n).augmentation ≫ colimit.ι (diagram K) (n + 1) =
        colimit.ι (diagram K) n := by
      have hw := colimit.w (diagram K) (homOfLE (Nat.le_succ n))
      change (Functor.ofSequence (transition K)).map (homOfLE (Nat.le_succ n)) ≫ _ = _ at hw
      rw [Functor.ofSequence_map_homOfLE_succ] at hw
      exact hw
    obtain ⟨h', hh', hc⟩ := exists_nullHomotopy_extension
      (stage K n).augmentation hL (colimit.ι (diagram K) (n + 1) ≫ f) h.1
      (by simpa only [← Category.assoc, hw] using h.2)
    exact ⟨⟨h', hc⟩, hh'⟩
  choose extend hextend using he
  let hs : (n : ℕ) → H n := fun n =>
    Nat.rec (motive := H) h0 (fun n h => extend n h) n
  have hs_comm (n : ℕ) (i j : ℤ) (hij : (up ℤ).Rel j i) :
      (transition K n).f i ≫ (hs (n + 1)).1 i j hij = (hs n).1 i j hij :=
    hextend n (hs n) i j hij
  let E := HomologicalComplex.eval (ModuleCat.{v} R) (up ℤ)
  let c (i j : ℤ) (hij : (up ℤ).Rel j i) : Cocone (diagram K ⋙ E i) :=
    { pt := L.X j
      ι := NatTrans.ofSequence (fun n => (hs n).1 i j hij) (by
        intro n
        change ((Functor.ofSequence (transition K)).map (homOfLE (Nat.le_succ n))).f i ≫
          (hs (n + 1)).1 i j hij = (hs n).1 i j hij ≫ 𝟙 _
        rw [Functor.ofSequence_map_homOfLE_succ, Category.comp_id]
        exact hs_comm n i j hij) }
  let h (i j : ℤ) (hij : (up ℤ).Rel j i) : (replacement K).X i ⟶ L.X j :=
    (isColimitOfPreserves (E i) (colimit.isColimit (diagram K))).desc (c i j hij)
  have hι (n : ℕ) (i j : ℤ) (hij : (up ℤ).Rel j i) :
      (colimit.ι (diagram K) n).f i ≫ h i j hij = (hs n).1 i j hij :=
    (isColimitOfPreserves (E i) (colimit.isColimit (diagram K))).fac (c i j hij) n
  have hf : f = Homotopy.nullHomotopicMap' h := by
    ext i : 1
    rw [Homotopy.nullHomotopicMap'_f (show (up ℤ).Rel (i - 1) i by simp)
      (show (up ℤ).Rel i (i + 1) by simp)]
    apply (isColimitOfPreserves (E i) (colimit.isColimit (diagram K))).hom_ext
    intro n
    change (colimit.ι (diagram K) n).f i ≫ f.f i =
      (colimit.ι (diagram K) n).f i ≫
        ((replacement K).d i (i + 1) ≫ h (i + 1) i (by simp) +
          h i (i - 1) (by simp) ≫ L.d (i - 1) i)
    have hj : (colimit.ι (diagram K) n).f i ≫ (replacement K).d i (i + 1) =
        (stage K n).complex.d i (i + 1) ≫ (colimit.ι (diagram K) n).f (i + 1) :=
      (colimit.ι (diagram K) n).comm i (i + 1)
    rw [Preadditive.comp_add, ← Category.assoc, hj,
      Category.assoc, hι, ← Category.assoc, hι]
    exact (hs n).2 i
  exact ⟨(Homotopy.ofEq hf).trans (Homotopy.nullHomotopy' h)⟩

/-! ### Functoriality through the actual cell coordinates

The maps below are induced directly by the displayed cell coordinates; no
resolution or inverse is selected from an existence proposition. -/

section Functorial

variable {F' K' : Complex.{v} R} {ψ : F' ⟶ K'}

/-- The image of a cell still has its specified boundary after a commuting augmentation square. -/
theorem cellMap_dx (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ) (n : ℤ) (c : Cell φ n) :
    (K'.d n (n + 1)).hom ((g.f n).hom c.x) = (ψ.f (n + 1)).hom ((f.f (n + 1)).hom c.y) := by
  have hg := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (g.comm n (n + 1))) c.x
  have hc := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg (fun h => h.f (n + 1)) comm)) c.y
  exact hg.trans ((congrArg (g.f (n + 1)).hom c.dx).trans hc)

/-- A complex map carries the cycle coordinate of a cell to a cycle. -/
theorem cellMap_dy (f : F ⟶ F') (n : ℤ) (c : Cell φ n) :
    (F'.d (n + 1) ((n + 1) + 1)).hom ((f.f (n + 1)).hom c.y) = 0 := by
  have hf := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.comm (n + 1) ((n + 1) + 1))) c.y
  exact hf.trans ((congrArg (f.f ((n + 1) + 1)).hom c.dy).trans (map_zero _))

/-- The actual coordinate map on cells. -/
def cellMap (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ) (n : ℤ) (c : Cell φ n) :
    Cell ψ n where
  x := (g.f n).hom c.x
  y := (f.f (n + 1)).hom c.y
  dx := cellMap_dx φ f g comm n c
  dy := cellMap_dy φ f n c

/-- Extend the coordinate map on free generators. -/
def freeCellsMap (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ) (n : ℤ) :
    freeCells φ n ⟶ freeCells ψ n :=
  ModuleCat.ofHom (Finsupp.lmapDomain (Shrink.{v} R) R (cellMap φ f g comm n))

/-- Inclusions of both coordinates give an inclusion of the literal attaching cells. -/
theorem cellMap_injective (f : F ⟶ F') (g : K ⟶ K')
    (comm : φ ≫ g = f ≫ ψ) [Mono f] [Mono g] (n : ℤ) :
    Function.Injective (cellMap φ f g comm n) := by
  intro c d h
  have hx : c.x = d.x := (ModuleCat.mono_iff_injective (g.f n)).mp
    inferInstance (congrArg Cell.x h)
  have hy : c.y = d.y := (ModuleCat.mono_iff_injective (f.f (n + 1))).mp
    inferInstance (congrArg Cell.y h)
  cases c
  cases d
  cases hx
  cases hy
  rfl

/-- The free-cell map of an inclusion square is itself an inclusion. -/
theorem freeCellsMap_mono (f : F ⟶ F') (g : K ⟶ K')
    (comm : φ ≫ g = f ≫ ψ) [Mono f] [Mono g] (n : ℤ) :
    Mono (freeCellsMap φ f g comm n) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  exact Finsupp.mapDomain_injective (cellMap_injective φ f g comm n)

/-- The coordinate map carries the specified free basis to the specified free basis. -/
@[simp]
theorem freeCellsMap_basis (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ)
    (n : ℤ) (c : Cell φ n) :
    (freeCellsMap φ f g comm n).hom (cellBasis φ n c) =
      cellBasis ψ n (cellMap φ f g comm n c) := by
  classical
  change Finsupp.mapDomain (cellMap φ f g comm n)
      (Finsupp.mapRange (Shrink.linearEquiv R R).symm (map_zero _) (Finsupp.single c 1)) =
    Finsupp.mapRange (Shrink.linearEquiv R R).symm (map_zero _)
      (Finsupp.single (cellMap φ f g comm n c) 1)
  simp

/-- Evaluation of the target coordinate commutes with the cell map. -/
theorem freeCellsMap_evaluateX (f : F ⟶ F') (g : K ⟶ K')
    (comm : φ ≫ g = f ≫ ψ) (n : ℤ) :
    freeCellsMap φ f g comm n ≫ evaluateX ψ n = evaluateX φ n ≫ g.f n := by
  apply ModuleCat.hom_ext
  apply (cellBasis φ n).ext
  intro c
  change ((cellBasis ψ n).constr ℕ (fun c => c.x))
    ((freeCellsMap φ f g comm n).hom (cellBasis φ n c)) =
      (g.f n).hom (((cellBasis φ n).constr ℕ (fun c => c.x)) (cellBasis φ n c))
  rw [freeCellsMap_basis, Module.Basis.constr_basis, Module.Basis.constr_basis]
  rfl

/-- Evaluation of the boundary coordinate commutes with the cell map. -/
theorem freeCellsMap_evaluateY (f : F ⟶ F') (g : K ⟶ K')
    (comm : φ ≫ g = f ≫ ψ) (n : ℤ) :
    freeCellsMap φ f g comm n ≫ evaluateY ψ n = evaluateY φ n ≫ f.f (n + 1) := by
  apply ModuleCat.hom_ext
  apply (cellBasis φ n).ext
  intro c
  change ((cellBasis ψ n).constr ℕ (fun c => c.y))
    ((freeCellsMap φ f g comm n).hom (cellBasis φ n c)) =
      (f.f (n + 1)).hom (((cellBasis φ n).constr ℕ (fun c => c.y)) (cellBasis φ n c))
  rw [freeCellsMap_basis, Module.Basis.constr_basis, Module.Basis.constr_basis]
  rfl

/-- The map on the enlarged term is the actual map on the two biproduct summands. -/
def nextTermMap (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ) (n : ℤ) :
    nextTerm φ n ⟶ nextTerm ψ n :=
  biprod.map (f.f n) (freeCellsMap φ f g comm n)

/-- These biproduct maps commute with the attached-cell differentials. -/
theorem nextMap_comm (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ) (i j : ℤ) :
    (nextComplex φ).d i j ≫ nextTermMap φ f g comm j =
      nextTermMap φ f g comm i ≫ (nextComplex ψ).d i j := by
  by_cases hij : i + 1 = j
  · subst j
    change CochainComplex.of.d (nextTerm φ) (nextDifferential φ) i (i + 1) ≫ _ =
      _ ≫ CochainComplex.of.d (nextTerm ψ) (nextDifferential ψ) i (i + 1)
    simp only [CochainComplex.of_d]
    apply biprod.hom_ext'
    · simpa [nextDifferential, nextTermMap, Category.assoc, biprod.inl_desc_assoc,
        biprod.inl_map_assoc] using
        congrArg (fun h => h ≫ (biprod.inl : F'.X (i + 1) ⟶ nextTerm ψ (i + 1)))
          (f.comm i (i + 1)).symm
    · simpa [nextDifferential, nextTermMap, Category.assoc, biprod.inr_desc_assoc,
        biprod.inl_map_assoc, biprod.inr_map_assoc] using
        congrArg (fun h => h ≫ (biprod.inl : F'.X (i + 1) ⟶ nextTerm ψ (i + 1)))
          (freeCellsMap_evaluateY φ f g comm i).symm
  · rw [(nextComplex φ).shape i j hij, (nextComplex ψ).shape i j hij, zero_comp, comp_zero]

/-- The actual map of attached-cell complexes. -/
def nextMap (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ) :
    nextComplex φ ⟶ nextComplex ψ where
  f := nextTermMap φ f g comm
  comm' := fun i j _ ↦ (nextMap_comm φ f g comm i j).symm

/-- Attaching cells preserves a specified inclusion square. -/
theorem nextMap_mono (f : F ⟶ F') (g : K ⟶ K')
    (comm : φ ≫ g = f ≫ ψ) [Mono f] [Mono g] :
    Mono (nextMap φ f g comm) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  letI := freeCellsMap_mono φ f g comm n
  constructor
  intro Z h k e
  change h ≫ biprod.map (f.f n) (freeCellsMap φ f g comm n) =
    k ≫ biprod.map (f.f n) (freeCellsMap φ f g comm n) at e
  apply biprod.hom_ext
  · apply (cancel_mono (f.f n)).mp
    simpa only [Category.assoc, biprod.map_fst] using
      congrArg (fun a ↦ a ≫ biprod.fst) e
  · apply (cancel_mono (freeCellsMap φ f g comm n)).mp
    simpa only [Category.assoc, biprod.map_snd] using
      congrArg (fun a ↦ a ≫ biprod.snd) e

/-- Cell maps retain the specified augmentation square. -/
theorem nextMap_augmentation (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ) :
    nextMap φ f g comm ≫ nextAugmentation ψ = nextAugmentation φ ≫ g := by
  ext n : 1
  apply biprod.hom_ext'
  · simpa [nextMap, nextTermMap, nextAugmentation, Category.assoc, biprod.inl_map_assoc,
      biprod.inl_desc_assoc] using (congrArg (fun h => h.f n) comm).symm
  · simpa [nextMap, nextTermMap, nextAugmentation, Category.assoc, biprod.inr_map_assoc,
      biprod.inr_desc_assoc] using freeCellsMap_evaluateX φ f g comm n

end Functorial

section FunctorLaws

variable {F' K' F'' K'' : Complex.{v} R} {ψ : F' ⟶ K'} {χ : F'' ⟶ K''}

/-- The identity square induces the identity on the attached complex. -/
theorem nextMap_id (h : φ ≫ 𝟙 K = 𝟙 F ≫ φ) :
    nextMap φ (𝟙 F) (𝟙 K) h = 𝟙 _ := by
  ext n : 1
  change biprod.map _ _ = 𝟙 _
  have hf : freeCellsMap φ (𝟙 F) (𝟙 K) h n = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply (cellBasis φ n).ext
    intro c
    rw [freeCellsMap_basis]
    rfl
  rw [hf]
  apply biprod.hom_ext' <;> simp [biprod.inl_map, biprod.inr_map]

/-- Composition of augmentation squares gives composition on attached complexes. -/
theorem nextMap_comp (f : F ⟶ F') (g : K ⟶ K') (h : φ ≫ g = f ≫ ψ)
    (f' : F' ⟶ F'') (g' : K' ⟶ K'') (h' : ψ ≫ g' = f' ≫ χ)
    (h'' : φ ≫ (g ≫ g') = (f ≫ f') ≫ χ) :
    nextMap φ (f ≫ f') (g ≫ g') h'' = nextMap φ f g h ≫ nextMap ψ f' g' h' := by
  ext n : 1
  change biprod.map _ _ = biprod.map _ _ ≫ biprod.map _ _
  have hf : freeCellsMap φ (f ≫ f') (g ≫ g') h'' n =
      freeCellsMap φ f g h n ≫ freeCellsMap ψ f' g' h' n := by
    apply ModuleCat.hom_ext
    apply (cellBasis φ n).ext
    intro c
    change _ = (freeCellsMap ψ f' g' h' n).hom ((freeCellsMap φ f g h n).hom _)
    rw [freeCellsMap_basis, freeCellsMap_basis, freeCellsMap_basis]
    rfl
  rw [hf]
  apply biprod.hom_ext' <;> simp [Category.assoc, biprod.inl_map_assoc, biprod.inr_map_assoc]

end FunctorLaws

/-- A map of stages stores its actual complex map and augmentation square. -/
structure StageMap {K K' : Complex.{v} R} (g : K ⟶ K') (s : Stage K) (t : Stage K') where
  /-- The map of stage complexes. -/
  hom : s.complex ⟶ t.complex
  comm : hom ≫ t.augmentation = s.augmentation ≫ g

variable {K K' : Complex.{v} R}

/-- The next stage map is induced by the actual old-stage and input maps. -/
def StageMap.next {g : K ⟶ K'} {s : Stage K} {t : Stage K'} (f : StageMap g s t) :
    StageMap g s.next t.next where
  hom := nextMap s.augmentation f.hom g f.comm.symm
  comm := nextMap_augmentation s.augmentation f.hom g f.comm.symm

/-- The zero seed stage carries the zero map to the corresponding zero seed. -/
def seedMap (g : K ⟶ K') : StageMap g (seed K) (seed K') where
  hom := 0
  comm := by simp [seed]

/-- Maps of all stages, defined recursively in step with the attaching tower. -/
def stageMorphism (g : K ⟶ K') : (n : ℕ) → StageMap g (stage K n) (stage K' n)
  | 0 => seedMap g
  | n + 1 => (stageMorphism g n).next

/-- Every stage of the canonical replacement retains a specified input inclusion. -/
theorem stageMorphism_mono (g : K ⟶ K') [Mono g] (n : ℕ) :
    Mono (stageMorphism g n).hom := by
  induction n with
  | zero =>
      exact (isZero_zero (Complex.{v} R)).mono _
  | succ n ih =>
      letI := ih
      exact nextMap_mono (stage K n).augmentation
        (stageMorphism g n).hom g (stageMorphism g n).comm.symm

/-- The recursive stage maps commute with every map of the attaching diagrams. -/
theorem diagramMap_naturality (g : K ⟶ K') (i j : ℕ) (a : i ⟶ j) :
    (diagram K).map a ≫ (stageMorphism g j).hom =
      (stageMorphism g i).hom ≫ (diagram K').map a := by
  let t : diagram K ⟶ diagram K' := NatTrans.ofSequence
    (fun n => (stageMorphism g n).hom) (by
      intro n
      simp only [diagram, Functor.ofSequence_map_homOfLE_succ]
      ext k : 1
      change biprod.inl ≫ biprod.map _ _ = _ ≫ biprod.inl
      exact biprod.inl_map _ _)
  exact t.naturality a

/-- The actual natural transformation between the two attaching diagrams. -/
def diagramMap (g : K ⟶ K') : diagram K ⟶ diagram K' where
  app n := (stageMorphism g n).hom
  naturality := diagramMap_naturality g

/-- The replacement map is induced by the actual stage maps on the colimit. -/
def replacementMap (g : K ⟶ K') : replacement K ⟶ replacement K' :=
  colim.map (diagramMap g)

/- The map above is induced by the displayed stage maps themselves.  Exposing this
  equation keeps downstream constructions anchored to the concrete cell coordinates,
  rather than to an existence-produced map out of the colimit. -/
@[reassoc]
theorem replacementMap_stage (g : K ⟶ K') (n : ℕ) :
    (colimit.ι (diagram K) n) ≫ replacementMap g =
      (stageMorphism g n).hom ≫ colimit.ι (diagram K') n := by
  simp only [replacementMap, colimit.ι_map, diagramMap]

omit [Small.{v} R] in
/-- A subcomplex embeds in the replacement of its ambient complex by the specified
replacement map. This is a statement about that map, not an existence of embeddings. -/
theorem replacementMap_mono_base {K K' : Complex.{u} R} (g : K ⟶ K') [Mono g] :
    Mono (replacementMap g) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  letI : AB5OfSize.{0, 0} (ModuleCat.{u} R) :=
    AB5OfSize_of_univLE.{0, 0, u, u} _
  let ev := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) i
  let φ := Functor.whiskerRight (diagramMap g) ev
  letI : ∀ n, Mono (φ.app n) := fun n ↦ by
    letI := stageMorphism_mono g n
    exact inferInstanceAs (Mono (((stageMorphism g n).hom).f i))
  letI : Mono φ := NatTrans.mono_of_mono_app φ
  exact colim.map_mono' φ
    (isColimitOfPreserves ev (colimit.isColimit (diagram K)))
    (isColimitOfPreserves ev (colimit.isColimit (diagram K')))
    ((replacementMap g).f i) (fun n ↦ by
      exact congrArg (fun a ↦ a.f i) (replacementMap_stage g n))

/-- Stage maps respect identities on the actual complexes. -/
theorem stageMorphism_id (K : Complex.{v} R) (n : ℕ) :
    (stageMorphism (𝟙 K) n).hom = 𝟙 _ := by
  induction n with
  | zero => exact (isZero_zero (Complex.{v} R)).eq_of_src _ _
  | succ n ih =>
      change nextMap _ (stageMorphism (𝟙 K) n).hom (𝟙 K) _ = _
      simpa only [ih, stage, Stage.next] using nextMap_id (stage K n).augmentation (by simp)

/-- Stage maps respect composition on the actual complexes. -/
theorem stageMorphism_comp {K'' : Complex.{v} R} (g : K ⟶ K') (g' : K' ⟶ K'') (n : ℕ) :
    (stageMorphism (g ≫ g') n).hom = (stageMorphism g n).hom ≫ (stageMorphism g' n).hom := by
  induction n with
  | zero => simp [stageMorphism, seedMap]
  | succ n ih =>
      change nextMap _ (stageMorphism (g ≫ g') n).hom (g ≫ g') _ = _
      simpa only [ih, stageMorphism, StageMap.next] using nextMap_comp (stage K n).augmentation
        (stageMorphism g n).hom g (stageMorphism g n).comm.symm
        (stageMorphism g' n).hom g' (stageMorphism g' n).comm.symm
        (by rw [← Category.assoc, (stageMorphism g n).comm.symm, Category.assoc,
          (stageMorphism g' n).comm.symm, Category.assoc])

/-- The prescribed augmentation is natural in the input complex. -/
theorem replacementMap_augmentation (g : K ⟶ K') :
    replacementMap g ≫ augmentation K' = augmentation K ≫ g := by
  apply colimit.hom_ext
  intro n
  simp only [replacementMap, colimit.ι_map_assoc, stage_augmentation_assoc,
    Category.assoc, stage_augmentation, diagramMap]
  exact (stageMorphism g n).comm

variable (R) in
/-- The displayed cell replacement as an endofunctor of unbounded complexes. -/
def functor : Complex.{v} R ⥤ Complex.{v} R where
  obj := replacement
  map := replacementMap
  map_id K := by
    change colim.map (diagramMap (𝟙 K)) = 𝟙 _
    have h : diagramMap (𝟙 K) = 𝟙 (diagram K) := by
      apply NatTrans.ext
      funext n
      exact stageMorphism_id K n
    rw [h]
    exact colim.map_id _
  map_comp g g' := by
    change colim.map (diagramMap (g ≫ g')) = colim.map (diagramMap g) ≫ colim.map (diagramMap g')
    have h : diagramMap (g ≫ g') = diagramMap g ≫ diagramMap g' := by
      apply NatTrans.ext
      funext n
      exact stageMorphism_comp g g' n
    rw [h]
    exact colim.map_comp _ _

variable (R) in
/-- The specified augmentation, as a natural transformation. -/
def augmentationNatTrans : functor R ⟶ 𝟭 (Complex.{v} R) where
  app := augmentation
  naturality := fun _ _ f ↦ replacementMap_augmentation f

omit [Small.{v} R] in
/-- The specified replacement map preserves quasi-isomorphisms in the base-ring universe,
by the proved augmentation theorem and its naturality square. -/
theorem replacementMap_quasiIso_base {K L : Complex.{u} R}
    (f : K ⟶ L) (hf : QuasiIso f) : QuasiIso (replacementMap f) := by
  haveI := hf
  haveI := augmentation_quasiIso_base K
  haveI := augmentation_quasiIso_base L
  haveI : QuasiIso (replacementMap f ≫ augmentation L) := by
    rw [replacementMap_augmentation]
    infer_instance
  exact quasiIso_of_comp_right _ (augmentation L)

section CardinalBounds

variable {F K : Complex.{v} R} (φ : F ⟶ K)

/-- The equations on an attaching cell impose no additional cardinal cost. -/
theorem cell_cardinal_le (n : ℤ) (κ : Cardinal.{v}) (hω : Cardinal.aleph0 ≤ κ)
    (hK : Cardinal.mk (K.X n) ≤ κ) (hF : Cardinal.mk (F.X (n + 1)) ≤ κ) :
    Cardinal.mk (Cell φ n) ≤ κ := by
  have hinj : Function.Injective (fun c : Cell φ n ↦ (c.x, c.y)) := by
    intro c d h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    cases c
    cases d
    cases hx
    cases hy
    rfl
  calc
    _ ≤ Cardinal.mk (K.X n × F.X (n + 1)) := Cardinal.mk_le_of_injective hinj
    _ ≤ κ := by
      simpa only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hω] using
        mul_le_mul' hK hF

/-- Finite support bounds the free-cell module even for finite or trivial rings.
The bound uses literal graphs of finitely supported functions. -/
theorem freeCells_cardinal_le (n : ℤ) (κ : Cardinal.{v}) (hω : Cardinal.aleph0 ≤ κ)
    (hR : Cardinal.mk (Shrink.{v} R) ≤ κ)
    (hK : Cardinal.mk (K.X n) ≤ κ) (hF : Cardinal.mk (F.X (n + 1)) ≤ κ) :
    Cardinal.mk (freeCells φ n) ≤ κ := by
  classical
  calc
    _ ≤ Cardinal.mk (Finset (Cell φ n × Shrink.{v} R)) :=
      Cardinal.mk_le_of_injective (Finsupp.graph_injective _ _)
    _ ≤ Cardinal.mk (List (Cell φ n × Shrink.{v} R)) :=
      Cardinal.mk_le_of_surjective List.toFinset_surjective
    _ ≤ max Cardinal.aleph0 (Cardinal.mk (Cell φ n × Shrink.{v} R)) :=
      Cardinal.mk_list_le_max _
    _ ≤ κ := max_le hω (by
      simpa only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hω] using
        mul_le_mul' (cell_cardinal_le φ n κ hω hK hF) hR)

/-- One literal attachment preserves any infinite bound on the coefficients and terms. -/
theorem nextTerm_cardinal_le (n : ℤ) (κ : Cardinal.{v}) (hω : Cardinal.aleph0 ≤ κ)
    (hR : Cardinal.mk (Shrink.{v} R) ≤ κ) (hK : Cardinal.mk (K.X n) ≤ κ)
    (hFn : Cardinal.mk (F.X n) ≤ κ) (hF : Cardinal.mk (F.X (n + 1)) ≤ κ) :
    Cardinal.mk (nextTerm φ n) ≤ κ := by
  calc
    _ = Cardinal.mk (F.X n × freeCells φ n) :=
      (ModuleCat.biprodIsoProd (F.X n) (freeCells φ n)).toLinearEquiv.toEquiv.cardinal_eq
    _ ≤ κ := by
      simpa only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hω] using
        mul_le_mul' hFn (freeCells_cardinal_le φ n κ hω hR hK hF)

/-- Every stage of the actual replacement has the same specified infinite term bound. -/
theorem stage_cardinal_le (K : Complex.{v} R) (κ : Cardinal.{v})
    (hω : Cardinal.aleph0 ≤ κ) (hR : Cardinal.mk (Shrink.{v} R) ≤ κ)
    (hK : ∀ i, Cardinal.mk (K.X i) ≤ κ) (m : ℕ) (i : ℤ) :
    Cardinal.mk ((stage K m).complex.X i) ≤ κ := by
  induction m generalizing i with
  | zero =>
      change Cardinal.mk ((0 : Complex.{v} R).X i) ≤ κ
      letI : Subsingleton ((0 : Complex.{v} R).X i) := ModuleCat.subsingleton_of_isZero
        ((HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ) i).map_isZero
          (isZero_zero (Complex.{v} R)))
      have h : Cardinal.mk ((0 : Complex.{v} R).X i) ≤ Cardinal.mk (ULift.{v} Unit) :=
        Cardinal.mk_le_of_injective (f := fun _ ↦ (ULift.up () : ULift.{v} Unit))
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      exact h.trans (by simpa using Cardinal.one_le_aleph0.trans hω)
  | succ m ih =>
      exact nextTerm_cardinal_le (stage K m).augmentation i κ hω hR (hK i)
        (ih i) (ih (i + 1))

/-- The sequential colimit has the same term bound: every element has an actual
stage representative. No representative is chosen to define the replacement. -/
theorem replacement_term_cardinal_le (K : Complex.{v} R) (κ : Cardinal.{v})
    (hω : Cardinal.aleph0 ≤ κ) (hR : Cardinal.mk (Shrink.{v} R) ≤ κ)
    (hK : ∀ i, Cardinal.mk (K.X i) ≤ κ) (i : ℤ) :
    Cardinal.mk ((replacement K).X i) ≤ κ := by
  letI : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{v} R)) :=
    forget_preservesFilteredColimits_small (R := R)
  let ev := HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ) i
  have hc := isColimitOfPreserves ev (colimit.isColimit (diagram K))
  let f : (Σ m : ℕ, (stage K m).complex.X i) → (replacement K).X i :=
    fun x ↦ (colimit.ι (diagram K) x.1).f i x.2
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨m, y, hy⟩ := Concrete.isColimit_exists_rep _ hc x
    exact ⟨⟨m, y⟩, hy⟩
  calc
    _ ≤ Cardinal.mk (Σ m : ℕ, (stage K m).complex.X i) := Cardinal.mk_le_of_surjective hf
    _ = Cardinal.sum (fun m : ℕ ↦ Cardinal.mk ((stage K m).complex.X i)) :=
      Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ℕ ↦ κ) := Cardinal.sum_le_sum _ _
      (fun m ↦ stage_cardinal_le K κ hω hR hK m i)
    _ = κ := by simp only [Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0,
      Cardinal.lift_uzero, Cardinal.aleph0_mul_eq hω]

/-- Retaining all degrees does not enlarge an infinite bound on the displayed replacement. -/
theorem replacement_sections_cardinal_le (K : Complex.{v} R) (κ : Cardinal.{v})
    (hω : Cardinal.aleph0 ≤ κ) (hR : Cardinal.mk (Shrink.{v} R) ≤ κ)
    (hK : ∀ i, Cardinal.mk (K.X i) ≤ κ) :
    Cardinal.mk (Σ i : ℤ, (replacement K).X i) ≤ κ := by
  calc
    _ = Cardinal.sum (fun i : ℤ ↦ Cardinal.mk ((replacement K).X i)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ℤ ↦ κ) := Cardinal.sum_le_sum _ _
      (fun i ↦ replacement_term_cardinal_le K κ hω hR hK i)
    _ = κ := by simp only [Cardinal.sum_const, Cardinal.mk_int, Cardinal.lift_aleph0,
      Cardinal.lift_uzero, Cardinal.aleph0_mul_eq hω]

end CardinalBounds

end ModuleCat.CellReplacement

namespace ModuleCat.CellReplacement

section ExternalFiltered

variable {R : Type u} [Ring R]
variable {J : Type u} [SemilatticeSup J] [OrderBot J]
variable (D : J ⥤ Complex.{u} R) (c : Cocone D)

omit [OrderBot J] in
/-- External transition maps carry the range of a stage inclusion into the later range. -/
theorem stageMorphism_range_mono (m : ℕ) (i : ℤ) {j k : J} (h : j ≤ k) :
    LinearMap.range ((stageMorphism (K' := c.pt) (c.ι.app j) m).hom.f i).hom ≤
      LinearMap.range ((stageMorphism (K' := c.pt) (c.ι.app k) m).hom.f i).hom := by
  rintro _ ⟨y, rfl⟩
  refine ⟨((stageMorphism (D.map (homOfLE h)) m).hom.f i) y, ?_⟩
  have hw : (stageMorphism (D.map (homOfLE h)) m).hom ≫
      (stageMorphism (K' := c.pt) (c.ι.app k) m).hom = (stageMorphism (K' := c.pt) (c.ι.app j) m).hom := by
    rw [← stageMorphism_comp, c.w]
  exact ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f i) hw) y

/-- Finite support descends through the actual cell construction along an external
directed family of subcomplexes. Both cell coordinates are moved to one common index;
monicity reflects the two cell equations there. -/
theorem stageMorphism_jointly_surjective [∀ j, Mono (c.ι.app j)]
    (hex : ∀ i (x : c.pt.X i), ∃ (j : J) (y : (D.obj j).X i), (c.ι.app j).f i y = x)
    (m : ℕ) (i : ℤ) (x : (stage c.pt m).complex.X i) :
    ∃ (j : J) (y : (stage (D.obj j) m).complex.X i),
      (stageMorphism (K' := c.pt) (c.ι.app j) m).hom.f i y = x := by
  classical
  induction m generalizing i with
  | zero =>
      refine ⟨⊥, 0, ?_⟩
      letI : Subsingleton ((0 : Complex.{u} R).X i) := ModuleCat.subsingleton_of_isZero
        ((HomologicalComplex.eval (ModuleCat.{u} R) (up ℤ) i).map_isZero
          (isZero_zero (Complex.{u} R)))
      change (0 : (0 : Complex.{u} R).X i) = x
      exact Subsingleton.elim _ _
  | succ m ih =>
      let P : Submodule R ((stage c.pt (m + 1)).complex.X i) :=
        ⨆ j, LinearMap.range ((stageMorphism (K' := c.pt) (c.ι.app j) (m + 1)).hom.f i).hom
      have hdir : Directed (· ≤ ·)
          (fun j ↦ LinearMap.range ((stageMorphism (K' := c.pt) (c.ι.app j) (m + 1)).hom.f i).hom) := by
        intro j k
        exact ⟨j ⊔ k, stageMorphism_range_mono D c _ _ le_sup_left,
          stageMorphism_range_mono D c _ _ le_sup_right⟩
      have hmem (j : J) (y : (stage (D.obj j) (m + 1)).complex.X i) :
          (stageMorphism (K' := c.pt) (c.ι.app j) (m + 1)).hom.f i y ∈ P :=
        (le_iSup (fun j ↦ LinearMap.range
          ((stageMorphism (K' := c.pt) (c.ι.app j) (m + 1)).hom.f i).hom) j) ⟨y, rfl⟩
      have hold (z : (stage c.pt m).complex.X i) :
          (biprod.inl : (stage c.pt m).complex.X i ⟶
            nextTerm (stage c.pt m).augmentation i) z ∈ P := by
        obtain ⟨j, y, hy⟩ := ih i z
        have hy' := hmem j ((biprod.inl : (stage (D.obj j) m).complex.X i ⟶
          nextTerm (stage (D.obj j) m).augmentation i) y)
        have hi : (biprod.inl : (stage (D.obj j) m).complex.X i ⟶
            nextTerm (stage (D.obj j) m).augmentation i) ≫
              (stageMorphism (K' := c.pt) (c.ι.app j) (m + 1)).hom.f i =
            (stageMorphism (K' := c.pt) (c.ι.app j) m).hom.f i ≫ biprod.inl :=
          biprod.inl_map _ _
        have heval : (stageMorphism (K' := c.pt) (c.ι.app j) (m + 1)).hom.f i
            ((biprod.inl : (stage (D.obj j) m).complex.X i ⟶
              nextTerm (stage (D.obj j) m).augmentation i) y) =
            (biprod.inl : (stage c.pt m).complex.X i ⟶
              nextTerm (stage c.pt m).augmentation i) z :=
          (ConcreteCategory.congr_hom hi y).trans (congrArg
            (biprod.inl : (stage c.pt m).complex.X i ⟶
              nextTerm (stage c.pt m).augmentation i) hy)
        exact heval ▸ hy'
      have hcell (z : Cell (stage c.pt m).augmentation i) :
          ∃ (j : J) (z' : Cell (stage (D.obj j) m).augmentation i),
            cellMap (stage (D.obj j) m).augmentation
              (stageMorphism (K' := c.pt) (c.ι.app j) m).hom (c.ι.app j)
              (stageMorphism (K' := c.pt) (c.ι.app j) m).comm.symm i z' = z := by
        obtain ⟨j, x', hx⟩ := hex i z.x
        obtain ⟨k, y', hy⟩ := ih (i + 1) z.y
        let l := j ⊔ k
        let x'' := (D.map (homOfLE (show j ≤ l from le_sup_left))).f i x'
        let y'' := (stageMorphism
          (D.map (homOfLE (show k ≤ l from le_sup_right))) m).hom.f (i + 1) y'
        have hx' : (c.ι.app l).f i x'' = z.x := by
          exact (ConcreteCategory.congr_hom
            (congrArg (fun f ↦ f.f i) (c.w (homOfLE le_sup_left))) x').trans hx
        have hy' : (stageMorphism (K' := c.pt) (c.ι.app l) m).hom.f (i + 1) y'' = z.y := by
          have hw : (stageMorphism (D.map (homOfLE (show k ≤ l from le_sup_right))) m).hom ≫
              (stageMorphism (K' := c.pt) (c.ι.app l) m).hom = (stageMorphism (K' := c.pt) (c.ι.app k) m).hom := by
            rw [← stageMorphism_comp, c.w]
          exact (ConcreteCategory.congr_hom (congrArg (fun f ↦ f.f (i + 1)) hw) y').trans hy
        haveI := stageMorphism_mono (c.ι.app l) m
        have hdx : (D.obj l).d i (i + 1) x'' =
            (stage (D.obj l) m).augmentation.f (i + 1) y'' := by
          apply (ModuleCat.mono_iff_injective ((c.ι.app l).f (i + 1))).mp inferInstance
          calc
            _ = c.pt.d i (i + 1) ((c.ι.app l).f i x'') :=
              (ConcreteCategory.congr_hom ((c.ι.app l).comm i (i + 1)) x'').symm
            _ = c.pt.d i (i + 1) z.x := congrArg _ hx'
            _ = (stage c.pt m).augmentation.f (i + 1) z.y := z.dx
            _ = (stage c.pt m).augmentation.f (i + 1)
                ((stageMorphism (K' := c.pt) (c.ι.app l) m).hom.f (i + 1) y'') := congrArg _ hy'.symm
            _ = _ := ConcreteCategory.congr_hom
              (congrArg (fun f ↦ f.f (i + 1)) (stageMorphism (K' := c.pt) (c.ι.app l) m).comm) y''
        have hdy : (stage (D.obj l) m).complex.d (i + 1) ((i + 1) + 1) y'' = 0 := by
          apply (ModuleCat.mono_iff_injective
            ((stageMorphism (K' := c.pt) (c.ι.app l) m).hom.f ((i + 1) + 1))).mp inferInstance
          calc
            _ = (stage c.pt m).complex.d (i + 1) ((i + 1) + 1)
                ((stageMorphism (K' := c.pt) (c.ι.app l) m).hom.f (i + 1) y'') :=
              (ConcreteCategory.congr_hom
                ((stageMorphism (K' := c.pt) (c.ι.app l) m).hom.comm (i + 1) ((i + 1) + 1)) y'').symm
            _ = (stage c.pt m).complex.d (i + 1) ((i + 1) + 1) z.y := congrArg _ hy'
            _ = 0 := z.dy
            _ = _ := (map_zero _).symm
        refine ⟨l, ⟨x'', y'', hdx, hdy⟩, ?_⟩
        have hx'' := hx'
        have hy'' := hy'
        cases z
        dsimp only [cellMap] at *
        cases hx''
        cases hy''
        rfl
      have hnew (z : freeCells (stage c.pt m).augmentation i) :
          (biprod.inr : freeCells (stage c.pt m).augmentation i ⟶
            nextTerm (stage c.pt m).augmentation i) z ∈ P := by
        have hb : Submodule.span R (Set.range (cellBasis (stage c.pt m).augmentation i)) ≤
            P.comap (biprod.inr : freeCells (stage c.pt m).augmentation i ⟶
              nextTerm (stage c.pt m).augmentation i).hom := by
          apply Submodule.span_le.mpr
          rintro _ ⟨z', rfl⟩
          obtain ⟨j, z'', hz⟩ := hcell z'
          have hh := hmem j ((biprod.inr : freeCells (stage (D.obj j) m).augmentation i ⟶
            nextTerm (stage (D.obj j) m).augmentation i)
              (cellBasis (stage (D.obj j) m).augmentation i z''))
          have hi : (biprod.inr : freeCells (stage (D.obj j) m).augmentation i ⟶
              nextTerm (stage (D.obj j) m).augmentation i) ≫
                (stageMorphism (K' := c.pt) (c.ι.app j) (m + 1)).hom.f i =
              freeCellsMap (stage (D.obj j) m).augmentation
                (stageMorphism (K' := c.pt) (c.ι.app j) m).hom (c.ι.app j)
                (stageMorphism (K' := c.pt) (c.ι.app j) m).comm.symm i ≫ biprod.inr :=
            biprod.inr_map _ _
          have heval : (stageMorphism (K' := c.pt) (c.ι.app j) (m + 1)).hom.f i
              ((biprod.inr : freeCells (stage (D.obj j) m).augmentation i ⟶
                nextTerm (stage (D.obj j) m).augmentation i)
                  (cellBasis (stage (D.obj j) m).augmentation i z'')) =
              (biprod.inr : freeCells (stage c.pt m).augmentation i ⟶
                nextTerm (stage c.pt m).augmentation i) (cellBasis (stage c.pt m).augmentation i z') := by
            calc
              _ = (biprod.inr : freeCells (stage c.pt m).augmentation i ⟶
                  nextTerm (stage c.pt m).augmentation i)
                    ((freeCellsMap (stage (D.obj j) m).augmentation
                      (stageMorphism (K' := c.pt) (c.ι.app j) m).hom (c.ι.app j)
                      (stageMorphism (K' := c.pt) (c.ι.app j) m).comm.symm i).hom
                        (cellBasis (stage (D.obj j) m).augmentation i z'')) :=
                ConcreteCategory.congr_hom hi _
              _ = _ := by rw [freeCellsMap_basis, hz]
          change (biprod.inr : freeCells (stage c.pt m).augmentation i ⟶
            nextTerm (stage c.pt m).augmentation i) (cellBasis (stage c.pt m).augmentation i z') ∈ P
          exact heval ▸ hh
        rw [Module.Basis.span_eq] at hb
        exact hb (Submodule.mem_top : z ∈ (⊤ : Submodule R _))
      have hx : x ∈ P := by
        have ht := ConcreteCategory.congr_hom
          (biprod.total (X := (stage c.pt m).complex.X i)
            (Y := freeCells (stage c.pt m).augmentation i)) x
        change ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr :
          nextTerm (stage c.pt m).augmentation i ⟶ nextTerm (stage c.pt m).augmentation i).hom x) = x at ht
        simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
          LinearMap.comp_apply] at ht
        exact ht ▸ P.add_mem
          (hold ((biprod.fst : nextTerm (stage c.pt m).augmentation i ⟶
            (stage c.pt m).complex.X i).hom x))
          (hnew ((biprod.snd : nextTerm (stage c.pt m).augmentation i ⟶
            freeCells (stage c.pt m).augmentation i).hom x))
      obtain ⟨j, y, hy⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hx
      exact ⟨j, y, hy⟩

/-- Every replacement element has finite support in the external input family.
The internal stage is used only to prove this external-indexed conclusion. -/
theorem replacementMap_jointly_surjective [∀ j, Mono (c.ι.app j)]
    (hex : ∀ i (x : c.pt.X i), ∃ (j : J) (y : (D.obj j).X i), (c.ι.app j).f i y = x)
    (i : ℤ) (x : (replacement c.pt).X i) :
    ∃ (j : J) (y : (replacement (D.obj j)).X i), (replacementMap (K' := c.pt) (c.ι.app j)).f i y = x := by
  letI : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} R)) :=
    forget_preservesFilteredColimits_small (R := R)
  let ev := HomologicalComplex.eval (ModuleCat.{u} R) (up ℤ) i
  obtain ⟨m, z, hz⟩ := Concrete.isColimit_exists_rep _
    (isColimitOfPreserves ev (colimit.isColimit (diagram c.pt))) x
  obtain ⟨j, y, hy⟩ := stageMorphism_jointly_surjective D c hex m i z
  refine ⟨j, (colimit.ι (diagram (D.obj j)) m).f i y, ?_⟩
  exact (ConcreteCategory.congr_hom
    (congrArg (fun f ↦ f.f i) (replacementMap_stage (c.ι.app j) m)) y).trans
      ((congrArg (fun z ↦ (colimit.ι (diagram c.pt) m).f i z) hy).trans hz)

/-- The canonical replacement cocone is a termwise colimit over the external family. -/
def replacementIsColimitAt [∀ j, Mono (c.ι.app j)]
    (hex : ∀ i (x : c.pt.X i), ∃ (j : J) (y : (D.obj j).X i), (c.ι.app j).f i y = x)
    (i : ℤ) : IsColimit
      ((HomologicalComplex.eval (ModuleCat R) (up ℤ) i).mapCocone
        ((functor R).mapCocone c)) := by
  classical
  apply isColimitOfReflects (forget (ModuleCat R))
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨j, y, hy⟩ := replacementMap_jointly_surjective D c hex i x
    exact ⟨j, y, hy.symm⟩
  · intro j x y h
    haveI := replacementMap_mono_base (c.ι.app j)
    refine ⟨j, 𝟙 j, ?_⟩
    have hxy := (ModuleCat.mono_iff_injective
      ((replacementMap (K' := c.pt) (c.ι.app j)).f i)).mp inferInstance h
    cases hxy
    rfl

/-- Cycles descend to an external filtered index, including the finite relation
which makes their differential zero. No monicity is required after tensoring. -/
theorem cycle_jointly_surjective
    (hc : ∀ i, IsColimit ((HomologicalComplex.eval (ModuleCat R) (up ℤ) i).mapCocone c))
    (i : ℤ) (x : c.pt.X i) (hx : c.pt.d i (i + 1) x = 0) :
    ∃ (j : J) (y : (D.obj j).X i), (D.obj j).d i (i + 1) y = 0 ∧
      (c.ι.app j).f i y = x := by
  classical
  obtain ⟨j, y, hy⟩ := Concrete.isColimit_exists_rep _ (hc i) x
  have hz : (c.ι.app j).f (i + 1) ((D.obj j).d i (i + 1) y) =
      (c.ι.app j).f (i + 1) 0 := by
    rw [map_zero]
    exact (ConcreteCategory.congr_hom ((c.ι.app j).comm i (i + 1)) y).symm.trans
      ((congrArg (c.pt.d i (i + 1)) hy).trans hx)
  obtain ⟨k, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq _ (hc (i + 1)) _ _ hz
  refine ⟨k, (D.map f).f i y, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom ((D.map f).comm i (i + 1)) y).trans
      (hfg.trans (map_zero _))
  · exact (ConcreteCategory.congr_hom (congrArg (fun a ↦ a.f i) (c.w f)) y).trans hy

/-- Homology classes of a termwise filtered colimit have representatives at an external index. -/
theorem homology_jointly_surjective
    (hc : ∀ i, IsColimit ((HomologicalComplex.eval (ModuleCat R) (up ℤ) i).mapCocone c))
    (i : ℤ) (x : c.pt.homology i) :
    ∃ (j : J) (y : (D.obj j).homology i), HomologicalComplex.homologyMap (L := c.pt) (c.ι.app j) i y = x := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (c.pt.homologyπ i)).mp inferInstance x
  have hz : c.pt.d i (i + 1) (c.pt.iCycles i z) = 0 := by
    exact (ConcreteCategory.congr_hom (c.pt.iCycles_d i (i + 1)) z).trans (by simp)
  obtain ⟨j, y, hy0, hy⟩ := cycle_jointly_surjective D c hc i (c.pt.iCycles i z) hz
  let z' := (D.obj j).cyclesMk y (i + 1) (by simp) hy0
  have hz' : (D.obj j).iCycles i z' = y :=
    (D.obj j).i_cyclesMk y (i + 1) (by simp) hy0
  have he : HomologicalComplex.cyclesMap (L := c.pt) (c.ι.app j) i z' = z := by
    apply (ModuleCat.mono_iff_injective (c.pt.iCycles i)).mp inferInstance
    rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply, hz']
    exact hy
  refine ⟨j, (D.obj j).homologyπ i z', ?_⟩
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality,
    ModuleCat.comp_apply, he]

/-- A class killed in a termwise filtered colimit is killed by an actual external
transition. The witness includes both a boundary representative and the finite
relation identifying its differential with the given cycle. -/
theorem homology_eventually_zero
    (hc : ∀ i, IsColimit ((HomologicalComplex.eval (ModuleCat R) (up ℤ) i).mapCocone c))
    (i : ℤ) (j : J) (x : (D.obj j).homology i)
    (hx : HomologicalComplex.homologyMap (L := c.pt) (c.ι.app j) i x = 0) :
    ∃ (k : J) (f : j ⟶ k), HomologicalComplex.homologyMap (D.map f) i x = 0 := by
  classical
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((D.obj j).homologyπ i)).mp inferInstance x
  have hz : c.pt.homologyπ i (HomologicalComplex.cyclesMap (L := c.pt) (c.ι.app j) i z) = 0 := by
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality,
      ModuleCat.comp_apply]
    exact hx
  obtain ⟨w, hw⟩ := (homologyπ_eq_zero_iff c.pt i _).mp hz
  let p := (up ℤ).prev i
  obtain ⟨k, w', hw'⟩ := Concrete.isColimit_exists_rep _ (hc p) w
  have he : (c.ι.app k).f i ((D.obj k).d p i w') =
      (c.ι.app j).f i ((D.obj j).iCycles i z) := by
    calc
      _ = c.pt.d p i ((c.ι.app k).f p w') :=
        (ConcreteCategory.congr_hom ((c.ι.app k).comm p i) w').symm
      _ = c.pt.d p i w := congrArg _ hw'
      _ = c.pt.iCycles i (HomologicalComplex.cyclesMap (L := c.pt) (c.ι.app j) i z) := hw
      _ = _ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (c.ι.app j) i) z
  obtain ⟨l, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq _ (hc i) _ _ he
  refine ⟨l, g, ?_⟩
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  apply (homologyπ_eq_zero_iff (D.obj l) i _).mpr
  refine ⟨(D.map f).f p w', ?_⟩
  calc
    _ = (D.map f).f i ((D.obj k).d p i w') :=
      ConcreteCategory.congr_hom ((D.map f).comm p i) w'
    _ = (D.map g).f i ((D.obj j).iCycles i z) := hfg
    _ = _ := (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (D.map g) i) z).symm

end ExternalFiltered

end ModuleCat.CellReplacement
