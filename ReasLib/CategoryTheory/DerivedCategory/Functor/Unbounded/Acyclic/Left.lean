module

public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import ReasLib.Algebra.Homology.CochainComplex.CohomologicalDimension
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.Canonical
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization.Left
public import ReasLib.Algebra.Homology.HomotopyCategory.MapIdentity
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Stability
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Unbounded Left Derived Functors from Acyclic Objects

The finite-dimensionality argument uses only the bounded-above derived functor:
finite dimension shifts control opcycles, and the cone criterion then proves that
termwise application inverts quasi-isomorphisms between acyclic complexes.
The unbounded derived functor is obtained only after this step.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open CategoryTheory.Pretriangulated

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.LeftAcyclic.Unbounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteColimits F]
  [(LeftAcyclic.Bounded F).HasEpiCover]

namespace Dimension

/-- Numerical dimension zero detects bounded left acyclicity; the localization
instance is obtained from the identity functor's specified comparison. -/
theorem eq_zero_iff (X : A) :
    LeftDerived.Bounded.homologicalDimension F X = 0 ↔ LeftAcyclic.Bounded F X := by
  letI : (𝟭 A).toBoundedAboveDerived.IsLocalization
      (HomotopyCategory.Minus.quasiIso A) := by
    let e : (𝟭 A).mapHomotopyCategoryMinus ≅ 𝟭 (HomotopyCategory.Minus A) :=
      ((HomotopyCategory.minus A).fullyFaithfulι.whiskeringRight _).preimageIso
        (Functor.isoWhiskerLeft (HomotopyCategory.Minus.ι A)
          (Functor.mapHomotopyCategoryIdIso A))
    exact Functor.IsLocalization.of_iso (HomotopyCategory.Minus.quasiIso A)
      ((Functor.isoWhiskerRight e (DerivedCategory.Minus.Qh A)) ≪≫
        Functor.leftUnitor (DerivedCategory.Minus.Qh A)).symm
  exact (LeftAcyclic.Bounded.iff_homologicalDimension_eq_zero F X).symm

omit F [HasDerivedCategory A] [HasDerivedCategory B] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The opcycle sequence, with its actual quotient and differential maps. -/
theorem opcycles_shortExact (K : CochainComplex A ℤ) (i j : ℤ) (hij : i + 1 = j)
    (hK : K.ExactAt i) :
    (ShortComplex.mk (K.fromOpcycles i j) (K.pOpcycles j) (by
      apply (cancel_epi (K.pOpcycles i)).1
      simp)).ShortExact := by
  haveI : Mono (K.fromOpcycles i j) := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro X g hg
    obtain ⟨k, hk⟩ := KernelFork.IsLimit.lift'
      (K.homologyIsKernel i j (by simp; omega)) g hg
    rw [← hk, hK.isZero_homology.eq_of_tgt k 0, zero_comp]
  refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstance }
  let α : ShortComplex.mk (K.d i j) (K.pOpcycles j) (by simp) ⟶
      ShortComplex.mk (K.fromOpcycles i j) (K.pOpcycles j) (by
        apply (cancel_epi (K.pOpcycles i)).1
        simp) :=
    { τ₁ := K.pOpcycles i, τ₂ := 𝟙 _, τ₃ := 𝟙 _, comm₁₂ := by simp }
  rw [← ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
  exact ShortComplex.exact_of_g_is_cokernel _ (K.opcyclesIsCokernel i j (by simp; omega))

omit [PreservesFiniteColimits F] in
/-- Each dimension shift uses only one adjacent exact opcycle sequence. Thus
only the finite interval `[i, i + k)` is needed, even for an unbounded complex. -/
theorem opcycles_dimension_le (n : ℕ) (hn : LeftDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex.TermsIn ℤ (LeftAcyclic.Bounded F)) (k : ℕ) (i : ℤ)
    (hK : ∀ j : ℤ, i ≤ j → j < i + k → K.obj.ExactAt j) :
    LeftDerived.Bounded.homologicalDimension F (K.obj.opcycles i) ≤
      ((n - 1 - k : ℕ) : WithTop ℕ) := by
  induction k generalizing i with
  | zero =>
    simpa using LeftDerived.Bounded.homologicalDimension_le_of_vanishes F n hn
      (K.obj.opcycles i)
  | succ k ih =>
    have h := LeftDerived.Bounded.homologicalDimension_shortExact_left_le F n hn
      (opcycles_shortExact K.obj i (i + 1) rfl (hK i le_rfl (by omega)))
    have hterm := LeftDerived.Bounded.homologicalDimension_eq_zero_of_leftAcyclic F
      (K.obj.X (i + 1)) (K.property _)
    have hstep : LeftDerived.Bounded.homologicalDimension F (K.obj.opcycles i) ≤
        LeftDerived.Bounded.homologicalDimension F (K.obj.opcycles (i + 1)) - 1 := by
      simpa only [hterm, max_eq_left (show (0 : WithTop ℕ) ≤
        LeftDerived.Bounded.homologicalDimension F (K.obj.opcycles (i + 1)) - 1 from zero_le)] using h
    calc
      _ ≤ LeftDerived.Bounded.homologicalDimension F (K.obj.opcycles (i + 1)) - 1 := hstep
      _ ≤ ((n - 1 - k : ℕ) : WithTop ℕ) - 1 :=
        tsub_le_tsub_right (ih (i + 1) (fun j hj hj' => hK j (by omega) (by omega))) 1
      _ = ((n - 1 - (k + 1) : ℕ) : WithTop ℕ) := by
        change (WithTop.some (n - 1 - k) - WithTop.some (1 : ℕ) : WithTop ℕ) =
          WithTop.some (n - 1 - (k + 1))
        rw [← WithTop.coe_sub]
        congr 1

set_option backward.isDefEq.respectTransparency false in
/-- The first derived degree of the quotient controls injectivity after `F`.
The comparison used here is the specified degree-zero counit. -/
theorem mono_map_f_of_isZero_one {S : ShortComplex A} (hS : S.ShortExact)
    (h₁ : IsZero ((LeftDerived.Bounded.homologicalDegree F 1).obj S.X₃)) :
    Mono (F.map S.f) := by
  let T : Triangle (DerivedCategory.Minus A) :=
    Triangle.mk ((DerivedCategory.Minus.singleFunctor A 0).map S.f)
      ((DerivedCategory.Minus.singleFunctor A 0).map S.g)
      (ObjectProperty.homMk (hS.singleδ ≫
        ((DerivedCategory.Minus.ι : DerivedCategory.Minus A ⥤ DerivedCategory A).commShiftIso
          (1 : ℤ)).inv.app ((DerivedCategory.Minus.singleFunctor A 0).obj S.X₁)))
  have hT : T ∈ distTriang (DerivedCategory.Minus A) := by
    apply (DerivedCategory.Minus.ι.map_distinguished_iff _).mp
    change Triangle.mk ((DerivedCategory.singleFunctor A 0).map S.f)
      ((DerivedCategory.singleFunctor A 0).map S.g)
      ((hS.singleδ ≫
        ((DerivedCategory.Minus.ι : DerivedCategory.Minus A ⥤ DerivedCategory A).commShiftIso
          (1 : ℤ)).inv.app ((DerivedCategory.Minus.singleFunctor A 0).obj S.X₁)) ≫
        ((DerivedCategory.Minus.ι : DerivedCategory.Minus A ⥤ DerivedCategory A).commShiftIso
          (1 : ℤ)).hom.app ((DerivedCategory.Minus.singleFunctor A 0).obj S.X₁)) ∈ _
    erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact hS.singleTriangle_distinguished
  have hExact := DerivedCategory.HomologySequence.exact₁
    (((LeftDerived.Bounded.functor F ⋙ DerivedCategory.Minus.ι).mapTriangle).obj T)
    ((LeftDerived.Bounded.functor F ⋙ DerivedCategory.Minus.ι).map_distinguished T hT)
    (-1) 0 (by omega)
  haveI : Mono ((LeftDerived.Bounded.degree F 0).map S.f) :=
    (ShortComplex.exact_iff_mono _ (h₁.eq_of_src _ _)).mp hExact
  have heq := (LeftDerived.Bounded.zero F).naturality S.f
  haveI : Mono ((LeftDerived.Bounded.zero F).app S.X₁ ≫ F.map S.f) := by
    rw [← heq]
    infer_instance
  exact (mono_comp_iff_of_isIso ((LeftDerived.Bounded.zero F).app S.X₁) (F.map S.f)).mp
    inferInstance

end Dimension

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite-dimensional vanishing on a finite window implies exactness after
termwise application in its first degree. This is the local form of the
finite-truncation argument and does not assume an unbounded derived model. -/
theorem map_exactAt (n : ℕ) (hn : LeftDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex.TermsIn ℤ (LeftAcyclic.Bounded F)) (i : ℤ)
    (hK : ∀ j : ℤ, i ≤ j → j ≤ i + (n - 1 : ℕ) → K.obj.ExactAt j) :
    ((F.mapHomologicalComplex (up ℤ)).obj K.obj).ExactAt i := by
  have hdim : LeftDerived.Bounded.homologicalDimension F (K.obj.opcycles (i + 1)) = 0 := by
    apply le_antisymm _ zero_le
    simpa using Dimension.opcycles_dimension_le F n hn K (n - 1) (i + 1)
      (fun j hj hj' => hK j (by omega) (by omega))
  have hac : LeftAcyclic.Bounded F (K.obj.opcycles (i + 1)) :=
    (Dimension.eq_zero_iff F _).mp hdim
  let L := (F.mapHomologicalComplex (up ℤ)).obj K.obj
  let U := ShortComplex.mk (K.obj.d (i - 1) i) (K.obj.pOpcycles i) (by simp)
  have hU : U.Exact := ShortComplex.exact_of_g_is_cokernel _
    (K.obj.opcyclesIsCokernel (i - 1) i (by simp))
  have hFU : (U.map F).Exact := hU.map_of_epi_of_preservesCokernel F inferInstance inferInstance
  have hm : Mono (F.map (K.obj.fromOpcycles i (i + 1))) :=
    Dimension.mono_map_f_of_isZero_one F
      (Dimension.opcycles_shortExact K.obj i (i + 1) rfl (hK i le_rfl (by omega)))
      (LeftDerived.Bounded.homologicalDegree.isZero_of_leftAcyclic F _ hac 1 (by omega))
  rw [HomologicalComplex.exactAt_iff' L (i - 1) i (i + 1) (by simp) (by simp)]
  let α : U.map F ⟶ L.sc' (i - 1) i (i + 1) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := F.map (K.obj.fromOpcycles i (i + 1))
      comm₂₃ := by
        change 𝟙 _ ≫ F.map (K.obj.d i (i + 1)) =
          F.map (K.obj.pOpcycles i) ≫ F.map (K.obj.fromOpcycles i (i + 1))
        rw [← F.map_comp, K.obj.p_fromOpcycles, Category.id_comp] }
  haveI := hm
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).1 hFU

/-- In degree zero the vanishing hypothesis forces the underived functor to
vanish too; this handles the sharper `1 - n` boundary when `n = 0`. -/
theorem isZero_obj_of_vanishes_zero (h₀ : LeftDerived.Bounded.Vanishes.inDegree F 0)
    (X : A) : IsZero (F.obj X) := by
  exact (h₀.obj X).of_iso (asIso ((LeftDerived.Bounded.zero F).app X)).symm

/-- The complex-level homology vanishing needed for the lower-bound `mapsGE`
statement. The bound is `a + 1 - n`, including `n = 0`, without assuming an
unbounded derived functor or confusing finite object dimensions with this assertion. -/
theorem isZero_homology_map_of_exact_below
    (n : ℕ) (hn : LeftDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex.TermsIn ℤ (LeftAcyclic.Bounded F)) (a i : ℤ)
    (hK : ∀ j : ℤ, j < a → K.obj.ExactAt j) (hi : i < a + 1 - (n : ℤ)) :
    IsZero (((F.mapHomologicalComplex (up ℤ)).obj K.obj).homology i) := by
  by_cases hn₀ : n = 0
  · subst n
    exact (HomologicalComplex.ExactAt.of_isZero (isZero_obj_of_vanishes_zero F hn
      (K.obj.X i))).isZero_homology
  · exact (map_exactAt F n hn K i (fun j hj hj' => hK j (by omega))).isZero_homology

/-- Finite dimension makes `F` preserve acyclicity of unbounded termwise
left-acyclic complexes. Only finitely many dimension shifts are used in each degree. -/
theorem map_acyclic (n : ℕ) (hn : LeftDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex.TermsIn ℤ (LeftAcyclic.Bounded F)) (hK : K.obj.Acyclic) :
    ((F.mapHomologicalComplex (up ℤ)).obj K.obj).Acyclic := by
  intro i
  exact map_exactAt F n hn K i (fun j _ _ => hK j)

omit F [HasDerivedCategory A] [HasDerivedCategory B] in
set_option backward.defeqAttrib.useBackward true in
/-- The cone criterion is independent of existence of an unbounded derived functor. -/
theorem cone_acyclic_iff_quasiIso {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    (CochainComplex.mappingCone f).Acyclic ↔ QuasiIso f := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  change HomotopyCategory.subcategoryAcyclic A (CochainComplex.mappingCone.triangleh f).obj₃ ↔
    QuasiIso f
  rw [← (HomotopyCategory.subcategoryAcyclic A).trW_iff_of_distinguished
    (CochainComplex.mappingCone.triangleh f) (HomotopyCategory.mappingCone_triangleh_distinguished f)]
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff f).trans
    (HomologicalComplex.mem_quasiIso_iff f)

end CategoryTheory.Functor.LeftAcyclic.Unbounded

namespace CochainComplex.LeftReplacement

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A]

private theorem dimension_eq_of_iso_of_zero_local
    {d : A → WithTop ℕ}
    (h_kernel : ∀ {S : ShortComplex A}, S.ShortExact →
      d S.X₁ ≤ max (d S.X₃ - 1) (d S.X₂))
    {P : A} (hP : d P = 0) {X Y : A} (e : X ≅ Y) : d X = d Y := by
  have hzero : d (⊥_ A) = 0 := by
    let S : ShortComplex A := ShortComplex.mk (0 : (⊥_ A) ⟶ P) (𝟙 P) (by simp)
    have hS : S.ShortExact := { exact := (S.exact_iff_mono rfl).mpr inferInstance }
    apply le_antisymm _ zero_le
    simpa [S, hP] using h_kernel hS
  have hle {X Y : A} (e : X ≅ Y) : d X ≤ d Y := by
    let S : ShortComplex A := ShortComplex.mk e.hom (0 : Y ⟶ ⊥_ A) (by simp)
    have hS : S.ShortExact := { exact := (S.exact_iff_epi rfl).mpr inferInstance }
    simpa [S, hzero] using h_kernel hS
  exact le_antisymm (hle e) (hle e.symm)

namespace RL10499ForwardSystem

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
  dimension_eq_of_iso_of_zero_local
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

end RL10499ForwardSystem

end CochainComplex.LeftReplacement

namespace CochainComplex.ShiftedDimension.TendstoPosInf

variable {A : Type u} [Category.{v} A] [Abelian A]

theorem existsQuasiIsoFrom_zeroLocus {d : A → WithTop ℕ}
    [CategoryTheory.CohomologicalDimension.IsHomologicalFunction d]
    {K : CochainComplex A ℤ} (hK : TendstoPosInf K d) :
    ∃ (L : CochainComplex A ℤ) (α : L ⟶ K),
      QuasiIso α ∧ ∀ q : ℤ, d (L.X q) = 0 := by
  classical
  have hc := ObjectProperty.HasEpiCover.exists_epi
    (P := CategoryTheory.CohomologicalDimension.zeroLocus d)
  choose cover hcover π hπ using hc
  exact ⟨CochainComplex.LeftReplacement.RL10499ForwardSystem.replacement hπ hcover K hK,
    CochainComplex.LeftReplacement.RL10499ForwardSystem.replacementTo hπ hcover K hK,
    CochainComplex.LeftReplacement.RL10499ForwardSystem.replacementTo_quasiIso hπ hcover K hK,
    CochainComplex.LeftReplacement.RL10499ForwardSystem.replacement_zero hπ hcover K hK⟩

end CochainComplex.ShiftedDimension.TendstoPosInf

namespace CategoryTheory.Functor.LeftAcyclic.Unbounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteColimits F]
  [(LeftAcyclic.Bounded F).HasEpiCover]

namespace Termwise

/-- The cone's terms are biproducts of acyclic objects; finite-dimensional
vanishing of its opcycles proves the denominator-inversion step. -/
theorem map_quasiIso (n : ℕ) (hn : LeftDerived.Bounded.Vanishes.inDegree F n)
    {K L : CochainComplex.TermsIn ℤ (LeftAcyclic.Bounded F)}
    (f : K.obj ⟶ L.obj) [QuasiIso f] :
    QuasiIso ((F.mapHomologicalComplex (up ℤ)).map f) := by
  let E := CochainComplex.mappingCone f
  have hE : E.Acyclic := (cone_acyclic_iff_quasiIso f).mpr inferInstance
  have hterms : CochainComplex.termsIn (LeftAcyclic.Bounded F) E := by
    intro i
    apply (Dimension.eq_zero_iff F _).mp
    have h := LeftDerived.Bounded.homologicalDimension_biprod_le F (K.obj.X (i + 1)) (L.obj.X i)
    rw [LeftDerived.Bounded.homologicalDimension_eq_zero_of_leftAcyclic F _ (K.property _),
      LeftDerived.Bounded.homologicalDimension_eq_zero_of_leftAcyclic F _ (L.property _),
      max_self] at h
    have e := HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) rfl
    rw [LeftDerived.Bounded.homologicalDimension_le_iff] at h
    apply le_antisymm _ zero_le
    rw [LeftDerived.Bounded.homologicalDimension_le_iff]
    intro m hm
    exact (h m hm).of_iso ((LeftDerived.Bounded.homologicalDegree F m).mapIso e)
  apply (cone_acyclic_iff_quasiIso _).mp
  intro i
  exact (map_acyclic F n hn ⟨E, hterms⟩ hE i).of_iso
    (CochainComplex.mappingCone.mapHomologicalComplexIso f F)

/-- Stacks 07K8 (3): every cochain complex receives a quasi-isomorphism from a complex of
bounded left-acyclic objects under the finite-dimensionality hypothesis. -/
@[stacks 07K8]
theorem existsQuasiIsoFrom
    (n : ℕ) (h_n : LeftDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex A ℤ) :
    ∃ (L : CochainComplex.TermsIn ℤ (LeftAcyclic.Bounded F))
      (α : L.obj ⟶ K), QuasiIso α := by
  letI : CategoryTheory.CohomologicalDimension.IsHomologicalFunction
      (LeftDerived.Bounded.homologicalDimension F) :=
    LeftDerived.Bounded.homologicalDimension_isHomologicalFunction F n h_n
  have hbound : ∀ q : ℤ,
      LeftDerived.Bounded.homologicalDimension F (K.X q) ≤
        ((n - 1 : ℕ) : WithTop ℕ) := by
    intro q
    exact LeftDerived.Bounded.homologicalDimension_le_of_vanishes F n h_n (K.X q)
  have hT : CochainComplex.ShiftedDimension.TendstoPosInf K
      (LeftDerived.Bounded.homologicalDimension F) :=
    CochainComplex.ShiftedDimension.TendstoPosInf.of_uniform_bound (n - 1) hbound
  obtain ⟨L, α, hα, hz⟩ :=
    CochainComplex.ShiftedDimension.TendstoPosInf.existsQuasiIsoFrom_zeroLocus hT
  refine ⟨⟨L, ?_⟩, α, hα⟩
  intro q
  exact (Dimension.eq_zero_iff F _).mp (hz q)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Stacks 07K8 (2): a complex of bounded left-acyclic objects computes the unbounded left
derived value under the finite-dimensionality hypothesis. -/
@[stacks 07K8]
theorem computesAt
    (n : ℕ) (h_n : LeftDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex.TermsIn ℤ (LeftAcyclic.Bounded F)) :
    LeftDerived.ComputesAt (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ))
      ((HomotopyCategory.quotient A (up ℤ)).obj K.obj) := by
  let P : ObjectProperty (HomotopyCategory A (up ℤ)) :=
    fun X => CochainComplex.termsIn (LeftAcyclic.Bounded F) X.as
  apply LeftDerived.ComputesAt.of_mem_subset (Functor.Homotopy.toDerived F)
    (HomotopyCategory.quasiIso A (up ℤ)) P
  · intro X
    obtain ⟨L, α, hα⟩ := existsQuasiIsoFrom F n h_n X.as
    exact ⟨(HomotopyCategory.quotient A (up ℤ)).obj L.obj,
      (HomotopyCategory.quotient A (up ℤ)).map α, L.property,
      (HomotopyCategory.quotient_map_mem_quasiIso_iff α).mpr
        ((HomologicalComplex.mem_quasiIso_iff α).mpr hα)⟩
  · intro X Y s hX hY hs
    obtain ⟨f, hf⟩ := (HomotopyCategory.quotient A (up ℤ)).map_surjective s
    haveI : QuasiIso f := (HomologicalComplex.mem_quasiIso_iff f).mp
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff f).mp (hf.symm ▸ hs))
    haveI := map_quasiIso F n h_n (K := ⟨X.as, hX⟩) (L := ⟨Y.as, hY⟩) f
    rw [← hf]
    dsimp only [Functor.Homotopy.toDerived, Functor.comp_map]
    rw [Functor.mapHomotopyCategory_map]
    apply Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso B (up ℤ))
    apply (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
    exact (HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance
  · exact K.property

end Termwise

/-- Stacks 07K8 (1): enough bounded left-acyclic objects and vanishing of one bounded-derived
degree make the unbounded left derived functor source-defined everywhere. -/
@[stacks 07K8]
theorem everywhereDefined_of_vanishes
    (n : ℕ) (h_n : LeftDerived.Bounded.Vanishes.inDegree F n) :
    LeftDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ)) := by
  refine ⟨fun K => ?_⟩
  obtain ⟨L, α, hα⟩ := Termwise.existsQuasiIsoFrom F n h_n K.as
  have hL := Termwise.computesAt F n h_n L
  have hquot : HomotopyCategory.quasiIso A (up ℤ)
      ((HomotopyCategory.quotient A (up ℤ)).map α) := by
    simpa only [HomotopyCategory.quotient_map_mem_quasiIso_iff,
      HomologicalComplex.mem_quasiIso_iff] using hα
  exact (LeftDerived.DefinedAt.iff_of_mem
    (Functor.Homotopy.toDerived F) (HomotopyCategory.quasiIso A (up ℤ))
    ((HomotopyCategory.quotient A (up ℤ)).map α) hquot).1 hL.toDefinedAt

namespace Termwise

/-- The specified counit of any left-derived model is invertible on a
termwise acyclic complex. Pointwise existence comes from the finite-dimensional
criterion, so an ordinary Kan property is never substituted for a pointwise one. -/
theorem counit_isIso
    (LF : DerivedCategory A ⥤ DerivedCategory B)
    (ε : (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ LF ⟶
      Functor.Homotopy.toDerived F)
    [hLF : LF.IsLeftDerivedFunctor ε (HomotopyCategory.quasiIso A (up ℤ))]
    (n : ℕ) (hn : LeftDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex.TermsIn ℤ (LeftAcyclic.Bounded F)) :
    IsIso (ε.app ((HomotopyCategory.quotient A (up ℤ)).obj K.obj)) := by
  letI := everywhereDefined_of_vanishes F n hn
  exact LeftDerived.ComputesAt.isIso_app_of_hasPointwise
    (Functor.Homotopy.toDerived F) (HomotopyCategory.quasiIso A (up ℤ))
    DerivedCategory.Qh LF ε _ (computesAt F n hn K) hLF

end Termwise

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The homology vanishing interface for an arbitrary unbounded left-derived
model, on a represented source complex. This transports the finite-window
vanishing along the actual replacement map and the model's specified counit. -/
theorem isZero_homology_leftDerived_of_exact_below
    (LF : DerivedCategory A ⥤ DerivedCategory B)
    (ε : (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ LF ⟶
      Functor.Homotopy.toDerived F)
    [hLF : LF.IsLeftDerivedFunctor ε (HomotopyCategory.quasiIso A (up ℤ))]
    (n : ℕ) (hn : LeftDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex A ℤ) (a i : ℤ)
    (hK : ∀ j : ℤ, j < a → K.ExactAt j) (hi : i < a + 1 - (n : ℤ)) :
    IsZero ((DerivedCategory.homologyFunctor B i).obj (LF.obj (DerivedCategory.Q.obj K))) := by
  obtain ⟨L, α, hα⟩ := Termwise.existsQuasiIsoFrom F n hn K
  letI := hα
  have hL : ∀ j : ℤ, j < a → L.obj.ExactAt j := by
    intro j hj
    exact (exactAt_iff_of_quasiIsoAt α j).mpr (hK j hj)
  letI : IsIso (ε.app ((HomotopyCategory.quotient A (up ℤ)).obj L.obj)) :=
    Termwise.counit_isIso F LF ε n hn L
  let e : LF.obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (up ℤ)).obj L.obj) :=
    (LF.mapIso (asIso (DerivedCategory.Q.map α))).symm ≪≫
      LF.mapIso ((DerivedCategory.quotientCompQhIso A).symm.app L.obj) ≪≫
      @asIso _ _ _ _ (ε.app ((HomotopyCategory.quotient A (up ℤ)).obj L.obj))
        (Termwise.counit_isIso F LF ε n hn L) ≪≫
      (Functor.Homotopy.cochainIso F).app L.obj
  exact (isZero_homology_map_of_exact_below F n hn L a i hL hi).of_iso
    ((DerivedCategory.homologyFunctor B i).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors B i).app
        ((F.mapHomologicalComplex (up ℤ)).obj L.obj))

end CategoryTheory.Functor.LeftAcyclic.Unbounded
