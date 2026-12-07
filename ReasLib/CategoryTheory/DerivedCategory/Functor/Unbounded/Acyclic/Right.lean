module

public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization
public import ReasLib.Algebra.Homology.CochainComplex.CohomologicalDimension
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import ReasLib.Algebra.Homology.HomotopyCategory.MapIdentity
public import Mathlib.Data.ENat.Lattice
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Comparison
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Stability
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Unbounded Right Derived Functors from Acyclic Objects

@stack 07K7

This file gives the resolution-independent form of the finite-cohomological-dimension criterion.
The hypotheses use the canonical bounded-below right derived functor and enough bounded
right-acyclic objects; no chosen injective resolutions enter the public statements.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.RightAcyclic.Unbounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
  [(RightAcyclic.Bounded F).HasMonoEmbedding]

namespace Termwise

namespace Dimension

open RightDerived.Bounded RightDerived.Bounded.Vanishes
open CategoryTheory.Pretriangulated

theorem isZero_of_rightAcyclic (X : A) (hX : RightAcyclic.Bounded F X)
    (n : ℕ) (hn : 0 < n) : IsZero ((degree F n).obj X) := by
  let K := (HomotopyCategory.Plus.singleFunctor A 0).obj X
  letI : IsIso ((unit F).app K) :=
    (RightDerived.ComputesAt.iff_of_isLocalization F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso A) K DerivedCategory.Plus.Qh).mp hX
  let e : (DerivedCategory.singleFunctor B 0).obj (F.obj X) ≅
      DerivedCategory.Plus.ι.obj
        ((functor F).obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)) :=
    ((toBoundedBelowDerived.singleIso F 0).app X).symm ≪≫
      DerivedCategory.Plus.ι.mapIso (asIso ((unit F).app K)) ≪≫
      (functor F ⋙ DerivedCategory.Plus.ι).mapIso
        ((DerivedCategory.Plus.singleFunctor.fromHomotopy.iso A 0).app X)
  exact (DerivedCategory.isZero_of_isLE
    ((DerivedCategory.singleFunctor B 0).obj (F.obj X)) 0 (n : ℤ) (by omega)).of_iso
      ((DerivedCategory.homologyFunctor B (n : ℤ)).mapIso e).symm

noncomputable def dimensionShiftTriangle {S : ShortComplex A} (hS : S.ShortExact) :
    Triangle (DerivedCategory.Plus A) :=
  Triangle.mk ((DerivedCategory.Plus.singleFunctor A 0).map S.f)
    ((DerivedCategory.Plus.singleFunctor A 0).map S.g)
    (ObjectProperty.homMk (hS.singleδ ≫
      ((DerivedCategory.Plus.ι : DerivedCategory.Plus A ⥤ DerivedCategory A).commShiftIso
        (1 : ℤ)).inv.app ((DerivedCategory.Plus.singleFunctor A 0).obj S.X₁)))

set_option backward.isDefEq.respectTransparency false in
/-- The single-object short-exact-sequence triangle is distinguished. -/
theorem dimensionShiftTriangle_distinguished {S : ShortComplex A} (hS : S.ShortExact) :
    dimensionShiftTriangle hS ∈ distTriang (DerivedCategory.Plus A) := by
  apply (DerivedCategory.Plus.ι.map_distinguished_iff _).mp
  change Triangle.mk ((DerivedCategory.singleFunctor A 0).map S.f)
    ((DerivedCategory.singleFunctor A 0).map S.g)
    ((hS.singleδ ≫
      ((DerivedCategory.Plus.ι : DerivedCategory.Plus A ⥤ DerivedCategory A).commShiftIso
        (1 : ℤ)).inv.app ((DerivedCategory.Plus.singleFunctor A 0).obj S.X₁)) ≫
      ((DerivedCategory.Plus.ι : DerivedCategory.Plus A ⥤ DerivedCategory A).commShiftIso
        (1 : ℤ)).hom.app ((DerivedCategory.Plus.singleFunctor A 0).obj S.X₁)) ∈ _
  have he := Iso.inv_hom_id_app
    ((DerivedCategory.Plus.ι : DerivedCategory.Plus A ⥤ DerivedCategory A).commShiftIso
      (1 : ℤ)) ((DerivedCategory.Plus.singleFunctor A 0).obj S.X₁)
  erw [Category.assoc, he, Category.comp_id]
  exact hS.singleTriangle_distinguished

/-- Apply the actual canonical bounded model and then the target inclusion. -/
noncomputable def dimensionShiftValueTriangle {S : ShortComplex A} (hS : S.ShortExact) :
    Triangle (DerivedCategory B) :=
  ((functor F ⋙ DerivedCategory.Plus.ι).mapTriangle).obj (dimensionShiftTriangle hS)

/-- The long exact sequence shifts vanishing across an acyclic middle object.
Only the successor degree of the middle object must vanish, so this also works at `n = 0`. -/
theorem isZero_succ_of_shortExact {S : ShortComplex A} (hS : S.ShortExact)
    (hI : RightAcyclic.Bounded F S.X₂) (n : ℕ)
    (hC : IsZero ((degree F n).obj S.X₃)) :
    IsZero ((degree F (n + 1 : ℕ)).obj S.X₁) := by
  have hT := (functor F ⋙ DerivedCategory.Plus.ι).map_distinguished _
    (dimensionShiftTriangle_distinguished hS)
  have hExact := DerivedCategory.HomologySequence.exact₁
    (dimensionShiftValueTriangle F hS) hT (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  exact hExact.isZero_X₂ (hC.eq_of_src _ _)
    ((isZero_of_rightAcyclic F S.X₂ hI (n + 1) (by omega)).eq_of_tgt _ _)

theorem inDegree_succ (n : ℕ) (h_n : inDegree F n) : inDegree F (n + 1) := by
  apply Functor.isZero
  intro X
  obtain ⟨I, hI, f, hf⟩ := ObjectProperty.HasMonoEmbedding.exists_mono
    (P := RightAcyclic.Bounded F) X
  letI := hf
  let S : ShortComplex A := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  exact isZero_succ_of_shortExact F hS hI n (h_n.obj _)

/-- Stacks 07K7: vanishing in one degree propagates to every higher degree, including `n = 0`. -/
@[stacks 07K7]
theorem inDegree_of_le (n : ℕ) (h_n : inDegree F n) (m : ℕ) (hnm : n ≤ m) :
    inDegree F m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => simpa using h_n
  | succ k ih => simpa [Nat.add_assoc] using inDegree_succ F (n + k) ih


/-- The supremum of the nonvanishing bounded-derived degrees, including zero.
This definition selects neither a resolution nor a witness to finite dimension. -/
noncomputable def value (X : A) : WithTop ℕ := by
  classical
  exact ⨆ n : ℕ, if IsZero ((RightDerived.Bounded.degree F n).obj X)
    then 0 else (n : WithTop ℕ)

theorem value_le_iff (X : A) (d : WithTop ℕ) :
    value F X ≤ d ↔ ∀ n : ℕ, d < (n : WithTop ℕ) →
      IsZero ((RightDerived.Bounded.degree F n).obj X) := by
  classical
  rw [value, iSup_le_iff]
  constructor
  · intro h n hn
    by_contra hZ
    have hle := h n
    simp only [if_neg hZ] at hle
    exact (not_le_of_gt hn) hle
  · intro h n
    split_ifs with hZ
    · exact zero_le
    · exact le_of_not_gt (fun hn => hZ (h n hn))

theorem value_eq_zero_iff (X : A) :
    value F X = 0 ↔ RightAcyclic.Bounded F X := by
  rw [← le_zero_iff, value_le_iff]
  letI : (𝟭 A).toBoundedBelowDerived.IsLocalization
      (HomotopyCategory.Plus.quasiIso A) := by
    let e : (𝟭 A).mapHomotopyCategoryPlus ≅ 𝟭 (HomotopyCategory.Plus A) :=
      ((HomotopyCategory.plus A).fullyFaithfulι.whiskeringRight _).preimageIso
        (Functor.isoWhiskerLeft (HomotopyCategory.Plus.ι A)
          (Functor.mapHomotopyCategoryIdIso A))
    exact Functor.IsLocalization.of_iso (HomotopyCategory.Plus.quasiIso A)
      ((Functor.isoWhiskerRight e DerivedCategory.Plus.Qh) ≪≫
        Functor.leftUnitor DerivedCategory.Plus.Qh).symm
  have hiff : RightAcyclic.Bounded F X ↔
      RightDerived.Bounded.Vanishes.aboveZero (RightDerived.Bounded.functor F) X := by
    first
    | exact RightAcyclic.Bounded.iff_vanishes F
        (RightDerived.Bounded.functor F) (RightDerived.Bounded.unit F) X
    | exact RightAcyclic.Bounded.iff_vanishes F (RightDerived.Bounded.functor F) X
  rw [hiff]
  constructor
  · intro h i hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hi)
    exact h n (by exact_mod_cast hi)
  · intro h n hn
    exact h (by exact_mod_cast hn)

theorem value_le_of_vanishes (n : ℕ)
    (hn : RightDerived.Bounded.Vanishes.inDegree F n) (X : A) :
    value F X ≤ ((n - 1 : ℕ) : WithTop ℕ) := by
  rw [value_le_iff]
  intro m hm
  have hnm : n ≤ m := by
    have : n - 1 < m := by exact_mod_cast hm
    omega
  exact (inDegree_of_le F n hn m hnm).obj X

/-- The right-hand term of the long exact sequence supplies dimension lowering. -/
theorem isZero_of_shortExact {S : ShortComplex A} (hS : S.ShortExact) (m : ℕ)
    (hL : IsZero ((RightDerived.Bounded.degree F (m + 1)).obj S.X₁))
    (hM : IsZero ((RightDerived.Bounded.degree F m).obj S.X₂)) :
    IsZero ((RightDerived.Bounded.degree F m).obj S.X₃) := by
  have hT := (RightDerived.Bounded.functor F ⋙ DerivedCategory.Plus.ι).map_distinguished _
    (dimensionShiftTriangle_distinguished hS)
  have hExact := DerivedCategory.HomologySequence.exact₃
    (dimensionShiftValueTriangle F hS) hT
    (m : ℤ) ((m + 1 : ℕ) : ℤ) (by omega)
  exact hExact.isZero_X₂ (hM.eq_of_src _ _) (hL.eq_of_tgt _ _)

theorem value_biprod_le (X Y : A) :
    value F (X ⊞ Y) ≤ max (value F X) (value F Y) := by
  rw [value_le_iff]
  intro n hn
  have hX := (value_le_iff F X (value F X)).mp le_rfl n
    (lt_of_le_of_lt (le_max_left _ _) hn)
  have hY := (value_le_iff F Y (value F Y)).mp le_rfl n
    (lt_of_le_of_lt (le_max_right _ _) hn)
  letI : (DerivedCategory.Plus.singleFunctor A 0 ⋙ DerivedCategory.Plus.ι).Additive :=
    (Functor.additive_iff_of_iso (DerivedCategory.Plus.singleFunctorιIso A 0)).mpr
      inferInstance
  letI : (DerivedCategory.Plus.singleFunctor A 0).Additive :=
    Functor.additive_of_comp_faithful _ DerivedCategory.Plus.ι
  letI : (RightDerived.Bounded.degree F n).Additive := by
    dsimp only [RightDerived.Bounded.degree, RightDerived.degree]
    infer_instance
  have hfst : (RightDerived.Bounded.degree F n).map (biprod.fst : X ⊞ Y ⟶ X) = 0 :=
    hX.eq_of_tgt _ _
  have hsnd : (RightDerived.Bounded.degree F n).map (biprod.snd : X ⊞ Y ⟶ Y) = 0 :=
    hY.eq_of_tgt _ _
  rw [IsZero.iff_id_eq_zero]
  have h := congrArg (RightDerived.Bounded.degree F n).map (biprod.total (X := X) (Y := Y))
  simpa only [Functor.map_add, Functor.map_comp, Functor.map_id,
    hfst, hsnd, zero_comp, zero_add] using h.symm

theorem value_shortExact_le (n : ℕ)
    (hn : RightDerived.Bounded.Vanishes.inDegree F n)
    {S : ShortComplex A} (hS : S.ShortExact) :
    value F S.X₃ ≤ max (value F S.X₁ - 1) (value F S.X₂) := by
  rw [value_le_iff]
  intro m hm
  have hfinite : value F S.X₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (value_le_of_vanishes F n hn S.X₁)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hrm : r - 1 < m := by
    have h := lt_of_le_of_lt (le_max_left _ _) hm
    rw [← hr] at h
    change (WithTop.some r - WithTop.some (1 : ℕ) : WithTop ℕ) < WithTop.some m at h
    rw [← WithTop.coe_sub] at h
    exact WithTop.coe_lt_coe.mp h
  have hL := (value_le_iff F S.X₁ (value F S.X₁)).mp le_rfl (m + 1) (by
    rw [← hr]
    exact WithTop.coe_lt_coe.mpr (show r < m + 1 by omega))
  have hM := (value_le_iff F S.X₂ (value F S.X₂)).mp le_rfl m
    (lt_of_le_of_lt (le_max_right _ _) hm)
  exact isZero_of_shortExact F hS m hL hM

/-- Single-degree vanishing gives precisely the input to the general 07K6 replacement. -/
theorem isFunction (n : ℕ) (hn : RightDerived.Bounded.Vanishes.inDegree F n) :
    CohomologicalDimension.IsFunction (value F) where
  hasMonoEmbedding := ⟨fun X => by
    obtain ⟨I, hI, f, hf⟩ := ObjectProperty.HasMonoEmbedding.exists_mono
      (P := RightAcyclic.Bounded F) X
    exact ⟨I, (value_eq_zero_iff F I).mpr hI, f, hf⟩⟩
  biprod_le_max := value_biprod_le F
  shortExact_right_le_max := value_shortExact_le F n hn

theorem tendstoNegInf (n : ℕ) (hn : RightDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex A ℤ) :
    CochainComplex.ShiftedDimension.TendstoNegInf K (value F) := by
  intro N
  refine ⟨N - (n - 1 : ℕ), fun i hi => ?_⟩
  have hbound := value_le_of_vanishes F n hn (K.X i)
  have hfinite : value F (K.X i) ≠ ⊤ := ne_top_of_le_ne_top (by simp) hbound
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfinite
  refine ⟨m, hm.symm, ?_⟩
  rw [← hm] at hbound
  have hmn : m ≤ n - 1 := WithTop.coe_le_coe.mp hbound
  omega

omit [HasDerivedCategory A] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The cycle sequence of an exact cochain complex, with the canonical structure maps. -/
theorem cycles_shortExact (K : CochainComplex A ℤ) (i j : ℤ) (hij : i + 1 = j)
    (hK : K.ExactAt j) :
    (ShortComplex.mk (K.iCycles i) (K.toCycles i j) (by
      apply (cancel_mono (K.iCycles j)).1
      simp)).ShortExact := by
  haveI : Epi (K.toCycles i j) := by
    rw [Preadditive.epi_iff_cancel_zero]
    intro X g hg
    obtain ⟨k, hk⟩ := CokernelCofork.IsColimit.desc'
      (K.homologyIsCokernel i j (by simp; omega)) g hg
    rw [← hk, hK.isZero_homology.eq_of_src k 0, comp_zero]
  refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstance }
  let α : ShortComplex.mk (K.iCycles i) (K.toCycles i j) (by
      apply (cancel_mono (K.iCycles j)).1
      simp) ⟶ ShortComplex.mk (K.iCycles i) (K.d i j) (by simp) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := K.iCycles j, comm₂₃ := by simp }
  rw [ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
  exact ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel i j (by simp; omega))

/-- Finite dimension kills the dimensions of all cycles after finitely many dimension shifts.
The induction is uniform in the degree, so it requires no lower bound on the complex. -/
theorem cycles_value_eq_zero (n : ℕ) (hn : RightDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex.TermsIn ℤ (RightAcyclic.Bounded F)) (hK : K.obj.Acyclic)
    (i : ℤ) : value F (K.obj.cycles i) = 0 := by
  have hbound (k : ℕ) (j : ℤ) :
      value F (K.obj.cycles j) ≤ ((n - 1 - k : ℕ) : WithTop ℕ) := by
    induction k generalizing j with
    | zero => simpa using value_le_of_vanishes F n hn (K.obj.cycles j)
    | succ k ih =>
      have h := value_shortExact_le F n hn
        (cycles_shortExact K.obj (j - 1) j (by omega) (hK j))
      have hterm : value F (K.obj.X (j - 1)) = 0 :=
        (value_eq_zero_iff F _).mpr (K.property _)
      have hstep : value F (K.obj.cycles j) ≤ value F (K.obj.cycles (j - 1)) - 1 := by
        simpa only [hterm, max_eq_left
          (show (0 : WithTop ℕ) ≤ value F (K.obj.cycles (j - 1)) - 1 from zero_le)] using h
      calc
        value F (K.obj.cycles j) ≤ value F (K.obj.cycles (j - 1)) - 1 := hstep
        _ ≤ ((n - 1 - k : ℕ) : WithTop ℕ) - 1 := tsub_le_tsub_right (ih (j - 1)) 1
        _ = ((n - 1 - (k + 1) : ℕ) : WithTop ℕ) := by
          change (WithTop.some (n - 1 - k) - WithTop.some (1 : ℕ) : WithTop ℕ) =
            WithTop.some (n - 1 - (k + 1))
          rw [← WithTop.coe_sub]
          congr 1
  apply le_antisymm _ zero_le
  simpa using hbound (n - 1) i

/-- The degree-zero comparison identifies the long exact sequence with the image under `F`.
Only the first derived object of the left term is needed for right surjectivity. -/
theorem epi_map_g_of_isZero_one {S : ShortComplex A} (hS : S.ShortExact)
    (h₁ : IsZero ((RightDerived.Bounded.degree F 1).obj S.X₁)) : Epi (F.map S.g) := by
  have hT := (RightDerived.Bounded.functor F ⋙ DerivedCategory.Plus.ι).map_distinguished _
    (dimensionShiftTriangle_distinguished hS)
  have hExact := DerivedCategory.HomologySequence.exact₃
    (dimensionShiftValueTriangle F hS) hT 0 1 (by omega)
  haveI : Epi ((RightDerived.Bounded.degree F 0).map S.g) :=
    (ShortComplex.exact_iff_epi _ (h₁.eq_of_tgt _ _)).mp hExact
  have heq := (RightDerived.Bounded.zero F).naturality S.g
  haveI : Epi (F.map S.g ≫ (RightDerived.Bounded.zero F).app S.X₃) := by
    rw [heq]
    infer_instance
  exact (epi_comp_iff_of_isIso (F.map S.g) ((RightDerived.Bounded.zero F).app S.X₃)).mp
    inferInstance

end Dimension

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite cohomological dimension makes `F` preserve exactness of an unbounded
exact complex of right-acyclic objects. This uses only the bounded-derived model. -/
theorem map_acyclic (n : ℕ) (hn : RightDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex.TermsIn ℤ (RightAcyclic.Bounded F)) (hK : K.obj.Acyclic) :
    ((F.mapHomologicalComplex (up ℤ)).obj K.obj).Acyclic := by
  have hcycles (i : ℤ) : RightAcyclic.Bounded F (K.obj.cycles i) :=
    (Dimension.value_eq_zero_iff F _).mp (Dimension.cycles_value_eq_zero F n hn K hK i)
  let L := (F.mapHomologicalComplex (up ℤ)).obj K.obj
  intro i
  let U := ShortComplex.mk (K.obj.iCycles i) (K.obj.d i (i + 1)) (by simp)
  have hU : U.Exact := ShortComplex.exact_of_f_is_kernel _
    (K.obj.cyclesIsKernel i (i + 1) (by simp))
  have hFU : (U.map F).Exact := hU.map_of_mono_of_preservesKernel F inferInstance inferInstance
  have he : Epi (F.map (K.obj.toCycles (i - 1) i)) := by
    exact Dimension.epi_map_g_of_isZero_one F
      (Dimension.cycles_shortExact K.obj (i - 1) i (by omega) (hK i))
      (Dimension.isZero_of_rightAcyclic F _ (hcycles (i - 1)) 1 (by omega))
  rw [HomologicalComplex.exactAt_iff' L (i - 1) i (i + 1) (by simp) (by simp)]
  let α : L.sc' (i - 1) i (i + 1) ⟶ U.map F :=
    { τ₁ := F.map (K.obj.toCycles (i - 1) i)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        symm
        change F.map (K.obj.d (i - 1) i) ≫ 𝟙 _ =
          F.map (K.obj.toCycles (i - 1) i) ≫ F.map (K.obj.iCycles i)
        rw [← F.map_comp, K.obj.toCycles_i, Category.comp_id] }
  haveI := he
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).2 hFU

omit [HasDerivedCategory A] in
set_option backward.defeqAttrib.useBackward true in
/-- The cone criterion for a quasi-isomorphism, independent of derived-functor existence. -/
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

/-- The substantive denominator-inversion step of 07K7, proved by finite dimension
shifts of the cone's cycle sequences, without an unbounded right-derived model. -/
theorem map_quasiIso (n : ℕ) (hn : RightDerived.Bounded.Vanishes.inDegree F n)
    {K L : CochainComplex.TermsIn ℤ (RightAcyclic.Bounded F)}
    (f : K.obj ⟶ L.obj) [QuasiIso f] :
    QuasiIso ((F.mapHomologicalComplex (up ℤ)).map f) := by
  let E := CochainComplex.mappingCone f
  have hE : E.Acyclic := (cone_acyclic_iff_quasiIso f).mpr inferInstance
  have hterms : CochainComplex.termsIn (RightAcyclic.Bounded F) E := by
    intro i
    apply (Dimension.value_eq_zero_iff F _).mp
    have h := Dimension.value_biprod_le F (K.obj.X (i + 1)) (L.obj.X i)
    rw [(Dimension.value_eq_zero_iff F _).mpr (K.property _),
      (Dimension.value_eq_zero_iff F _).mpr (L.property _), max_self] at h
    have e := HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) rfl
    rw [Dimension.value_le_iff] at h
    apply le_antisymm _ zero_le
    rw [Dimension.value_le_iff]
    intro m hm
    exact (h m hm).of_iso ((RightDerived.Bounded.degree F m).mapIso e)
  apply (cone_acyclic_iff_quasiIso _).mp
  intro i
  exact (map_acyclic F n hn ⟨E, hterms⟩ hE i).of_iso
    (CochainComplex.mappingCone.mapHomologicalComplexIso f F)

/-- Stacks 07K7 (3): every cochain complex maps by a quasi-isomorphism to a complex of bounded
right-acyclic objects under the finite-dimensionality hypothesis. -/
@[stacks 07K7]
theorem existsQuasiIsoTo
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex A ℤ) :
    ∃ (L : CochainComplex.TermsIn ℤ (RightAcyclic.Bounded F))
      (α : K ⟶ L.obj), QuasiIso α := by
  letI := Dimension.isFunction F n h_n
  obtain ⟨L, α, hα, hL⟩ := CochainComplex.ShiftedDimension.TendstoNegInf.existsQuasiIso_zero
    (Dimension.tendstoNegInf F n h_n K)
  exact ⟨⟨L, fun i => (Dimension.value_eq_zero_iff F (L.X i)).mp (hL i)⟩, α, hα⟩

/-- Stacks 07K7 (2): a complex of bounded right-acyclic objects computes the unbounded right
derived value under the finite-dimensionality hypothesis. -/
@[stacks 07K7]
theorem computesAt
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex.TermsIn ℤ (RightAcyclic.Bounded F)) :
    RightDerived.ComputesAt (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ))
      ((HomotopyCategory.quotient A (up ℤ)).obj K.obj) := by
  apply RightDerived.ComputesAt.of_denominator_refinements
    (Functor.Homotopy.toDerived F) (HomotopyCategory.quasiIso A (up ℤ))
  intro Y s hs
  obtain ⟨L, α, hα⟩ := existsQuasiIsoTo F n h_n Y.as
  let t : Y ⟶ (HomotopyCategory.quotient A (up ℤ)).obj L.obj :=
    (HomotopyCategory.quotient A (up ℤ)).map α
  have ht : HomotopyCategory.quasiIso A (up ℤ) t := by
    apply (HomotopyCategory.quotient_map_mem_quasiIso_iff α).mpr
    exact (HomologicalComplex.mem_quasiIso_iff α).mpr hα
  refine ⟨_, t, ht, ?_⟩
  obtain ⟨f, hf⟩ := (HomotopyCategory.quotient A (up ℤ)).map_surjective (s ≫ t)
  haveI : QuasiIso f := by
    apply (HomologicalComplex.mem_quasiIso_iff f).mp
    apply (HomotopyCategory.quotient_map_mem_quasiIso_iff f).mp
    rw [hf]
    exact (HomotopyCategory.quasiIso A (up ℤ)).comp_mem _ _ hs ht
  haveI := map_quasiIso F n h_n (K := K) (L := L) f
  rw [← hf]
  dsimp only [Functor.Homotopy.toDerived, Functor.comp_map]
  rw [Functor.mapHomotopyCategory_map]
  apply Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso B (up ℤ))
  apply (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
  exact (HomologicalComplex.mem_quasiIso_iff _).mpr inferInstance

end Termwise

/-- Stacks 07K7 (1): enough bounded right-acyclic objects and vanishing of one bounded-derived
degree make the unbounded right derived functor source-defined everywhere. -/
@[stacks 07K7]
theorem everywhereDefined_of_vanishes
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n) :
    RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ)) := by
  refine ⟨fun K => ?_⟩
  obtain ⟨L, α, hα⟩ := Termwise.existsQuasiIsoTo F n h_n K.as
  have hL := Termwise.computesAt F n h_n L
  have hquot : HomotopyCategory.quasiIso A (up ℤ)
      ((HomotopyCategory.quotient A (up ℤ)).map α) := by
    simpa only [HomotopyCategory.quotient_map_mem_quasiIso_iff,
      HomologicalComplex.mem_quasiIso_iff] using hα
  exact (RightDerived.DefinedAt.iff_of_mem
    (Functor.Homotopy.toDerived F) (HomotopyCategory.quasiIso A (up ℤ))
    ((HomotopyCategory.quotient A (up ℤ)).map α) hquot).2 hL.toDefinedAt

namespace Termwise

/-- A termwise right-acyclic complex computes the value of the supplied right-derived
model via its specified unit. Finite-dimensional source-definedness supplies the pointwise
Kan-extension property needed here; the global universal property alone is not used as a
substitute for that property. -/
theorem unit_isIso
    (RF : DerivedCategory A ⥤ DerivedCategory B)
    (η : Functor.Homotopy.toDerived F ⟶
      (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ RF)
    [hRF : RF.IsRightDerivedFunctor η (HomotopyCategory.quasiIso A (up ℤ))]
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (K : CochainComplex.TermsIn ℤ (RightAcyclic.Bounded F)) :
    IsIso (η.app ((HomotopyCategory.quotient A (up ℤ)).obj K.obj)) := by
  letI := everywhereDefined_of_vanishes F n h_n
  exact RightDerived.ComputesAt.isIso_app
    (Functor.Homotopy.toDerived F) (HomotopyCategory.quasiIso A (up ℤ))
    DerivedCategory.Qh RF η _ (computesAt F n h_n K) hRF
    ⟨Functor.isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor
      RF η (HomotopyCategory.quasiIso A (up ℤ)) _⟩

end Termwise

end CategoryTheory.Functor.RightAcyclic.Unbounded
