module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Existence
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Data.ENat.Lattice
public import ReasLib.CategoryTheory.Abelian.CohomologicalDimension
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Canonical Bounded-Above Left Derived Functor

This file provides the bounded-above counterpart of the canonical bounded-below right-derived
API: the degree-zero embedding, the total left derived functor, its degree functors, and the
resolution-independent degreewise vanishing predicate.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open CategoryTheory.Pretriangulated

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.LeftDerived.Bounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]

/-- Enough bounded left-acyclic objects canonically provide the bounded-above left derived
functor required by the degree API. -/
@[stacks 05TA]
noncomputable instance hasDerived
    [ObjectProperty.HasEpiCover (fun object : A => LeftDerived.ComputesAt F.toBoundedAboveDerived
      (HomotopyCategory.Minus.quasiIso A)
      ((HomotopyCategory.Minus.singleFunctor A 0).obj object))] :
    F.toBoundedAboveDerived.HasLeftDerivedFunctor
      (HomotopyCategory.Minus.quasiIso A) :=
  LeftAcyclic.Bounded.hasDerived F

/-- The canonical bounded-above left derived functor of `F`. -/
@[stacks 015A]
abbrev functor
    [F.toBoundedAboveDerived.HasLeftDerivedFunctor
      (HomotopyCategory.Minus.quasiIso A)] :
    DerivedCategory.Minus A ⥤ DerivedCategory.Minus B :=
  F.toBoundedAboveDerived.totalLeftDerived
    (DerivedCategory.Minus.Qh A)
    (HomotopyCategory.Minus.quasiIso A)

/-- The canonical localization counit of the bounded-above left derived
functor. -/
@[stacks 015A]
noncomputable abbrev counit
    [F.toBoundedAboveDerived.HasLeftDerivedFunctor
      (HomotopyCategory.Minus.quasiIso A)] :
    DerivedCategory.Minus.Qh A ⋙ functor F ⟶
      F.toBoundedAboveDerived :=
  F.toBoundedAboveDerived.totalLeftDerivedCounit
    (DerivedCategory.Minus.Qh A)
    (HomotopyCategory.Minus.quasiIso A)

/-- The degree-`i` functor of the canonical bounded-above left derived functor. -/
@[stacks 015A]
abbrev degree
    [F.toBoundedAboveDerived.HasLeftDerivedFunctor
      (HomotopyCategory.Minus.quasiIso A)]
    (i : ℤ) : A ⥤ B :=
  LeftDerived.degree (functor F) i

/-- The homological degree `n` of the canonical bounded-above left derived
functor, i.e. its cohomology in degree `-n`. -/
@[stacks 015A]
abbrev homologicalDegree
    [F.toBoundedAboveDerived.HasLeftDerivedFunctor
      (HomotopyCategory.Minus.quasiIso A)]
    (n : ℕ) : A ⥤ B :=
  LeftDerived.homologicalDegree (functor F) n

/-- The canonical comparison from the zeroth left-derived functor to the
underived functor. -/
@[stacks 015A]
noncomputable abbrev zero
    [F.toBoundedAboveDerived.HasLeftDerivedFunctor
      (HomotopyCategory.Minus.quasiIso A)] :
    degree F 0 ⟶ F :=
  LeftDerived.zero F (functor F) (counit F)

namespace Vanishes

/-- The canonical bounded-above left-derived functor vanishes in homological degree `n`. -/
@[stacks 07K8]
abbrev inDegree
    [F.toBoundedAboveDerived.HasLeftDerivedFunctor
      (HomotopyCategory.Minus.quasiIso A)]
    (n : ℕ) : Prop :=
  IsZero (homologicalDegree F n)

/-- Degreewise vanishing of the bounded-above left derived functor is equivalent to objectwise
vanishing. -/
@[stacks 07K8]
theorem inDegree_iff
    [F.toBoundedAboveDerived.HasLeftDerivedFunctor
      (HomotopyCategory.Minus.quasiIso A)]
    (n : ℕ) :
    inDegree F n ↔
      ∀ X : A, IsZero ((homologicalDegree F n).obj X) :=
  ⟨fun h X => h.obj X, fun h => Functor.isZero (homologicalDegree F n) h⟩

end Vanishes

section DimensionShift

variable [(LeftAcyclic.Bounded F).HasEpiCover]

/-- A bounded left-acyclic object has no strictly positive homological derived degrees. -/
theorem homologicalDegree.isZero_of_leftAcyclic (X : A) (hX : LeftAcyclic.Bounded F X)
    (n : ℕ) (hn : 0 < n) : IsZero ((homologicalDegree F n).obj X) := by
  let K := (HomotopyCategory.Minus.singleFunctor A 0).obj X
  have hε : IsIso ((counit F).app K) :=
    (LeftDerived.ComputesAt.iff_of_isLocalization F.toBoundedAboveDerived
      (HomotopyCategory.Minus.quasiIso A) K (DerivedCategory.Minus.Qh A)).mp hX
  let e : DerivedCategory.Minus.ι.obj
        ((functor F).obj ((DerivedCategory.Minus.singleFunctor A 0).obj X)) ≅
      (DerivedCategory.singleFunctor B 0).obj (F.obj X) :=
    (functor F ⋙ DerivedCategory.Minus.ι).mapIso
        ((DerivedCategory.Minus.singleFunctor.fromHomotopy.iso A 0).app X).symm ≪≫
      DerivedCategory.Minus.ι.mapIso (@asIso _ _ _ _ ((counit F).app K) hε) ≪≫
      (toBoundedAboveDerived.singleIso F 0).app X
  exact (DerivedCategory.isZero_of_isGE
    ((DerivedCategory.singleFunctor B 0).obj (F.obj X)) 0 (-(n : ℤ)) (by omega)).of_iso
      ((DerivedCategory.homologyFunctor B (-(n : ℤ))).mapIso e)

namespace Vanishes

set_option backward.isDefEq.respectTransparency false in
/-- The long exact sequence shifts vanishing across an acyclic middle object. Only its
successor degree must vanish, so the statement also applies at `n = 0`. -/
theorem isZero_succ_of_shortExact {S : ShortComplex A} (hS : S.ShortExact)
    (hP : LeftAcyclic.Bounded F S.X₂) (n : ℕ)
    (hK : IsZero ((homologicalDegree F n).obj S.X₁)) :
    IsZero ((homologicalDegree F (n + 1)).obj S.X₃) := by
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
    have he := Iso.inv_hom_id_app
      ((DerivedCategory.Minus.ι : DerivedCategory.Minus A ⥤ DerivedCategory A).commShiftIso
        (1 : ℤ)) ((DerivedCategory.Minus.singleFunctor A 0).obj S.X₁)
    erw [Category.assoc, he, Category.comp_id]
    exact hS.singleTriangle_distinguished
  have hExact := DerivedCategory.HomologySequence.exact₃
    (((functor F ⋙ DerivedCategory.Minus.ι).mapTriangle).obj T)
    ((functor F ⋙ DerivedCategory.Minus.ι).map_distinguished T hT)
    (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega)
  exact hExact.isZero_X₂
    ((homologicalDegree.isZero_of_leftAcyclic F S.X₂ hP (n + 1) (by omega)).eq_of_src _ _)
    (hK.eq_of_tgt _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The kernel direction of the long exact sequence: vanishing in degree `n + 1`
on the quotient and in degree `n` on the middle term implies degree-`n` vanishing
on the kernel. -/
theorem isZero_of_shortExact {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ)
    (hR : IsZero ((homologicalDegree F (n + 1)).obj S.X₃))
    (hM : IsZero ((homologicalDegree F n).obj S.X₂)) :
    IsZero ((homologicalDegree F n).obj S.X₁) := by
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
    have he := Iso.inv_hom_id_app
      ((DerivedCategory.Minus.ι : DerivedCategory.Minus A ⥤ DerivedCategory A).commShiftIso
        (1 : ℤ)) ((DerivedCategory.Minus.singleFunctor A 0).obj S.X₁)
    erw [Category.assoc, he, Category.comp_id]
    exact hS.singleTriangle_distinguished
  have hExact := DerivedCategory.HomologySequence.exact₁
    (((functor F ⋙ DerivedCategory.Minus.ι).mapTriangle).obj T)
    ((functor F ⋙ DerivedCategory.Minus.ι).map_distinguished T hT)
    (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega)
  exact hExact.isZero_X₂ (hR.eq_of_src _ _) (hM.eq_of_tgt _ _)

/-- Stacks 07K8: an epi cover by an acyclic object gives the successor step. -/
@[stacks 07K8]
theorem inDegree_succ (n : ℕ) (h_n : inDegree F n) : inDegree F (n + 1) := by
  apply Functor.isZero
  intro X
  obtain ⟨P, hP, f, hf⟩ := ObjectProperty.HasEpiCover.exists_epi
    (P := LeftAcyclic.Bounded F) X
  letI := hf
  let S : ShortComplex A := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact := { exact := S.exact_of_f_is_kernel (kernelIsKernel f) }
  exact isZero_succ_of_shortExact F hS hP n (h_n.obj _)

/-- Stacks 07K8: vanishing in one homological degree propagates to every higher degree,
including when the initial degree is zero. -/
@[stacks 07K8]
theorem inDegree_of_le (n : ℕ) (h_n : inDegree F n) (m : ℕ) (hnm : n ≤ m) :
    inDegree F m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => simpa using h_n
  | succ k ih => simpa [Nat.add_assoc] using inDegree_succ F (n + k) ih

end Vanishes

end DimensionShift

section HomologicalDimension

variable [F.toBoundedAboveDerived.HasLeftDerivedFunctor
  (HomotopyCategory.Minus.quasiIso A)]

/-- The supremum of the nonvanishing homological degrees, with zero included by default.
This is a numerical definition, not a choice of a bound or a resolution. -/
noncomputable def homologicalDimension (X : A) : WithTop ℕ := by
  classical
  exact ⨆ n : ℕ, if IsZero ((homologicalDegree F n).obj X) then 0 else (n : WithTop ℕ)

/-- A bound on the numerical dimension is exactly vanishing in all larger degrees. -/
theorem homologicalDimension_le_iff (X : A) (d : WithTop ℕ) :
    homologicalDimension F X ≤ d ↔
      ∀ n : ℕ, d < (n : WithTop ℕ) → IsZero ((homologicalDegree F n).obj X) := by
  classical
  rw [homologicalDimension, iSup_le_iff]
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

/-- The numerical zero locus is precisely positive homological vanishing. -/
theorem homologicalDimension_eq_zero_iff (X : A) :
    homologicalDimension F X = 0 ↔
      ∀ n : ℕ, 0 < n → IsZero ((homologicalDegree F n).obj X) := by
  rw [← le_zero_iff, homologicalDimension_le_iff]
  simp

end HomologicalDimension

section FiniteHomologicalDimension

variable [(LeftAcyclic.Bounded F).HasEpiCover]

/-- A bounded left-acyclic object lies in the numerical zero locus. -/
theorem homologicalDimension_eq_zero_of_leftAcyclic (X : A)
    (hX : LeftAcyclic.Bounded F X) : homologicalDimension F X = 0 := by
  rw [homologicalDimension_eq_zero_iff]
  exact homologicalDegree.isZero_of_leftAcyclic F X hX

/-- Vanishing of a single degree gives a uniform finite dimension bound.
The statement includes `n = 0`. -/
theorem homologicalDimension_le_of_vanishes (n : ℕ) (hn : Vanishes.inDegree F n)
    (X : A) : homologicalDimension F X ≤ ((n - 1 : ℕ) : WithTop ℕ) := by
  rw [homologicalDimension_le_iff]
  intro m hm
  have hnm : n ≤ m := by
    have : n - 1 < m := by exact_mod_cast hm
    omega
  exact (Vanishes.inDegree_of_le F n hn m hnm).obj X

/-- The numerical dimensions are finite under the single-degree vanishing criterion. -/
theorem homologicalDimension_ne_top_of_vanishes (n : ℕ) (hn : Vanishes.inDegree F n)
    (X : A) : homologicalDimension F X ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (homologicalDimension_le_of_vanishes F n hn X)

/-- The numerical zero locus admits epi covers by the original bounded left-acyclic objects. -/
theorem homologicalDimension_hasEpiCover :
    ObjectProperty.HasEpiCover
      (CohomologicalDimension.zeroLocus (homologicalDimension F)) := by
  constructor
  intro X
  obtain ⟨P, hP, π, hπ⟩ := ObjectProperty.HasEpiCover.exists_epi
    (P := LeftAcyclic.Bounded F) X
  exact ⟨P, homologicalDimension_eq_zero_of_leftAcyclic F P hP, π, hπ⟩

/-- Derived degrees preserve biproducts, so the numerical dimension satisfies the maximum
estimate. -/
theorem homologicalDimension_biprod_le (X Y : A) :
    homologicalDimension F (X ⊞ Y) ≤
      max (homologicalDimension F X) (homologicalDimension F Y) := by
  rw [homologicalDimension_le_iff]
  intro n hn
  have hX := (homologicalDimension_le_iff F X (homologicalDimension F X)).mp le_rfl n
    (lt_of_le_of_lt (le_max_left _ _) hn)
  have hY := (homologicalDimension_le_iff F Y (homologicalDimension F Y)).mp le_rfl n
    (lt_of_le_of_lt (le_max_right _ _) hn)
  letI : (DerivedCategory.Minus.singleFunctor A 0 ⋙ DerivedCategory.Minus.ι).Additive :=
    (Functor.additive_iff_of_iso (DerivedCategory.Minus.singleFunctorιIso A 0)).mpr
      inferInstance
  letI : (DerivedCategory.Minus.singleFunctor A 0).Additive :=
    Functor.additive_of_comp_faithful _ DerivedCategory.Minus.ι
  letI : (homologicalDegree F n).Additive := by
    dsimp only [homologicalDegree, LeftDerived.homologicalDegree, degree, LeftDerived.degree]
    infer_instance
  have hfst : (homologicalDegree F n).map (biprod.fst : X ⊞ Y ⟶ X) = 0 :=
    hX.eq_of_tgt _ _
  have hsnd : (homologicalDegree F n).map (biprod.snd : X ⊞ Y ⟶ Y) = 0 :=
    hY.eq_of_tgt _ _
  rw [IsZero.iff_id_eq_zero]
  have h := congrArg (homologicalDegree F n).map (biprod.total (X := X) (Y := Y))
  simpa only [Functor.map_add, Functor.map_comp, Functor.map_id,
    hfst, hsnd, zero_comp, zero_add] using h.symm

/-- The finite homological dimension lowers on kernels, with the quotient in the predecessor
term of the maximum. -/
theorem homologicalDimension_shortExact_left_le (n : ℕ) (hn : Vanishes.inDegree F n)
    {S : ShortComplex A} (hS : S.ShortExact) :
    homologicalDimension F S.X₁ ≤
      max (homologicalDimension F S.X₃ - 1) (homologicalDimension F S.X₂) := by
  rw [homologicalDimension_le_iff]
  intro m hm
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
    (homologicalDimension_ne_top_of_vanishes F n hn S.X₃)
  have hrm : r - 1 < m := by
    have h := lt_of_le_of_lt (le_max_left _ _) hm
    rw [← hr] at h
    change (WithTop.some r - WithTop.some (1 : ℕ) : WithTop ℕ) < WithTop.some m at h
    rw [← WithTop.coe_sub] at h
    exact WithTop.coe_lt_coe.mp h
  have hR := (homologicalDimension_le_iff F S.X₃
    (homologicalDimension F S.X₃)).mp le_rfl (m + 1) (by
      rw [← hr]
      exact WithTop.coe_lt_coe.mpr (show r < m + 1 by omega))
  have hM := (homologicalDimension_le_iff F S.X₂
    (homologicalDimension F S.X₂)).mp le_rfl m
    (lt_of_le_of_lt (le_max_right _ _) hm)
  exact Vanishes.isZero_of_shortExact F hS m hR hM

/-- Single-degree vanishing produces the epi/kernel dimension criterion for left resolutions. -/
theorem homologicalDimension_isHomologicalFunction (n : ℕ) (hn : Vanishes.inDegree F n) :
    CohomologicalDimension.IsHomologicalFunction (homologicalDimension F) where
  hasEpiCover := homologicalDimension_hasEpiCover F
  biprod_le_max := homologicalDimension_biprod_le F
  shortExact_left_le_max := homologicalDimension_shortExact_left_le F n hn

end FiniteHomologicalDimension

end CategoryTheory.Functor.LeftDerived.Bounded
