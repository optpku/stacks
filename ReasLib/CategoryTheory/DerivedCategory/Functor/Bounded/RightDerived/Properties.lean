module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Model.Right
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Basic Properties of Bounded-Below Right Derived Functors

This leaf contains the degree bounds and degree-zero exactness consequences of
a chosen bounded-below right derived functor, and dimension shifting along the
canonical short-exact-sequence triangles.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open CategoryTheory.Pretriangulated

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RightDerived.Bounded.Denominator

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {X : A} {K : CochainComplex A ℤ}
  (s : (HomologicalComplex.single A (up ℤ) 0).obj X ⟶ K)

/-- The actual augmentation followed by the first differential. -/
def augmentation : ShortComplex A :=
  ShortComplex.mk ((HomologicalComplex.singleObjXSelf (up ℤ) 0 X).inv ≫ s.f 0)
    (K.d 0 1) (by
      rw [Category.assoc, s.comm 0 1]
      change (HomologicalComplex.singleObjXSelf (up ℤ) 0 X).inv ≫ (0 ≫ s.f 1) = 0
      simp only [zero_comp, comp_zero])

/-- A quasi-isomorphism from `X[0]` into a strictly nonnegative complex gives
`0 → X → K⁰ → K¹` exact. Only the degree-zero quasi-isomorphism is needed. -/
theorem augmentation_exact_and_mono [K.IsStrictlyGE 0]
    [_root_.QuasiIsoAt s 0] :
    (augmentation s).Exact ∧ Mono (augmentation s).f := by
  let φ := (HomologicalComplex.shortComplexFunctor' A (up ℤ) (-1) 0 1).map s
  have hφ : ShortComplex.QuasiIso φ :=
    (quasiIsoAt_iff' s (-1) 0 1 (by simp) (by simp)).mp
      inferInstance
  have h := (ShortComplex.quasiIso_iff_of_zeros φ
    (by rfl)
    (by rfl)
    ((K.isZero_of_isStrictlyGE 0 (-1) (by omega)).eq_of_src _ _)).mp hφ
  let e := ShortComplex.isoMk
    (HomologicalComplex.singleObjXSelf (up ℤ) 0 X)
    (Iso.refl (K.X 0)) (Iso.refl (K.X 1))
    (S₁ := ShortComplex.mk (s.f 0) (K.d 0 1)
      (by
        have h := s.comm 0 1
        change s.f 0 ≫ K.d 0 1 = 0 ≫ s.f 1 at h
        simpa only [zero_comp] using h))
    (S₂ := augmentation s) (by simp [augmentation, Category.assoc]) (by simp [augmentation])
  exact (ShortComplex.exact_and_mono_f_iff_of_iso e).mp h

/-- Applied to an actual homotopy denominator, every chain representative of its
augmentation is monic and exact when its target is strictly nonnegative. -/
theorem augmentation_exact_and_mono_of_denominator (s : System X)
    (hs : nonnegative X s)
    (f : (HomologicalComplex.single A (up ℤ) 0).obj X ⟶ s.right.obj.as)
    (hf : (HomotopyCategory.quotient A (up ℤ)).map f = s.hom.hom) :
    (augmentation f).Exact ∧ Mono (augmentation f).f := by
  haveI : CochainComplex.IsStrictlyGE s.right.obj.as 0 := hs
  haveI : _root_.QuasiIso f := by
    apply (HomotopyCategory.quotient_map_mem_quasiIso_iff f).mp
    rw [hf]
    exact (HomotopyCategory.Plus.quasiIso_iff A s.hom).mp s.prop
  exact augmentation_exact_and_mono f

set_option backward.isDefEq.respectTransparency false in
/-- A left exact additive functor preserves the degree-zero quasi-isomorphism of an
augmentation into a strictly nonnegative complex. -/
theorem map_quasiIsoAt_zero
    {B : Type u₂} [Category.{v₂} B] [Abelian B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [K.IsStrictlyGE 0] [_root_.QuasiIsoAt s 0] :
    _root_.QuasiIsoAt ((F.mapHomologicalComplex (up ℤ)).map s) 0 := by
  let φ := (HomologicalComplex.shortComplexFunctor' A (up ℤ) (-1) 0 1).map s
  have hφ : ShortComplex.QuasiIso φ :=
    (quasiIsoAt_iff' s (-1) 0 1 (by simp) (by simp)).mp inferInstance
  have h := (ShortComplex.quasiIso_iff_of_zeros φ
    (by rfl) (by rfl)
    ((K.isZero_of_isStrictlyGE 0 (-1) (by omega)).eq_of_src _ _)).mp hφ
  let S := ShortComplex.mk (s.f 0) (K.d 0 1) (by
    have hs := s.comm 0 1
    change s.f 0 ≫ K.d 0 1 = 0 ≫ s.f 1 at hs
    simpa only [zero_comp] using hs)
  have hS : S.Exact := h.1
  haveI : Mono S.f := h.2
  have hm : (S.map F).Exact ∧ Mono (F.map S.f) :=
    (ShortComplex.exact_and_mono_f_iff_f_is_kernel (S := S.map F)).2
      ⟨KernelFork.mapIsLimit _ hS.fIsKernel F⟩
  rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)]
  apply (ShortComplex.quasiIso_iff_of_zeros _ ?_ ?_ ?_).2
  · exact hm
  · change F.map _ = 0
    rw [HomologicalComplex.single_obj_d, F.map_zero]
  · change F.map _ = 0
    rw [HomologicalComplex.single_obj_d, F.map_zero]
  · change F.map (K.d (-1) 0) = 0
    rw [(K.isZero_of_isStrictlyGE 0 (-1) (by omega)).eq_of_src (K.d (-1) 0) 0,
      F.map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- On a nonnegative denominator, the actual induced map on degree-zero homology is
invertible for a left exact functor. -/
theorem homology_map_isIso_of_nonnegative
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w} B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (X : A) (U : System X) (hU : nonnegative X U) :
    IsIso ((F.toBoundedBelowDerived ⋙ DerivedCategory.Plus.homologyFunctor B 0).map
      U.hom) := by
  obtain ⟨f, hf⟩ := (HomotopyCategory.quotient A (up ℤ)).map_surjective U.hom.hom
  haveI : _root_.QuasiIso f := by
    apply (HomotopyCategory.quotient_map_mem_quasiIso_iff f).mp
    rw [hf]
    exact (HomotopyCategory.Plus.quasiIso_iff A U.hom).mp U.prop
  haveI : CochainComplex.IsStrictlyGE U.right.obj.as 0 := hU
  have hzero := map_quasiIsoAt_zero (K := U.right.obj.as) f F
  change IsIso ((F.mapHomotopyCategory (up ℤ) ⋙ DerivedCategory.Qh ⋙
    DerivedCategory.homologyFunctor B 0).map U.hom.hom)
  rw [NatIso.isIso_map_iff
    (Functor.isoWhiskerLeft (F.mapHomotopyCategory (up ℤ))
      (DerivedCategory.homologyFunctorFactorsh B 0)) U.hom.hom]
  rw [← hf]
  change IsIso (((HomotopyCategory.quotient B (up ℤ)) ⋙
    HomotopyCategory.homologyFunctor B (up ℤ) 0).map
      ((F.mapHomologicalComplex (up ℤ)).map f))
  rw [NatIso.isIso_map_iff (HomotopyCategory.homologyFunctorFactors B (up ℤ) 0)]
  exact (quasiIsoAt_iff_isIso_homologyMap _ 0).mp hzero

end CategoryTheory.Functor.RightDerived.Bounded.Denominator

namespace CategoryTheory

namespace Functor

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} 𝒜] [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive]
  (RF : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory.Plus ℬ)
  (α : F.toBoundedBelowDerived ⟶ DerivedCategory.Plus.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso 𝒜)]

namespace RightDerived.Bounded.Vanishes

/-- The canonical short-exact-sequence triangle, retained in the bounded-below category. -/
noncomputable def dimensionShiftTriangle {S : ShortComplex 𝒜} (hS : S.ShortExact) :
    Triangle (DerivedCategory.Plus 𝒜) :=
  Triangle.mk ((DerivedCategory.Plus.singleFunctor 𝒜 0).map S.f)
    ((DerivedCategory.Plus.singleFunctor 𝒜 0).map S.g)
    (ObjectProperty.homMk (hS.singleδ ≫
      ((DerivedCategory.Plus.ι : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory 𝒜).commShiftIso
        (1 : ℤ)).inv.app ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj S.X₁)))

set_option backward.isDefEq.respectTransparency false in
/-- The single-object short-exact-sequence triangle is distinguished. -/
theorem dimensionShiftTriangle_distinguished {S : ShortComplex 𝒜} (hS : S.ShortExact) :
    dimensionShiftTriangle hS ∈ distTriang (DerivedCategory.Plus 𝒜) := by
  apply (DerivedCategory.Plus.ι.map_distinguished_iff _).mp
  change Triangle.mk ((DerivedCategory.singleFunctor 𝒜 0).map S.f)
    ((DerivedCategory.singleFunctor 𝒜 0).map S.g)
    ((hS.singleδ ≫
      ((DerivedCategory.Plus.ι : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory 𝒜).commShiftIso
        (1 : ℤ)).inv.app ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj S.X₁)) ≫
      ((DerivedCategory.Plus.ι : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory 𝒜).commShiftIso
        (1 : ℤ)).hom.app ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj S.X₁)) ∈ _
  have he := Iso.inv_hom_id_app
    ((DerivedCategory.Plus.ι : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory 𝒜).commShiftIso
      (1 : ℤ)) ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj S.X₁)
  erw [Category.assoc, he, Category.comp_id]
  exact hS.singleTriangle_distinguished

end RightDerived.Bounded.Vanishes

namespace RightDerived.degree

include F α

/-- Stacks 05TD (1): a bounded-below right derived functor has no negative
cohomological degrees on degree-zero objects. -/
@[stacks 05TD]
theorem isZero_of_neg
    (i : ℤ) (hi : i < 0) :
    IsZero (Functor.RightDerived.degree RF i) := sorry

end RightDerived.degree

include F α

set_option backward.isDefEq.respectTransparency false in
/-- Stacks 05TD (2): degree zero of an everywhere source-defined bounded-below right
derived functor is left exact. -/
@[stacks 05TD]
theorem RightDerived.zero.preservesFiniteLimits
    [Functor.RightDerived.EverywhereDefined F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso 𝒜)] :
    PreservesFiniteLimits (Functor.RightDerived.degree RF 0) := by
  let G := RightDerived.Bounded.functor F
  let e : G ≅ RF := Functor.rightDerivedUnique G RF
    (RightDerived.Bounded.unit F) α (HomotopyCategory.Plus.quasiIso 𝒜)
  haveI : PreservesFiniteLimits (Functor.RightDerived.degree G 0) := by
    apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2
    intro S hS
    let T := ((G ⋙ DerivedCategory.Plus.ι).mapTriangle).obj
      (RightDerived.Bounded.Vanishes.dimensionShiftTriangle hS)
    have hT : T ∈ distTriang (DerivedCategory ℬ) :=
      (G ⋙ DerivedCategory.Plus.ι).map_distinguished _
        (RightDerived.Bounded.Vanishes.dimensionShiftTriangle_distinguished hS)
    refine ⟨DerivedCategory.HomologySequence.exact₂ T hT 0, ?_⟩
    apply (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff
      T hT (-1) 0 (by decide)).2
    exact ((RightDerived.degree.isZero_of_neg F G
      (RightDerived.Bounded.unit F) (-1) (by decide)).obj S.X₃).eq_of_src _ _
  exact preservesFiniteLimits_of_natIso
    (Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor 𝒜 0)
      (Functor.isoWhiskerRight e (DerivedCategory.Plus.homologyFunctor ℬ 0)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Stacks 05TD (3), the left-exact case: the specified canonical degree-zero comparison
is invertible. Source-definedness retains the essentially constant presentation used in the
proof; existence of a global Kan-extension model alone is not used as a substitute. -/
@[stacks 05TD]
theorem RightDerived.zero.isIso_of_preservesFiniteLimits [PreservesFiniteLimits F]
    [Functor.RightDerived.EverywhereDefined F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso 𝒜)] :
    IsIso (Functor.RightDerived.zero F RF α) := by
  haveI (X : 𝒜) : IsIso ((Functor.RightDerived.zero F RF α).app X) := by
    haveI : IsIso ((DerivedCategory.Plus.homologyFunctor ℬ 0).map
        (α.app ((HomotopyCategory.Plus.singleFunctor 𝒜 0).obj X))) := by
      apply RightDerived.Value.modelIso.isIso_map_unit_of_refinements_of_isLocalization
        F.toBoundedBelowDerived (HomotopyCategory.Plus.quasiIso 𝒜)
        DerivedCategory.Plus.Qh RF α (DerivedCategory.Plus.homologyFunctor ℬ 0)
        ((HomotopyCategory.Plus.singleFunctor 𝒜 0).obj X)
      intro U
      exact ⟨RightDerived.Bounded.Denominator.truncate X U,
        RightDerived.Bounded.Denominator.toTruncate X U,
        RightDerived.Bounded.Denominator.homology_map_isIso_of_nonnegative F X _
          (RightDerived.Bounded.Denominator.truncate_nonnegative X U)⟩
    change IsIso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso ℬ 0).inv.app (F.obj X) ≫
        (DerivedCategory.homologyFunctor ℬ 0).map
          ((toBoundedBelowDerived.singleIso F 0).inv.app X ≫
            DerivedCategory.Plus.ι.map
              (α.app ((HomotopyCategory.Plus.singleFunctor 𝒜 0).obj X))) ≫
        (RF ⋙ DerivedCategory.Plus.homologyFunctor ℬ 0).map
          ((DerivedCategory.Plus.singleFunctor.fromHomotopy.iso 𝒜 0).hom.app X))
    rw [Functor.map_comp]
    haveI : IsIso ((DerivedCategory.homologyFunctor ℬ 0).map
        (DerivedCategory.Plus.ι.map
          (α.app ((HomotopyCategory.Plus.singleFunctor 𝒜 0).obj X)))) :=
      (inferInstance : IsIso ((DerivedCategory.Plus.homologyFunctor ℬ 0).map
        (α.app ((HomotopyCategory.Plus.singleFunctor 𝒜 0).obj X))))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- If the specified degree-zero comparison is invertible, left exactness
of the zeroth derived functor transfers to the original functor. -/
theorem RightDerived.zero.preservesFiniteLimits_of_isIso
    [Functor.RightDerived.EverywhereDefined F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso 𝒜)]
    [IsIso (Functor.RightDerived.zero F RF α)] : PreservesFiniteLimits F := by
  letI := RightDerived.zero.preservesFiniteLimits F RF α
  exact preservesFiniteLimits_of_natIso (asIso (Functor.RightDerived.zero F RF α)).symm

/-- Stacks 05TD (3): the degree-zero comparison is invertible exactly when
the original additive functor is left exact. -/
@[stacks 05TD]
theorem RightDerived.zero.isIso_iff_preservesFiniteLimits
    [Functor.RightDerived.EverywhereDefined F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso 𝒜)] :
    IsIso (Functor.RightDerived.zero F RF α) ↔ PreservesFiniteLimits F := by
  constructor
  · intro h
    letI := h
    exact RightDerived.zero.preservesFiniteLimits_of_isIso F RF α
  · intro h
    letI := h
    exact RightDerived.zero.isIso_of_preservesFiniteLimits F RF α

omit α

namespace RightDerived.Bounded

variable [F.toBoundedBelowDerived.HasRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso 𝒜)]

/-- The canonical bounded-below right-derived functor has no negative
cohomological degrees. -/
@[stacks 05TD]
theorem degree.isZero_of_neg (i : ℤ) (hi : i < 0) :
    IsZero (degree F i) :=
  Functor.RightDerived.degree.isZero_of_neg F (functor F) (unit F) i hi

namespace degree

variable [HasInjectiveResolutions 𝒜] [PreservesFiniteLimits F]

/-- In nonnegative degree, the canonical bounded-below right-derived functor agrees with the
ordinary injective-resolution right-derived functor. -/
@[stacks 015A "bounded and ordinary right-derived degree comparison"]
theorem isIsomorphic_rightDerived (n : ℕ) :
    IsIsomorphic (degree F (Int.ofNat n)) (F.rightDerived n) := sorry

end degree

section EverywhereDefined

variable [Functor.RightDerived.EverywhereDefined F.toBoundedBelowDerived
  (HomotopyCategory.Plus.quasiIso 𝒜)]

/-- Degree zero of the canonical bounded-below right-derived functor is left
exact. -/
@[stacks 05TD]
theorem zero.preservesFiniteLimits :
    PreservesFiniteLimits (degree F 0) :=
  Functor.RightDerived.zero.preservesFiniteLimits F (functor F) (unit F)

/-- Degree zero of the canonical bounded-below right-derived functor is left exact as a
typeclass instance. -/
@[stacks 05TD "canonical bounded right-derived degree-zero instance"]
instance degree.preservesFiniteLimits : PreservesFiniteLimits (degree F 0) :=
  zero.preservesFiniteLimits F

/-- The canonical degree-zero comparison is invertible exactly when the
underived functor is left exact. -/
@[stacks 05TD]
theorem zero.isIso_iff_preservesFiniteLimits :
    IsIso (zero F) ↔ PreservesFiniteLimits F :=
  Functor.RightDerived.zero.isIso_iff_preservesFiniteLimits F (functor F) (unit F)

/-- For a left exact functor, the canonical bounded-below degree-zero comparison is an
isomorphism available to typeclass search. -/
@[stacks 05TD "canonical bounded right-derived comparison instance"]
instance zero.isIso [PreservesFiniteLimits F] : IsIso (zero F) :=
  (zero.isIso_iff_preservesFiniteLimits F).2 inferInstance

end EverywhereDefined

section DimensionShift

variable [(RightAcyclic.Bounded F).HasMonoEmbedding]

/-- An acyclic object has no positive derived cohomology. -/
theorem degree.isZero_of_rightAcyclic (X : 𝒜) (hX : RightAcyclic.Bounded F X)
    (n : ℕ) (hn : 0 < n) : IsZero ((degree F n).obj X) := by
  let K := (HomotopyCategory.Plus.singleFunctor 𝒜 0).obj X
  letI : IsIso ((unit F).app K) :=
    (RightDerived.ComputesAt.iff_of_isLocalization F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso 𝒜) K DerivedCategory.Plus.Qh).mp hX
  let e : (DerivedCategory.singleFunctor ℬ 0).obj (F.obj X) ≅
      DerivedCategory.Plus.ι.obj
        ((functor F).obj ((DerivedCategory.Plus.singleFunctor 𝒜 0).obj X)) :=
    ((toBoundedBelowDerived.singleIso F 0).app X).symm ≪≫
      DerivedCategory.Plus.ι.mapIso (asIso ((unit F).app K)) ≪≫
      (functor F ⋙ DerivedCategory.Plus.ι).mapIso
        ((DerivedCategory.Plus.singleFunctor.fromHomotopy.iso 𝒜 0).app X)
  exact (DerivedCategory.isZero_of_isLE
    ((DerivedCategory.singleFunctor ℬ 0).obj (F.obj X)) 0 (n : ℤ) (by omega)).of_iso
      ((DerivedCategory.homologyFunctor ℬ (n : ℤ)).mapIso e).symm

namespace Vanishes

/-- Apply the actual canonical bounded model and then the target inclusion. -/
noncomputable def dimensionShiftValueTriangle {S : ShortComplex 𝒜} (hS : S.ShortExact) :
    Triangle (DerivedCategory ℬ) :=
  ((functor F ⋙ DerivedCategory.Plus.ι).mapTriangle).obj (dimensionShiftTriangle hS)

/-- The long exact sequence shifts vanishing across an acyclic middle object.
Only the successor degree of the middle object must vanish, so this also works at `n = 0`. -/
theorem isZero_succ_of_shortExact {S : ShortComplex 𝒜} (hS : S.ShortExact)
    (hI : RightAcyclic.Bounded F S.X₂) (n : ℕ)
    (hC : IsZero ((degree F n).obj S.X₃)) :
    IsZero ((degree F (n + 1 : ℕ)).obj S.X₁) := by
  have hT := (functor F ⋙ DerivedCategory.Plus.ι).map_distinguished _
    (dimensionShiftTriangle_distinguished hS)
  have hExact := DerivedCategory.HomologySequence.exact₁
    (dimensionShiftValueTriangle F hS) hT (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  exact hExact.isZero_X₂ (hC.eq_of_src _ _)
    ((degree.isZero_of_rightAcyclic F S.X₂ hI (n + 1) (by omega)).eq_of_tgt _ _)

/-- Stacks 07K7: a mono embedding into an acyclic object gives the successor step. -/
@[stacks 07K7]
theorem inDegree_succ (n : ℕ) (h_n : inDegree F n) : inDegree F (n + 1) := by
  apply Functor.isZero
  intro X
  obtain ⟨I, hI, f, hf⟩ := ObjectProperty.HasMonoEmbedding.exists_mono
    (P := RightAcyclic.Bounded F) X
  letI := hf
  let S : ShortComplex 𝒜 := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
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

end Vanishes

end DimensionShift

end RightDerived.Bounded

end Functor


end CategoryTheory
