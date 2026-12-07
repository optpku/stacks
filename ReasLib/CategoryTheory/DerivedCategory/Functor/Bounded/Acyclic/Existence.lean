module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Basic
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Existence
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Right
public import ReasLib.CategoryTheory.Functor.Derived.AcyclicClass.BoundedAbove
public import ReasLib.CategoryTheory.Functor.Derived.AcyclicClass.BoundedBelow
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Iso
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Shift
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Triangulated
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.ComputesAt.Instances
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Bounds
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Trunc.Step
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Global Bounded Derived Functors from Acyclic Objects

This leaf specializes the property-neutral acyclic-class globalization to the canonical
right-acyclic and left-acyclic object properties of a bounded derived functor. It owns the
source-level everywhere-defined conclusions and their pointwise/total Mathlib consequences.
-/

open CategoryTheory ZeroObject
open CategoryTheory.ObjectProperty

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]

/-- Acyclicity of the specified zero object, without selecting a zero representative. -/
theorem RightAcyclic.Bounded.Computation.zero_mem :
    RightAcyclic.Bounded F (0 : A) := by
  let X := (HomotopyCategory.Plus.singleFunctor A 0).obj (0 : A)
  have hX : CategoryTheory.Limits.IsZero X :=
    (HomotopyCategory.Plus.singleFunctor A 0).map_isZero
      (CategoryTheory.Limits.isZero_zero A)
  apply RightDerived.ComputesAt.of_denominator_refinements
    F.toBoundedBelowDerived (HomotopyCategory.Plus.quasiIso A) X
  intro Y s hs
  have heq : s ≫ (0 : Y ⟶ X) = 𝟙 X := hX.eq_of_src _ _
  refine ⟨X, 0, ?_, ?_⟩
  · change HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
      (0 : Y.obj ⟶ X.obj)
    intro i
    let H := HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) i
    haveI : IsIso (H.map s.hom) := hs i
    have hcomp : s.hom ≫ (0 : Y.obj ⟶ X.obj) = 𝟙 X.obj :=
      congrArg (fun f : X ⟶ X => f.hom) heq
    haveI : IsIso (H.map s.hom ≫ H.map (0 : Y.obj ⟶ X.obj)) := by
      rw [← H.map_comp, hcomp, H.map_id]
      infer_instance
    exact IsIso.of_isIso_comp_left (H.map s.hom) _
  · rw [heq, Functor.map_id]
    infer_instance


namespace RightAcyclic.Bounded.Computation

open CategoryTheory.Limits ComplexShape

/-- A computing degree-zero object computes in any single degree. -/
theorem single_computes (X : A) (n : ℤ) (hX : RightAcyclic.Bounded F X) :
    RightDerived.ComputesAt (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ)) ((HomotopyCategory.singleFunctor A n).obj X) := by
  let G := Functor.Homotopy.toDerived F
  let W := HomotopyCategory.quasiIso A (up ℤ)
  let P := RightDerived.ComputesAt.objects G W
  letI : RightAcyclic.Bounded F X := hX
  have h₀ : P ((HomotopyCategory.singleFunctor A 0).obj X) :=
    RightDerived.ComputesAt.ofBoundedBelow F ((HomotopyCategory.Plus.singleFunctor A 0).obj X)
  have hshift := RightDerived.ComputesAt.shift G W (-n) h₀
  exact P.prop_of_iso
    (((HomotopyCategory.singleFunctors A).shiftIso (-n) n 0 (by omega)).app X) hshift

/-- Finite complexes of computing objects compute, by their degreewise split brutal rows. -/
theorem finite_computes (K : CochainComplex A ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hterms : CochainComplex.termsIn (RightAcyclic.Bounded F) K) :
    RightDerived.ComputesAt (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ)) ((HomotopyCategory.quotient A (up ℤ)).obj K) := by
  let q := HomotopyCategory.quotient A (up ℤ)
  let P := RightDerived.ComputesAt.objects (Functor.Homotopy.toDerived F)
    (HomotopyCategory.quasiIso A (up ℤ))
  letI : P.IsTriangulatedClosed₂ := IsTriangulatedClosed₂.of_isTriangulatedClosed₃
  have h (n : ℕ) : P (q.obj (CochainComplex.Brutal.Trunc.Cutoff.obj K (b + 1 - n))) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, sub_zero]
      have hz : IsZero (CochainComplex.Brutal.Trunc.Cutoff.obj K (b + 1)) := by
        apply (IsZero.iff_id_eq_zero _).2
        ext i
        by_cases hi : b + 1 ≤ i
        · exact ((K.isZero_of_isStrictlyLE b i (by omega)).of_iso
            (CochainComplex.StupidTrunc.activeIso K (b + 1) i hi)).eq_of_src _ _
        · exact (CochainComplex.StupidTrunc.termIsZero_of_lt K (b + 1) i
            (by omega)).eq_of_src _ _
      have hsingle := single_computes F (0 : A) 0 (zero_mem F)
      exact P.prop_of_iso
        (((HomotopyCategory.singleFunctor A 0).map_isZero (isZero_zero A)).iso
          (q.map_isZero hz)) hsingle
    | succ n ih =>
      let p : ℤ := b + 1 - (n + 1 : ℕ)
      let S := CochainComplex.Brutal.Trunc.Cutoff.Step.shortComplex K p
      let σ := CochainComplex.Brutal.Trunc.Cutoff.Step.degreewiseSplitting K p
      let T := CochainComplex.trianglehOfDegreewiseSplit S σ
      have hT : T ∈ distTriang _ :=
        (HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit T).2
          ⟨S, σ, ⟨Iso.refl _⟩⟩
      have h₁ : P T.obj₁ := by
        change P (q.obj (CochainComplex.Brutal.Trunc.Cutoff.obj K (p + 1)))
        convert ih using 1 <;> congr 2 <;> dsimp [p] <;> omega
      have h₃ : P T.obj₃ := single_computes F (K.X p) p (hterms p)
      exact P.ext_of_isTriangulatedClosed₂ T hT h₁ h₃
  let a' := min a (b + 1)
  haveI : K.IsStrictlyGE a' := K.isStrictlyGE_of_ge a' a (min_le_left _ _)
  have hc : P (q.obj (CochainComplex.Brutal.Trunc.Cutoff.obj K a')) := by
    have hn : b + 1 - ((b + 1 - a').toNat : ℤ) = a' := by
      dsimp [a']
      omega
    simpa only [hn] using h (b + 1 - a').toNat
  haveI : IsIso (CochainComplex.Brutal.Trunc.Cutoff.ι K a') := by
    haveI (i : ℤ) : IsIso ((CochainComplex.Brutal.Trunc.Cutoff.ι K a').f i) := by
      by_cases hi : a' ≤ i
      · rw [CochainComplex.Brutal.Trunc.Cutoff.ι_f_of_le K a' i hi]
        infer_instance
      · exact (CochainComplex.StupidTrunc.termIsZero_of_lt K a' i (by omega)).isIso
          (K.isZero_of_isStrictlyGE a' i (by omega)) _
    exact HomologicalComplex.Hom.isIso_of_components _
  exact P.prop_of_iso (q.mapIso (asIso (CochainComplex.Brutal.Trunc.Cutoff.ι K a'))) hc


/-- The canonical term identification for upper brutal truncation. -/
def upperXIso (K : CochainComplex A ℤ) (b i : ℤ) (hi : i ≤ b) :
    (K.stupidTrunc (embeddingUpIntLE b)).X i ≅ K.X i := by
  let e := embeddingUpIntLE b
  have hi₀ : e.f (b - i).toNat = i := by
    simp only [e, embeddingUpIntLE_f]
    omega
  exact (K.restriction e).extendXIso e hi₀ ≪≫ K.restrictionXIso e hi₀

/-- The retained differential is the original differential. -/
theorem upper_d (K : CochainComplex A ℤ) (b i j : ℤ) (hi : i ≤ b) (hj : j ≤ b) :
    (upperXIso K b i hi).inv ≫ (K.stupidTrunc (embeddingUpIntLE b)).d i j ≫
      (upperXIso K b j hj).hom = K.d i j := by
  let e := embeddingUpIntLE b
  have hi₀ : e.f (b - i).toNat = i := by
    simp only [e, embeddingUpIntLE_f]
    omega
  have hj₀ : e.f (b - j).toNat = j := by
    simp only [e, embeddingUpIntLE_f]
    omega
  change ((K.restriction e).extendXIso e hi₀ ≪≫ K.restrictionXIso e hi₀).inv ≫
    ((K.restriction e).extend e).d i j ≫
      ((K.restriction e).extendXIso e hj₀ ≪≫ K.restrictionXIso e hj₀).hom = _
  rw [HomologicalComplex.extend_d_eq (K := K.restriction e) (e := e) hi₀ hj₀,
    HomologicalComplex.restriction_d_eq (K := K) (e := e) hi₀ hj₀]
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Upper brutal truncation preserves the short complex around any interior degree. -/
def upperScIso (K : CochainComplex A ℤ) (b i : ℤ) (hi : i + 1 ≤ b) :
    (K.stupidTrunc (embeddingUpIntLE b)).sc' (i - 1) i (i + 1) ≅
      K.sc' (i - 1) i (i + 1) := by
  let e₁ := upperXIso K b (i - 1) (by omega)
  let e₂ := upperXIso K b i (by omega)
  let e₃ := upperXIso K b (i + 1) hi
  refine ShortComplex.isoMk e₁ e₂ e₃ ?_ ?_
  · apply (cancel_epi e₁.inv).1
    change e₁.inv ≫ (e₁.hom ≫ K.d (i - 1) i) =
      e₁.inv ≫ ((K.stupidTrunc (embeddingUpIntLE b)).d (i - 1) i ≫ e₂.hom)
    rw [e₁.inv_hom_id_assoc]
    exact (upper_d K b (i - 1) i (by omega) (by omega)).symm
  · apply (cancel_epi e₂.inv).1
    change e₂.inv ≫ (e₂.hom ≫ K.d i (i + 1)) =
      e₂.inv ≫ ((K.stupidTrunc (embeddingUpIntLE b)).d i (i + 1) ≫ e₃.hom)
    rw [e₂.inv_hom_id_assoc]
    exact (upper_d K b i (i + 1) (by omega) hi).symm


/-- Exactness in the interior of upper brutal truncation. -/
theorem upper_exactAt (K : CochainComplex A ℤ) (b i : ℤ) (hi : i + 1 ≤ b) :
    (K.stupidTrunc (embeddingUpIntLE b)).ExactAt i ↔ K.ExactAt i := by
  rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
    HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)]
  exact ShortComplex.exact_iff_of_iso (upperScIso K b i hi)

/-- The terms of an upper brutal truncation remain in the acyclic object property. -/
theorem upper_terms (K : CochainComplex A ℤ) (b : ℤ)
    (hterms : CochainComplex.termsIn (RightAcyclic.Bounded F) K) :
    CochainComplex.termsIn (RightAcyclic.Bounded F)
      (K.stupidTrunc (embeddingUpIntLE b)) := by
  letI : (RightAcyclic.Bounded F).IsClosedUnderIsomorphisms := by
    change ((RightDerived.ComputesAt.objects F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso A)).inverseImage
        (HomotopyCategory.Plus.singleFunctor A 0)).IsClosedUnderIsomorphisms
    infer_instance
  intro i
  by_cases hi : i ≤ b
  · exact (RightAcyclic.Bounded F).prop_of_iso (upperXIso K b i hi).symm (hterms i)
  · have hz : IsZero ((K.stupidTrunc (embeddingUpIntLE b)).X i) :=
      K.isZero_stupidTrunc_X (embeddingUpIntLE b) i
        ((notMem_range_embeddingUpIntLE_iff b i).2 (by omega))
    exact (RightAcyclic.Bounded F).prop_of_iso hz.isoZero.symm (zero_mem F)


/-- Finite prefixes and the lower bound on their derived values prove mapped acyclicity. -/
theorem map_acyclic (K : CochainComplex A ℤ) (hbounded : CochainComplex.plus A K)
    (hK : K.Acyclic) (hterms : CochainComplex.termsIn (RightAcyclic.Bounded F) K) :
    ((F.mapHomologicalComplex (up ℤ)).obj K).Acyclic := by
  obtain ⟨a, ha⟩ := hbounded
  letI := ha
  let q := HomotopyCategory.quotient A (up ℤ)
  let G := Functor.Homotopy.toDerived F
  let W := HomotopyCategory.quasiIso A (up ℤ)
  intro i
  let b := i + 1
  let L : CochainComplex A ℤ := K.stupidTrunc (embeddingUpIntLE b)
  let FL : CochainComplex B ℤ := (F.mapHomologicalComplex (up ℤ)).obj L
  have hL : CochainComplex.termsIn (RightAcyclic.Bounded F) L := upper_terms F K b hterms
  haveI : L.IsStrictlyGE a := by dsimp [L]; infer_instance
  haveI : L.IsStrictlyLE b := by dsimp [L]; infer_instance
  letI : RightDerived.ComputesAt G W (q.obj L) := finite_computes F L a b hL
  haveI : L.IsGE b := by
    rw [CochainComplex.isGE_iff]
    intro j hj
    exact (upper_exactAt K b j (by omega)).2 (hK j)
  haveI : (RightDerived.Value.obj G W (q.obj L)).IsGE b :=
    RightDerived.Value.isGE F L b inferInstance
  haveI : (G.obj (q.obj L)).IsGE b :=
    DerivedCategory.TStructure.t.isGE_of_iso
      (asIso (RightDerived.Value.ι G W (𝟙 (q.obj L)) (W.id_mem _))).symm b
  let e : G.obj (q.obj L) ≅ DerivedCategory.Q.obj FL :=
    (DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (up ℤ)).app L)) ≪≫
    (DerivedCategory.quotientCompQhIso B).app ((F.mapHomologicalComplex (up ℤ)).obj L)
  haveI : FL.IsGE b :=
    (DerivedCategory.isGE_Q_obj_iff _ b).1
      (DerivedCategory.TStructure.t.isGE_of_iso e b)
  have he := FL.exactAt_of_isGE b i (by dsimp [b]; omega)
  rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)] at he ⊢
  exact ShortComplex.exact_of_iso
    (F.mapShortComplex.mapIso (upperScIso K b i (by dsimp [b]; omega))) he


end RightAcyclic.Bounded.Computation

/-- Stacks 05TA: bounded-below right-acyclic objects form the canonical bounded-below
acyclic class for an additive functor. -/
@[stacks 05TA]
instance RightAcyclic.Bounded.isAcyclicClass :
    F.IsBoundedBelowAcyclicClass (RightAcyclic.Bounded F) where
  mapAcyclic K hbounded hK hterms := Computation.map_acyclic F K hbounded hK hterms

/-- Stacks 05TA: the zero object is bounded-below right-acyclic. -/
@[stacks 05TA]
noncomputable instance RightAcyclic.Bounded.containsZero :
    (RightAcyclic.Bounded F).ContainsZero :=
  ⟨0, CategoryTheory.Limits.isZero_zero A, Computation.zero_mem F⟩

set_option backward.isDefEq.respectTransparency false in
open CategoryTheory.Limits in
/-- The zero cone on the localization-indexed diagram computes the value at zero.
Its essential-constancy witness uses only maps from the specified zero object. -/
theorem LeftAcyclic.Bounded.Computation.zero_mem :
    LeftAcyclic.Bounded F (0 : A) := by
  let G := F.toBoundedAboveDerived
  let S := HomotopyCategory.Minus.quasiIso A
  let X := (HomotopyCategory.Minus.singleFunctor A 0).obj (0 : A)
  have hX : IsZero X := (HomotopyCategory.Minus.singleFunctor A 0).map_isZero (isZero_zero A)
  have hQX : IsZero (S.Q.obj X) := S.Q.map_isZero hX
  have hGX : IsZero (G.obj X) := G.map_isZero hX
  let M := StructuredArrow.proj (S.Q.obj X) S.Q ⋙ G
  let c : Cone M := { pt := G.obj X, π := { app := fun _ => 0, naturality := by simp } }
  let j₀ : StructuredArrow (S.Q.obj X) S.Q := StructuredArrow.mk (𝟙 _)
  have hc : c.IsEssentiallyConstant := by
    refine ⟨j₀, ⟨0, hGX.eq_of_src _ _⟩, ?_⟩
    intro j
    refine ⟨j₀, 𝟙 _, StructuredArrow.homMk (0 : X ⟶ j.right) (hQX.eq_of_src _ _), ?_⟩
    change G.map (0 : X ⟶ j.right) = _
    simp [c]
  letI : Functor.LeftDerived.DefinedAt G S X := ⟨⟨c, hc⟩⟩
  have hz : IsZero (Functor.LeftDerived.Value.obj G S X) :=
    hGX.of_iso ((limit.isLimit M).conePointUniqueUpToIso hc.isLimit)
  refine { toDefinedAt := inferInstance, isIso_valueProjection := ?_ }
  exact hz.isIso hGX _

namespace LeftAcyclic.Bounded.Computation

open CategoryTheory.Limits ComplexShape

/-- A computing degree-zero object computes in any single degree. -/
theorem single_computes (X : A) (n : ℤ) (hX : LeftAcyclic.Bounded F X) :
    LeftDerived.ComputesAt (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ)) ((HomotopyCategory.singleFunctor A n).obj X) := by
  let G := Functor.Homotopy.toDerived F
  let W := HomotopyCategory.quasiIso A (up ℤ)
  let P := LeftDerived.ComputesAt.objects G W
  letI : LeftAcyclic.Bounded F X := hX
  have h₀ : P ((HomotopyCategory.singleFunctor A 0).obj X) :=
    LeftDerived.ComputesAt.ofBoundedAbove F ((HomotopyCategory.Minus.singleFunctor A 0).obj X)
  have hshift := LeftDerived.ComputesAt.shift G W (-n) h₀
  exact P.prop_of_iso
    (((HomotopyCategory.singleFunctors A).shiftIso (-n) n 0 (by omega)).app X) hshift

/-- Finite complexes of computing objects compute, by their degreewise split brutal rows. -/
theorem finite_computes (K : CochainComplex A ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hterms : CochainComplex.termsIn (LeftAcyclic.Bounded F) K) :
    LeftDerived.ComputesAt (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ)) ((HomotopyCategory.quotient A (up ℤ)).obj K) := by
  let q := HomotopyCategory.quotient A (up ℤ)
  let P := LeftDerived.ComputesAt.objects (Functor.Homotopy.toDerived F)
    (HomotopyCategory.quasiIso A (up ℤ))
  letI : P.IsTriangulatedClosed₂ := IsTriangulatedClosed₂.of_isTriangulatedClosed₃
  have h (n : ℕ) : P (q.obj (CochainComplex.Brutal.Trunc.Cutoff.obj K (b + 1 - n))) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, sub_zero]
      have hz : IsZero (CochainComplex.Brutal.Trunc.Cutoff.obj K (b + 1)) := by
        apply (IsZero.iff_id_eq_zero _).2
        ext i
        by_cases hi : b + 1 ≤ i
        · exact ((K.isZero_of_isStrictlyLE b i (by omega)).of_iso
            (CochainComplex.StupidTrunc.activeIso K (b + 1) i hi)).eq_of_src _ _
        · exact (CochainComplex.StupidTrunc.termIsZero_of_lt K (b + 1) i
            (by omega)).eq_of_src _ _
      have hsingle := single_computes F (0 : A) 0 (zero_mem F)
      exact P.prop_of_iso
        (((HomotopyCategory.singleFunctor A 0).map_isZero (isZero_zero A)).iso
          (q.map_isZero hz)) hsingle
    | succ n ih =>
      let p : ℤ := b + 1 - (n + 1 : ℕ)
      let S := CochainComplex.Brutal.Trunc.Cutoff.Step.shortComplex K p
      let σ := CochainComplex.Brutal.Trunc.Cutoff.Step.degreewiseSplitting K p
      let T := CochainComplex.trianglehOfDegreewiseSplit S σ
      have hT : T ∈ distTriang _ :=
        (HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit T).2
          ⟨S, σ, ⟨Iso.refl _⟩⟩
      have h₁ : P T.obj₁ := by
        change P (q.obj (CochainComplex.Brutal.Trunc.Cutoff.obj K (p + 1)))
        convert ih using 1
        congr 2
        dsimp [p]
        omega
      have h₃ : P T.obj₃ := single_computes F (K.X p) p (hterms p)
      exact P.ext_of_isTriangulatedClosed₂ T hT h₁ h₃
  let a' := min a (b + 1)
  haveI : K.IsStrictlyGE a' := K.isStrictlyGE_of_ge a' a (min_le_left _ _)
  have hc : P (q.obj (CochainComplex.Brutal.Trunc.Cutoff.obj K a')) := by
    have hn : b + 1 - ((b + 1 - a').toNat : ℤ) = a' := by
      dsimp [a']
      omega
    simpa only [hn] using h (b + 1 - a').toNat
  haveI : IsIso (CochainComplex.Brutal.Trunc.Cutoff.ι K a') := by
    haveI (i : ℤ) : IsIso ((CochainComplex.Brutal.Trunc.Cutoff.ι K a').f i) := by
      by_cases hi : a' ≤ i
      · rw [CochainComplex.Brutal.Trunc.Cutoff.ι_f_of_le K a' i hi]
        infer_instance
      · exact (CochainComplex.StupidTrunc.termIsZero_of_lt K a' i (by omega)).isIso
          (K.isZero_of_isStrictlyGE a' i (by omega)) _
    exact HomologicalComplex.Hom.isIso_of_components _
  exact P.prop_of_iso (q.mapIso (asIso (CochainComplex.Brutal.Trunc.Cutoff.ι K a'))) hc

/-- Lower brutal truncation preserves the short complex around any interior degree. -/
def lowerScIso (K : CochainComplex A ℤ) (a i : ℤ) (hi : a ≤ i - 1) :
    (K.stupidTrunc (embeddingUpIntGE a)).sc' (i - 1) i (i + 1) ≅
      K.sc' (i - 1) i (i + 1) := by
  let e₁ := CochainComplex.StupidTrunc.activeIso K a (i - 1) hi
  let e₂ := CochainComplex.StupidTrunc.activeIso K a i (by omega)
  let e₃ := CochainComplex.StupidTrunc.activeIso K a (i + 1) (by omega)
  refine ShortComplex.isoMk e₁ e₂ e₃ ?_ ?_
  · apply (cancel_epi e₁.inv).1
    change e₁.inv ≫ (e₁.hom ≫ K.d (i - 1) i) =
      e₁.inv ≫ ((K.stupidTrunc (embeddingUpIntGE a)).d (i - 1) i ≫ e₂.hom)
    rw [e₁.inv_hom_id_assoc]
    exact (CochainComplex.StupidTrunc.d_viaActiveIso K a hi (by omega)).symm
  · apply (cancel_epi e₂.inv).1
    change e₂.inv ≫ (e₂.hom ≫ K.d i (i + 1)) =
      e₂.inv ≫ ((K.stupidTrunc (embeddingUpIntGE a)).d i (i + 1) ≫ e₃.hom)
    rw [e₂.inv_hom_id_assoc]
    exact (CochainComplex.StupidTrunc.d_viaActiveIso K a (by omega) (by omega)).symm

/-- Exactness in the interior of lower brutal truncation. -/
theorem lower_exactAt (K : CochainComplex A ℤ) (a i : ℤ) (hi : a ≤ i - 1) :
    (K.stupidTrunc (embeddingUpIntGE a)).ExactAt i ↔ K.ExactAt i := by
  rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
    HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)]
  exact ShortComplex.exact_iff_of_iso (lowerScIso K a i hi)

/-- The terms of a lower brutal truncation remain in the left-acyclic object property. -/
theorem lower_terms (K : CochainComplex A ℤ) (a : ℤ)
    (hterms : CochainComplex.termsIn (LeftAcyclic.Bounded F) K) :
    CochainComplex.termsIn (LeftAcyclic.Bounded F)
      (K.stupidTrunc (embeddingUpIntGE a)) := by
  letI : (LeftAcyclic.Bounded F).IsClosedUnderIsomorphisms := by
    change ((LeftDerived.ComputesAt.objects F.toBoundedAboveDerived
      (HomotopyCategory.Minus.quasiIso A)).inverseImage
        (HomotopyCategory.Minus.singleFunctor A 0)).IsClosedUnderIsomorphisms
    infer_instance
  intro i
  by_cases hi : a ≤ i
  · exact (LeftAcyclic.Bounded F).prop_of_iso
      (CochainComplex.StupidTrunc.activeIso K a i hi).symm (hterms i)
  · have hz : IsZero ((K.stupidTrunc (embeddingUpIntGE a)).X i) :=
      CochainComplex.StupidTrunc.termIsZero_of_lt K a i (by omega)
    exact (LeftAcyclic.Bounded F).prop_of_iso hz.isoZero.symm (zero_mem F)

/-- Finite suffixes and the upper bound on their derived values prove mapped acyclicity. -/
theorem map_acyclic (K : CochainComplex A ℤ) (hbounded : CochainComplex.minus A K)
    (hK : K.Acyclic) (hterms : CochainComplex.termsIn (LeftAcyclic.Bounded F) K) :
    ((F.mapHomologicalComplex (up ℤ)).obj K).Acyclic := by
  obtain ⟨b, hb⟩ := hbounded
  letI := hb
  let q := HomotopyCategory.quotient A (up ℤ)
  let G := Functor.Homotopy.toDerived F
  let W := HomotopyCategory.quasiIso A (up ℤ)
  intro i
  let a := i - 1
  let L : CochainComplex A ℤ := K.stupidTrunc (embeddingUpIntGE a)
  let FL : CochainComplex B ℤ := (F.mapHomologicalComplex (up ℤ)).obj L
  have hL : CochainComplex.termsIn (LeftAcyclic.Bounded F) L := lower_terms F K a hterms
  haveI : L.IsStrictlyGE a := by dsimp [L]; infer_instance
  haveI : L.IsStrictlyLE b := by dsimp [L]; infer_instance
  letI : LeftDerived.ComputesAt G W (q.obj L) := finite_computes F L a b hL
  haveI : L.IsLE a := by
    rw [CochainComplex.isLE_iff]
    intro j hj
    exact (lower_exactAt K a j (by omega)).2 (hK j)
  haveI : (LeftDerived.Value.obj G W (q.obj L)).IsLE a :=
    LeftDerived.Value.isLE F L a inferInstance
  haveI : (G.obj (q.obj L)).IsLE a :=
    DerivedCategory.TStructure.t.isLE_of_iso
      (asIso (LeftDerived.Value.π G W (𝟙 (q.obj L)) (W.id_mem _))) a
  let e : G.obj (q.obj L) ≅ DerivedCategory.Q.obj FL :=
    (DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (up ℤ)).app L)) ≪≫
    (DerivedCategory.quotientCompQhIso B).app ((F.mapHomologicalComplex (up ℤ)).obj L)
  haveI : FL.IsLE a :=
    (DerivedCategory.isLE_Q_obj_iff _ a).1
      (DerivedCategory.TStructure.t.isLE_of_iso e a)
  have he := FL.exactAt_of_isLE a i (by dsimp [a]; omega)
  rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)] at he ⊢
  exact ShortComplex.exact_of_iso
    (F.mapShortComplex.mapIso (lowerScIso K a i (by dsimp [a]; omega))) he

end LeftAcyclic.Bounded.Computation

/-- Stacks 05TA: bounded-above left-acyclic objects form the canonical bounded-above
acyclic class for an additive functor. -/
@[stacks 05TA]
instance LeftAcyclic.Bounded.isAcyclicClass :
    F.IsBoundedAboveAcyclicClass (LeftAcyclic.Bounded F) where
  mapAcyclic K hbounded hK hterms := Computation.map_acyclic F K hbounded hK hterms

/-- Stacks 05TA: the zero object is bounded-above left-acyclic. -/
@[stacks 05TA]
noncomputable instance LeftAcyclic.Bounded.containsZero :
    (LeftAcyclic.Bounded F).ContainsZero :=
  ⟨0, CategoryTheory.Limits.isZero_zero A, Computation.zero_mem F⟩

/-- The degree-zero computation condition is invariant under isomorphism. -/
instance RightAcyclic.Bounded.closedUnderIsomorphisms :
    (RightAcyclic.Bounded F).IsClosedUnderIsomorphisms := by
  change ((RightDerived.ComputesAt.objects F.toBoundedBelowDerived
    (HomotopyCategory.Plus.quasiIso A)).inverseImage
      (HomotopyCategory.Plus.singleFunctor A 0)).IsClosedUnderIsomorphisms
  infer_instance

/-- Binary biproducts of right-acyclic objects are right acyclic. The single functor is
additive, so its biproduct comparison identifies this with the split triangle in `K⁺(A)`.
No exactness assumption on `F` is needed for a split triangle. -/
theorem RightAcyclic.Bounded.Computation.biprod_mem {X Y : A}
    (hX : RightAcyclic.Bounded F X) (hY : RightAcyclic.Bounded F Y) :
    RightAcyclic.Bounded F (X ⊞ Y) := by
  letI : ((HomotopyCategory.Plus.singleFunctor A 0) ⋙
      (HomotopyCategory.plus A).ι).Additive := by
    change (HomotopyCategory.singleFunctor A 0).Additive
    infer_instance
  letI : (HomotopyCategory.Plus.singleFunctor A 0).Additive :=
    Functor.additive_of_comp_faithful _ (HomotopyCategory.plus A).ι
  letI := CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBiproducts
    (HomotopyCategory.Plus.singleFunctor A 0)
  let P := RightDerived.ComputesAt.objects F.toBoundedBelowDerived
    (HomotopyCategory.Plus.quasiIso A)
  letI : P.IsTriangulatedClosed₂ :=
    IsTriangulatedClosed₂.of_isTriangulatedClosed₃
  have h : P ((HomotopyCategory.Plus.singleFunctor A 0).obj X ⊞
      (HomotopyCategory.Plus.singleFunctor A 0).obj Y) :=
    P.ext_of_isTriangulatedClosed₂ _
      (Pretriangulated.binaryBiproductTriangle_distinguished _ _) hX hY
  exact P.prop_of_iso ((HomotopyCategory.Plus.singleFunctor A 0).mapBiprod X Y).symm h

/-- Right-acyclic objects are closed under binary products, including any choice of a
limiting cone. -/
instance RightAcyclic.Bounded.closedUnderBinaryProducts :
    (RightAcyclic.Bounded F).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    refine (RightAcyclic.Bounded F).prop_of_iso ?_
      (Computation.biprod_mem F
        (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))
    exact CategoryTheory.Limits.biprod.isoProd _ _ ≪≫
      CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso
        (CategoryTheory.Limits.prodIsProd _ _)
        ((CategoryTheory.Limits.IsLimit.postcomposeHomEquiv
          (CategoryTheory.Limits.diagramIsoPair p.diag) _).2 p.isLimit)

/-- Finite products follow from binary biproducts and the already computing zero object.
This closure does not use the canonical acyclic-class instance or enough acyclic objects. -/
instance RightAcyclic.Bounded.closedUnderFiniteProducts :
    (RightAcyclic.Bounded F).IsClosedUnderFiniteProducts :=
  IsClosedUnderFiniteProducts.mk'

/-- The degree-zero computation condition is invariant under isomorphism. -/
instance LeftAcyclic.Bounded.closedUnderIsomorphisms :
    (LeftAcyclic.Bounded F).IsClosedUnderIsomorphisms := by
  change ((LeftDerived.ComputesAt.objects F.toBoundedAboveDerived
    (HomotopyCategory.Minus.quasiIso A)).inverseImage
      (HomotopyCategory.Minus.singleFunctor A 0)).IsClosedUnderIsomorphisms
  infer_instance

/-- Binary biproducts of left-acyclic objects are left acyclic. The single functor is
additive, so its biproduct comparison identifies this with the split triangle in `K⁻(A)`.
No exactness assumption on `F` is needed for a split triangle. -/
theorem LeftAcyclic.Bounded.Computation.biprod_mem {X Y : A}
    (hX : LeftAcyclic.Bounded F X) (hY : LeftAcyclic.Bounded F Y) :
    LeftAcyclic.Bounded F (X ⊞ Y) := by
  letI : ((HomotopyCategory.Minus.singleFunctor A 0) ⋙
      (HomotopyCategory.minus A).ι).Additive := by
    change (HomotopyCategory.singleFunctor A 0).Additive
    infer_instance
  letI : (HomotopyCategory.Minus.singleFunctor A 0).Additive :=
    Functor.additive_of_comp_faithful _ (HomotopyCategory.minus A).ι
  letI := CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBiproducts
    (HomotopyCategory.Minus.singleFunctor A 0)
  let P := LeftDerived.ComputesAt.objects F.toBoundedAboveDerived
    (HomotopyCategory.Minus.quasiIso A)
  letI : P.IsTriangulatedClosed₂ :=
    IsTriangulatedClosed₂.of_isTriangulatedClosed₃
  have h : P ((HomotopyCategory.Minus.singleFunctor A 0).obj X ⊞
      (HomotopyCategory.Minus.singleFunctor A 0).obj Y) :=
    P.ext_of_isTriangulatedClosed₂ _
      (Pretriangulated.binaryBiproductTriangle_distinguished _ _) hX hY
  exact P.prop_of_iso ((HomotopyCategory.Minus.singleFunctor A 0).mapBiprod X Y).symm h

/-- Left-acyclic objects are closed under binary coproducts. -/
instance LeftAcyclic.Bounded.closedUnderBinaryCoproducts :
    (LeftAcyclic.Bounded F).IsClosedUnderBinaryCoproducts where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    refine (LeftAcyclic.Bounded F).prop_of_iso ?_
      (Computation.biprod_mem F
        (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))
    exact CategoryTheory.Limits.biprod.isoCoprod _ _ ≪≫
      CategoryTheory.Limits.IsColimit.coconePointUniqueUpToIso
        (CategoryTheory.Limits.coprodIsCoprod _ _)
        ((CategoryTheory.Limits.IsColimit.precomposeHomEquiv
          (CategoryTheory.Limits.diagramIsoPair p.diag).symm _).2 p.isColimit)

/-- Zero and binary coproducts supply the finite-coproduct hypothesis for left resolutions. -/
instance LeftAcyclic.Bounded.closedUnderFiniteCoproducts :
    (LeftAcyclic.Bounded F).IsClosedUnderFiniteCoproducts :=
  IsClosedUnderFiniteCoproducts.mk'

section Right

namespace RightAcyclic.Bounded.Computation

open CategoryTheory.Limits ZeroObject

variable [(RightAcyclic.Bounded F).HasMonoEmbedding]

/-- The lower bound comes from the input object's boundedness, rather than a replacement
existence theorem. -/
theorem bounded (K : HomotopyCategory.Plus A) : CochainComplex.plus A K.obj.as := by
  rw [← HomotopyCategory.plus_quotient_obj_iff]
  exact K.property

def bound (K : HomotopyCategory.Plus A) : ℤ := (bounded K).choose

def cochain (K : HomotopyCategory.Plus A) : CochainComplex.Plus A :=
  ⟨CochainComplex.Plus.TermsIn.Construction.complex (RightAcyclic.Bounded F) (bound K) K.obj.as,
    ⟨bound K, by
      dsimp only [CochainComplex.Plus.TermsIn.Construction.complex]
      infer_instance⟩⟩

def replacement (K : HomotopyCategory.Plus A) : HomotopyCategory.Plus A :=
  (HomotopyCategory.Plus.quotient A).obj (cochain F K)

def augmentation (K : HomotopyCategory.Plus A) : K ⟶ replacement F K :=
  ObjectProperty.homMk ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
    (CochainComplex.Plus.TermsIn.Construction.comparison
      (RightAcyclic.Bounded F) (bound K) K.obj.as (bounded K).choose_spec))

theorem replacement_termwise (K : HomotopyCategory.Plus A) :
    RightAcyclic.Bounded.Termwise F (replacement F K) := by
  intro n
  exact CochainComplex.Plus.TermsIn.Construction.term_mem
    (RightAcyclic.Bounded F) (zero_mem F) (bound K) K.obj.as n

set_option backward.isDefEq.respectTransparency false in
theorem augmentation_quasiIso (K : HomotopyCategory.Plus A) :
    HomotopyCategory.Plus.quasiIso A (augmentation F K) := by
  letI := CochainComplex.Plus.TermsIn.Construction.comparison_quasiIso
    (RightAcyclic.Bounded F) (bound K) K.obj.as (bounded K).choose_spec
  change HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map _)
  simpa only [HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomologicalComplex.mem_quasiIso_iff] using
    (show QuasiIso (CochainComplex.Plus.TermsIn.Construction.comparison
      (RightAcyclic.Bounded F) (bound K) K.obj.as (bounded K).choose_spec) from inferInstance)

/-- The good-object denominator theorem is applied only to the specified replacement values. -/
theorem map_isIso {K L : HomotopyCategory.Plus A} (s : K ⟶ L)
    (hK : RightAcyclic.Bounded.Termwise F K) (hL : RightAcyclic.Bounded.Termwise F L)
    (hs : HomotopyCategory.Plus.quasiIso A s) :
    IsIso (F.toBoundedBelowDerived.map s) :=
  IsBoundedBelowAcyclicClass.map_isIso_of_quasiIso
    (F := F) (P := RightAcyclic.Bounded F) s hK hL hs

/-- The bounded computation certificate has the displayed replacement as its vertex and the
displayed descent map as its universal-property data. -/
def cocone (K : HomotopyCategory.Plus A) :=
  RightDerived.ObjectwiseReplacement.cocone F.toBoundedBelowDerived
    (HomotopyCategory.Plus.quasiIso A) (RightAcyclic.Bounded.Termwise F)
    (replacement F) (augmentation F) (augmentation_quasiIso F)
    (replacement_termwise F) (map_isIso F) K

def isColimit (K : HomotopyCategory.Plus A) : CategoryTheory.Limits.IsColimit (cocone F K) :=
  RightDerived.ObjectwiseReplacement.isColimit F.toBoundedBelowDerived
    (HomotopyCategory.Plus.quasiIso A) (RightAcyclic.Bounded.Termwise F)
    (replacement F) (augmentation F) (augmentation_quasiIso F)
    (replacement_termwise F) (map_isIso F) K

/-- The computation certificate evaluates the induced functor on the constructed replacement. -/
@[simp]
theorem cocone_pt (K : HomotopyCategory.Plus A) :
    (cocone F K).pt = F.toBoundedBelowDerived.obj (replacement F K) := rfl

/-- The same explicit cocone also supplies the source-level essential-constancy certificate. -/
theorem cocone_isEssentiallyConstant (K : HomotopyCategory.Plus A) :
    (cocone F K).IsEssentiallyConstant :=
  RightDerived.ObjectwiseReplacement.cocone_isEssentiallyConstant F.toBoundedBelowDerived
    (HomotopyCategory.Plus.quasiIso A) (RightAcyclic.Bounded.Termwise F)
    (replacement F) (augmentation F) (augmentation_quasiIso F)
    (replacement_termwise F) (map_isIso F) K

end RightAcyclic.Bounded.Computation

/-- Stacks 05TA (1): the canonical bounded-below right-acyclic class supplies source-definedness
at every bounded-below homotopy object. -/
@[stacks 05TA "canonical source-definedness instance"]
noncomputable instance RightAcyclic.Bounded.everywhereDefined
    [(RightAcyclic.Bounded F).HasMonoEmbedding] :
    Functor.RightDerived.EverywhereDefined F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso A) :=
  ⟨fun K => ⟨⟨Computation.cocone F K, Computation.cocone_isEssentiallyConstant F K⟩⟩⟩

/-- Stacks 05TA (1): enough bounded-below right-acyclic objects give Mathlib's pointwise
bounded-below right-derived functor. -/
@[stacks 05TA]
theorem RightAcyclic.Bounded.hasPointwiseDerived
    [(RightAcyclic.Bounded F).HasMonoEmbedding] :
    F.toBoundedBelowDerived.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A) := fun K =>
  ⟨⟨⟨Computation.cocone F K, Computation.isColimit F K⟩⟩⟩

attribute [instance 1100] RightAcyclic.Bounded.hasPointwiseDerived

/-- Stacks 05TA (1): enough bounded-below right-acyclic objects give the total bounded-below
right-derived functor. -/
@[stacks 05TA]
theorem RightAcyclic.Bounded.hasDerived
    [(RightAcyclic.Bounded F).HasMonoEmbedding] :
    F.toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A) := by
  letI := RightAcyclic.Bounded.hasPointwiseDerived F
  infer_instance

/-- Stacks 05TA (1): a termwise bounded-below right-acyclic complex computes the bounded-below
right-derived value. -/
@[stacks 05TA]
theorem RightAcyclic.Bounded.computesAt_of_termwise
    [(RightAcyclic.Bounded F).HasMonoEmbedding]
    (K : HomotopyCategory.Plus A)
    (hK : RightAcyclic.Bounded.Termwise F K) :
    RightDerived.ComputesAt F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso A) K := by
  apply RightDerived.ComputesAt.of_denominator_refinements
    F.toBoundedBelowDerived (HomotopyCategory.Plus.quasiIso A) K
  intro Y s hs
  refine ⟨Computation.replacement F Y, Computation.augmentation F Y,
    Computation.augmentation_quasiIso F Y, ?_⟩
  exact Computation.map_isIso F (s ≫ Computation.augmentation F Y) hK
    (Computation.replacement_termwise F Y)
    ((HomotopyCategory.Plus.quasiIso A).comp_mem _ _ hs
      (Computation.augmentation_quasiIso F Y))

end Right

section Left

/-- Stacks 05TA (2): the canonical bounded-above left-acyclic class supplies source-definedness
at every bounded-above homotopy object. -/
@[stacks 05TA "canonical source-definedness instance"]
noncomputable instance LeftAcyclic.Bounded.everywhereDefined
    [(LeftAcyclic.Bounded F).HasEpiCover] :
    Functor.LeftDerived.EverywhereDefined F.toBoundedAboveDerived
      (HomotopyCategory.Minus.quasiIso A) :=
  IsBoundedAboveAcyclicClass.everywhereDefined (F := F) (LeftAcyclic.Bounded F)

/-- Stacks 05TA (2): enough bounded-above left-acyclic objects give Mathlib's pointwise
bounded-above left-derived functor. -/
@[stacks 05TA]
theorem LeftAcyclic.Bounded.hasPointwiseDerived
    [(LeftAcyclic.Bounded F).HasEpiCover] :
    F.toBoundedAboveDerived.HasPointwiseLeftDerivedFunctor
      (HomotopyCategory.Minus.quasiIso A) := by
  letI := LeftAcyclic.Bounded.everywhereDefined F
  infer_instance

/-- Stacks 05TA (2): enough bounded-above left-acyclic objects give the total bounded-above
left-derived functor. -/
@[stacks 05TA]
theorem LeftAcyclic.Bounded.hasDerived
    [(LeftAcyclic.Bounded F).HasEpiCover] :
    F.toBoundedAboveDerived.HasLeftDerivedFunctor
      (HomotopyCategory.Minus.quasiIso A) := by
  letI := LeftAcyclic.Bounded.hasPointwiseDerived F
  infer_instance

/-- Stacks 05TA (2): a termwise bounded-above left-acyclic complex computes the bounded-above
left-derived value. -/
@[stacks 05TA]
theorem LeftAcyclic.Bounded.computesAt_of_termwise
    [(LeftAcyclic.Bounded F).HasEpiCover]
    (K : HomotopyCategory.Minus A)
    (hK : LeftAcyclic.Bounded.Termwise F K) :
    LeftDerived.ComputesAt F.toBoundedAboveDerived
      (HomotopyCategory.Minus.quasiIso A) K := by
  letI := LeftAcyclic.Bounded.everywhereDefined F
  exact IsBoundedAboveAcyclicClass.computesAt K hK

end Left


end CategoryTheory.Functor
