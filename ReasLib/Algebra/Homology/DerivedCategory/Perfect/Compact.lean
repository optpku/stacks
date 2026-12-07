module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Compact Objects in Derived Categories of Modules

@stack 07LT

This leaf owns the intrinsic identification of perfect complexes with compact objects.  Keeping
the comparison beside `DerivedCategory.IsPerfect` lets downstream Morita and duality APIs use
either formulation without importing a textbook chapter.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits

universe u v

namespace DerivedCategory

variable {R : Type u} [Ring R]

namespace PerfectCompact

/-- The additive direct sum, with its explicit universal map. -/
def addDirectSumIsColimit {I : Type v} [DecidableEq I] (M : I → AddCommGrpCat.{max u (v + 1)}) :
    IsColimit (Cofan.mk (AddCommGrpCat.of (Π₀ i, M i))
      (fun i ↦ AddCommGrpCat.ofHom (DFinsupp.singleAddHom (fun i ↦ M i) i))) := by
  classical
  refine Cofan.IsColimit.mk _
    (fun s ↦ AddCommGrpCat.ofHom (DFinsupp.liftAddHom (fun i ↦ (s.inj i).hom))) ?_ ?_
  · intro s i
    ext x
    change (DFinsupp.liftAddHom (fun i ↦ (s.inj i).hom)) (DFinsupp.single i x) = _
    exact DFinsupp.liftAddHom_apply_single (fun i ↦ (s.inj i).hom) i x
  · intro s m hm
    apply AddCommGrpCat.hom_ext
    apply DFinsupp.liftAddHom.symm.injective
    funext i
    ext x
    change m (DFinsupp.single i x) =
      (DFinsupp.liftAddHom (fun i ↦ (s.inj i).hom)) (DFinsupp.single i x)
    rw [DFinsupp.liftAddHom_apply_single]
    exact congrArg (fun f : M i ⟶ s.pt ↦ f x) (hm i)

/-- The canonical finite-sum map on Hom groups. -/
def sumHom {C : Type (max u (v + 1))} [Category.{max u (v + 1)} C] [Preadditive C]
    {I : Type v} {K S : C} {X : I → C} (ι : ∀ i, X i ⟶ S) :
    (Π₀ i, K ⟶ X i) →+ (K ⟶ S) := by
  classical
  exact DFinsupp.liftAddHom (fun i ↦ Preadditive.rightComp K (ι i))

/-- Projections give injectivity of the finite-sum map; finite decomposition gives
surjectivity. This is the additive-group step of the compactness argument. -/
theorem sumHom_bijective {C : Type (max u (v + 1))} [Category.{max u (v + 1)} C] [Preadditive C]
    {I : Type v} {K S : C} {X : I → C}
    (ι : ∀ i, X i ⟶ S) (π : ∀ i, S ⟶ X i)
    (hdiag : ∀ i, ι i ≫ π i = 𝟙 _)
    (hoff : ∀ i j, i ≠ j → ι i ≫ π j = 0)
    (hfinite : ∀ f : K ⟶ S, ∃ s : Finset I, f = ∑ i ∈ s, f ≫ π i ≫ ι i) :
    Function.Bijective (sumHom (K := K) ι) := by
  classical
  have hcoord (i : I) :
      (Preadditive.rightComp K (π i)).comp (sumHom (K := K) ι) =
        DFinsupp.evalAddMonoidHom i := by
    apply DFinsupp.liftAddHom.symm.injective
    funext j
    ext f
    by_cases h : j = i
    · subst j
      simp [sumHom, DFinsupp.liftAddHom_symm_apply, Preadditive.rightComp,
        Category.assoc, hdiag, DFinsupp.evalAddMonoidHom]
    · simp [sumHom, DFinsupp.liftAddHom_symm_apply, Preadditive.rightComp,
        Category.assoc, hoff j i h, h, DFinsupp.evalAddMonoidHom]
  constructor
  · intro a b hab
    ext i
    have h := congrArg (fun f ↦ f ≫ π i) hab
    have ha := DFunLike.congr_fun (hcoord i) a
    have hb := DFunLike.congr_fun (hcoord i) b
    exact ha.symm.trans (h.trans hb)
  · intro f
    obtain ⟨s, hs⟩ := hfinite f
    refine ⟨∑ i ∈ s, DFinsupp.single i (f ≫ π i), ?_⟩
    simpa [sumHom, Preadditive.rightComp] using hs.symm

/-- A Hom cofan whose canonical finite-sum map is bijective is a coproduct of groups. -/
def homCofanIsColimit {C : Type (max u (v + 1))} [Category.{max u (v + 1)} C] [Preadditive C]
    {I : Type v} {K S : C} {X : I → C} (ι : ∀ i, X i ⟶ S)
    (h : Function.Bijective (sumHom (K := K) ι)) :
    IsColimit (Cofan.mk (AddCommGrpCat.of (K ⟶ S))
      (fun i ↦ AddCommGrpCat.ofHom (Preadditive.rightComp K (ι i)))) := by
  classical
  let e : AddCommGrpCat.of (Π₀ i, K ⟶ X i) ≅ AddCommGrpCat.of (K ⟶ S) :=
    (AddEquiv.ofBijective (sumHom (K := K) ι) h).toAddCommGrpIso
  refine IsColimit.ofIsoColimit (addDirectSumIsColimit (fun i ↦ AddCommGrpCat.of (K ⟶ X i)))
    (Cocone.ext e ?_)
  rintro ⟨i⟩
  ext f
  change sumHom ι (DFinsupp.single i f) = f ≫ ι i
  exact DFinsupp.liftAddHom_apply_single (fun i ↦ Preadditive.rightComp K (ι i)) i f

/-- The termwise direct sum of a family of module complexes. -/
abbrev directSum {I : Type v} (E : I → CochainComplex (ModuleCat.{v} R) ℤ) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (Π₀ i, (E i).X n)
  d n m := ModuleCat.ofHom (DFinsupp.mapRange.linearMap (fun i ↦ ((E i).d n m).hom))
  shape n m h := by
    ext x i
    change ((E i).d n m) (x i) = 0
    rw [(E i).shape n m h]
    rfl
  d_comp_d' n m k _ _ := by
    ext x i
    change ((E i).d m k) (((E i).d n m) (x i)) = 0
    exact congrArg (fun f : (E i).X n ⟶ (E i).X k ↦ f (x i))
      ((E i).d_comp_d n m k)

/-- The inclusion of one complex into the termwise direct sum. -/
def directSumι {I : Type v} (E : I → CochainComplex (ModuleCat.{v} R) ℤ) (i : I) :
    E i ⟶ directSum E := by
  classical
  refine ⟨(fun n ↦ ModuleCat.ofHom (DFinsupp.lsingle (R := R) (M := fun j ↦ (E j).X n) i)), ?_⟩
  intro n m _
  ext x j
  by_cases h : i = j
  · subst j
    simp [directSum, DFinsupp.mapRange.linearMap]
  · simp [directSum, DFinsupp.mapRange.linearMap, h]

/-- The projection onto a summand of the termwise direct sum. -/
def directSumπ {I : Type v} (E : I → CochainComplex (ModuleCat.{v} R) ℤ) (i : I) :
    directSum E ⟶ E i where
  f n := ModuleCat.ofHom (DFinsupp.lapply i)
  comm' _ _ _ := by
    ext x
    rfl

@[simp]
theorem directSumι_π {I : Type v} (E : I → CochainComplex (ModuleCat.{v} R) ℤ) (i : I) :
    directSumι E i ≫ directSumπ E i = 𝟙 _ := by
  classical
  ext n x
  simp [directSumι, directSumπ]

theorem directSumι_π_of_ne {I : Type v}
    (E : I → CochainComplex (ModuleCat.{v} R) ℤ) (i j : I) (h : i ≠ j) :
    directSumι E i ≫ directSumπ E j = 0 := by
  classical
  ext n x
  simp [directSumι, directSumπ, DFinsupp.single_apply, h]

/-- Termwise module direct sums satisfy the coproduct universal property for complexes. -/
def directSumIsColimit {I : Type v} (E : I → CochainComplex (ModuleCat.{v} R) ℤ) :
    IsColimit (Cofan.mk (directSum E) (directSumι E)) := by
  classical
  apply HomologicalComplex.isColimitOfEval
  intro n
  refine (Cofan.isColimitMapCoconeEquiv _ _ _).symm ?_
  exact ModuleCat.coproductCoconeIsColimit (fun i ↦ (E i).X n)

/-- A map from a finite module into a direct sum uses a single finite set of summands,
independently of the element of the source. -/
theorem exists_finset_support {I : Type v} {M : Type v}
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    {N : I → Type v} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (f : M →ₗ[R] Π₀ i, N i) :
    ∃ s : Finset I, ∀ x i, i ∉ s → f x i = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨s.biUnion (fun x ↦ (f x).support), ?_⟩
  intro x i hi
  have hx : x ∈ Submodule.span R (↑s : Set M) := by
    rw [hs]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
      exact DFinsupp.notMem_support_iff.mp (fun h ↦ hi (Finset.mem_biUnion.mpr ⟨y, hy, h⟩))
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => simp [hy]

/-- A chain map out of a bounded complex of finite modules is a finite sum of its components.
The union of the supports in the finitely many nonzero degrees is used. -/
theorem exists_finset_sum (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : P.IsBoundedFiniteProjective) {I : Type v}
    (E : I → CochainComplex (ModuleCat.{v} R) ℤ) (f : P ⟶ directSum E) :
    ∃ s : Finset I, f = ∑ i ∈ s, f ≫ directSumπ E i ≫ directSumι E i := by
  classical
  obtain ⟨a, b, ha, hb⟩ := hP.bounded
  letI := ha
  letI := hb
  have hn (n : ℤ) : ∃ s : Finset I, ∀ x i, i ∉ s → (f.f n) x i = 0 := by
    letI := hP.finite n
    exact exists_finset_support (f.f n).hom
  choose s hs using hn
  let t := (Finset.Icc a b).biUnion s
  have ht (n : ℤ) (x : P.X n) (i : I) (hi : i ∉ t) : (f.f n) x i = 0 := by
    by_cases hn : n ∈ Finset.Icc a b
    · exact hs n x i (fun h ↦ hi (Finset.mem_biUnion.mpr ⟨n, hn, h⟩))
    · have hz : IsZero (P.X n) := by
        by_cases h : n < a
        · exact P.isZero_of_isStrictlyGE a n h
        · exact P.isZero_of_isStrictlyLE b n (by
            simp only [Finset.mem_Icc, not_and_or, not_le] at hn
            omega)
      have hf : f.f n = 0 := hz.eq_of_src _ _
      simp [hf]
  have hsum (n : ℤ) :
      (∑ i ∈ t, f ≫ directSumπ E i ≫ directSumι E i).f n =
        ∑ i ∈ t, (f ≫ directSumπ E i ≫ directSumι E i).f n :=
    map_sum (HomologicalComplex.Hom.fAddMonoidHom n) _ _
  refine ⟨t, ?_⟩
  ext n x i
  rw [hsum]
  by_cases hi : i ∈ t
  · simp [directSumι, directSumπ, DFinsupp.single_apply, hi]
  · simp [directSumι, directSumπ, DFinsupp.single_apply, hi, ht n x i hi]

/-- Bounded finite-projective representatives compute derived morphisms in the homotopy
category. Only the upper bound is needed for this step. -/
theorem isKProjective (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : P.IsBoundedFiniteProjective) : P.IsKProjective := by
  obtain ⟨a, b, ha, hb⟩ := hP.bounded
  letI := hb
  letI (n : ℤ) : Module.Projective R (P.X n) := hP.projective n
  exact CochainComplex.isKProjective_of_projective P b

set_option backward.isDefEq.respectTransparency false in
/-- Every derived morphism from a bounded projective representative is represented by
a chain map: first use the K-projective Hom comparison, then the full homotopy quotient. -/
theorem q_map_surjective (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : P.IsBoundedFiniteProjective) (E : CochainComplex (ModuleCat.{v} R) ℤ) :
    Function.Surjective (Q.map : (P ⟶ E) → (Q.obj P ⟶ Q.obj E)) := by
  letI := isKProjective P hP
  intro f
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P
    ((HomotopyCategory.quotient _ _).obj E)).surjective
      ((quotientCompQhIso (ModuleCat.{v} R)).hom.app P ≫ f ≫
        (quotientCompQhIso (ModuleCat.{v} R)).inv.app E)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨g, ?_⟩
  apply (cancel_epi ((quotientCompQhIso (ModuleCat.{v} R)).hom.app P)).mp
  rw [← quotientCompQhIso_hom_naturality, hg]
  simp only [Category.assoc]
  rw [show (quotientCompQhIso (ModuleCat.{v} R)).inv.app E ≫
    (quotientCompQhIso (ModuleCat.{v} R)).hom.app E = 𝟙 _ from
      ((quotientCompQhIso (ModuleCat.{v} R)).app E).inv_hom_id]
  simp

/-- The finite chain-map decomposition descends to derived morphisms. -/
theorem derived_exists_finset_sum (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : P.IsBoundedFiniteProjective) {I : Type v}
    (E : I → CochainComplex (ModuleCat.{v} R) ℤ)
    (f : Q.obj P ⟶ Q.obj (directSum E)) :
    ∃ s : Finset I,
      f = ∑ i ∈ s, f ≫ Q.map (directSumπ E i) ≫ Q.map (directSumι E i) := by
  obtain ⟨g, rfl⟩ := q_map_surjective P hP (directSum E) f
  obtain ⟨s, hs⟩ := exists_finset_sum P hP E g
  refine ⟨s, ?_⟩
  conv_lhs => rw [hs]
  simp only [Functor.map_sum, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The Hom functor from a bounded finite-projective representative preserves a coproduct
of representative complexes. The actual termwise coproduct is used on both sides. -/
theorem preserves_representative_coproduct (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : P.IsBoundedFiniteProjective) {I : Type v}
    (E : I → CochainComplex (ModuleCat.{v} R) ℤ) :
    PreservesColimit (Discrete.functor (fun i ↦ Q.obj (E i)))
      (preadditiveCoyoneda.obj (Opposite.op (Q.obj P))) := by
  letI : HasExactColimitsOfShape (Discrete I) (ModuleCat.{v} R) :=
    HasExactColimitsOfShape.domain_of_functor (Discrete I)
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})
  letI : PreservesColimit (Discrete.functor E) Q :=
    CategoryTheory.DerivedCategory.Coproduct.q_preservesCoproduct_of_exact E
  let hc := isColimitCofanMkObjOfIsColimit Q E (directSumι E) (directSumIsColimit E)
  apply preservesColimit_of_preserves_colimit_cocone hc
  refine (Cofan.isColimitMapCoconeEquiv _ _ _).symm ?_
  apply homCofanIsColimit
  apply sumHom_bijective _ (fun i ↦ Q.map (directSumπ E i))
  · intro i
    change Q.map (directSumι E i) ≫ Q.map (directSumπ E i) = 𝟙 _
    rw [← Q.map_comp, directSumι_π, Q.map_id]
  · intro i j h
    change Q.map (directSumι E i) ≫ Q.map (directSumπ E j) = 0
    rw [← Q.map_comp, directSumι_π_of_ne E i j h, Q.map_zero]
  · exact derived_exists_finset_sum P hP E

/-- Arbitrary derived objects may be replaced by their actual localization representatives
when testing a coproduct. No perfectness criterion is used in this replacement. -/
theorem preserves_coproducts (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : P.IsBoundedFiniteProjective) (I : Type v) :
    PreservesColimitsOfShape (Discrete I)
      (preadditiveCoyoneda.obj (Opposite.op (Q.obj P))) := by
  let H := preadditiveCoyoneda.obj (Opposite.op (Q.obj P))
  letI (X : I → DerivedCategory (ModuleCat.{v} R)) :
      PreservesColimit (Discrete.functor X) H := by
    let E := fun i ↦ Q.objPreimage (X i)
    letI := preserves_representative_coproduct P hP E
    exact preservesColimit_of_iso_diagram H
      (show Discrete.functor (fun i ↦ Q.obj (E i)) ≅ Discrete.functor X from
        Discrete.natIso (fun i ↦ Q.objObjPreimageIso (X i.as)))
  exact preservesColimitsOfShape_of_discrete H

/-- Homology detects nonzero derived objects, without a smallness hypothesis on the ring. -/
theorem exists_nonzero_homology (X : DerivedCategory (ModuleCat.{v} R))
    (hX : ¬ IsZero X) :
    ∃ n : ℤ, ¬ IsZero ((homologyFunctor (ModuleCat.{v} R) n).obj X) := by
  classical
  by_contra! h
  let K := Q.objPreimage X
  let e := Q.objObjPreimageIso X
  have hz (n : ℤ) : IsZero (K.homology n) :=
    ((h n).of_iso ((homologyFunctor (ModuleCat.{v} R) n).mapIso e)).of_iso
      ((homologyFunctorFactors (ModuleCat.{v} R) n).app K).symm
  haveI : QuasiIso (0 : K ⟶ K) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap,
      (hz n).eq_of_src (HomologicalComplex.homologyMap (0 : K ⟶ K) n) (𝟙 _)]
    infer_instance
  exact hX ((IsZero.of_epi_eq_zero (Q.map (0 : K ⟶ K))
    (Q.map_zero K K)).of_iso e.symm)

set_option backward.isDefEq.respectTransparency false in
/-- In an existing derived coproduct, the nonzero summands have a small index type.
The diagonal endomorphisms are distinguished by their actions on homology, so this
argument needs no local-smallness or resolution certificate for the derived category. -/
theorem small_nonzero {I : Type (max u (v + 1))}
    {X : I → DerivedCategory (ModuleCat.{v} R)} {c : Cofan X} (hc : IsColimit c) :
    Small.{v} {i // ¬ IsZero (X i)} := by
  classical
  let d (i : {i // ¬ IsZero (X i)}) : c.pt ⟶ c.pt :=
    hc.desc (Cofan.mk c.pt (fun j ↦ if j = i.1 then c.inj j else 0))
  have hd (i : I) (j : {i // ¬ IsZero (X i)}) :
      c.inj i ≫ d j = if i = j.1 then c.inj i else 0 :=
    Cofan.IsColimit.fac hc (fun k ↦ if k = j.1 then c.inj k else 0) i
  let code (i : {i // ¬ IsZero (X i)}) :
      ∀ n : ℤ, End ((homologyFunctor (ModuleCat.{v} R) n).obj c.pt) :=
    fun n : ℤ ↦ (homologyFunctor (ModuleCat.{v} R) n).map (d i)
  haveI : Small.{v}
      (∀ n : ℤ, End ((homologyFunctor (ModuleCat.{v} R) n).obj c.pt)) := inferInstance
  apply small_of_injective.{v} (f := code)
  intro i j hij
  apply Subtype.ext
  by_contra h
  obtain ⟨n, hn⟩ := exists_nonzero_homology (X i.1) i.2
  let H := homologyFunctor (ModuleCat.{v} R) n
  have hi : H.map (c.inj i.1) = 0 := by
    calc
      H.map (c.inj i.1) = H.map (c.inj i.1) ≫ H.map (d i) := by
        have heq : c.inj i.1 ≫ d i = c.inj i.1 := by
          have heq := hd i.1 i
          rw [if_pos rfl] at heq
          exact heq
        exact (congrArg H.map heq).symm.trans (H.map_comp _ _)
      _ = H.map (c.inj i.1) ≫ H.map (d j) :=
        congrArg (fun f ↦ H.map (c.inj i.1) ≫ f n) hij
      _ = 0 := by
        rw [← H.map_comp]
        rw [hd, if_neg h, H.map_zero]
  have hp := Cofan.IsColimit.fac hc
    (Function.update (fun _ ↦ 0) i.1 (𝟙 (X i.1))) i.1
  let p : c.pt ⟶ X i.1 := Cofan.IsColimit.desc hc
    (Function.update (fun _ ↦ 0) i.1 (𝟙 (X i.1)))
  have hid : 𝟙 (H.obj (X i.1)) = 0 := by
    have hp' : c.inj i.1 ≫ p = 𝟙 (X i.1) := by
      simpa only [p, Function.update_self] using hp
    calc
      𝟙 (H.obj (X i.1)) = H.map (𝟙 (X i.1)) := (H.map_id _).symm
      _ = H.map (c.inj i.1 ≫ p) := congrArg H.map hp'.symm
      _ = H.map (c.inj i.1) ≫ H.map _ := H.map_comp _ _
      _ = 0 := by rw [hi, zero_comp]
  exact hn ((IsZero.iff_id_eq_zero _).2 hid)

/-- A bounded finite-projective representative is compact. For a larger existing
coproduct, remove zero summands and shrink the homologically detected support. -/
theorem isCompactObject (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : P.IsBoundedFiniteProjective) : IsCompactObject (Q.obj P) := by
  classical
  constructor
  intro I
  let H := preadditiveCoyoneda.obj (Opposite.op (Q.obj P))
  letI (X : I → DerivedCategory (ModuleCat.{v} R)) :
      PreservesColimit (Discrete.functor X) H := {
    preserves := fun {c} hc ↦ by
      let T (i : I) : Prop := ¬ IsZero (X i)
      have hzero (i : I) (hi : ¬ T i) : IsZero (X i) := not_not.mp hi
      letI : Small.{v} {i // T i} := small_nonzero hc
      letI := preserves_coproducts P hP (Shrink.{v} {i // T i})
      letI : PreservesColimitsOfShape (Discrete {i // T i}) H :=
        preservesColimitsOfShape_of_equiv
          (Discrete.equivalence (equivShrink.{v} {i // T i}).symm) H
      let hc' := Cofan.IsColimit.restrictToSubtype hc T hzero
      let hmap := isColimitOfPreserves H hc'
      apply Nonempty.intro
      refine (Cofan.isColimitMapCoconeEquiv H X c).symm ?_
      apply Cofan.IsColimit.ofSubtype _ T
        ((Cofan.isColimitMapCoconeEquiv H (fun i : {i // T i} ↦ X i.1) _).toFun hmap)
      intro i hi
      exact H.map_isZero (hzero i hi)
  }
  exact preservesColimitsOfShape_of_discrete H

end PerfectCompact

/-- A perfect object of `D(R)` is compact. -/
theorem IsPerfect.isCompactObject {K : DerivedCategory (ModuleCat.{v} R)}
    (hK : K.IsPerfect) : IsCompactObject K := by
  obtain ⟨P, e, hP⟩ := hK
  have h := PerfectCompact.isCompactObject P hP
  constructor
  intro I
  letI := h.preservesCoproducts I
  exact preservesColimitsOfShape_of_natIso (preadditiveCoyoneda.mapIso e.op)

/-- A compact object of `D(R)` is perfect. -/
theorem isPerfect_of_isCompactObject {K : DerivedCategory (ModuleCat.{v} R)}
    (hK : IsCompactObject K) : K.IsPerfect := sorry

/-- Proposition 15.79.3 (07LT): an object of `D(R)` is perfect if and only if it is compact.
The forward implication uses the finite-projective proof above; only the converse is pending. -/
@[stacks 07LT "perfect complexes are compact"]
theorem isPerfect_iff_isCompactObject (K : DerivedCategory (ModuleCat.{v} R)) :
    K.IsPerfect ↔ IsCompactObject K :=
  ⟨IsPerfect.isCompactObject, isPerfect_of_isCompactObject⟩

end DerivedCategory
