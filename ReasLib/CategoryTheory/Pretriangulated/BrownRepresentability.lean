module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Compact
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
public import Mathlib.Logic.Small.Set
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Definition
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Brown Representability from a Detecting Factorization Set

The representing object is the telescope of the seed coproduct and successive
cones on the kernel-indexed coproduct maps. The same construction, with an
independent functor-value universe, supplies the objects of the right adjoint.

Coproducts and their preservation are indexed in the morphism universe, independently
of the object universe. The Brown set must be small in that universe: the proof forms
coproducts indexed by its objects together with functor elements or kernel morphisms.
The `SmallSet` companion provides the version with an independent coproduct universe
and explicit smallness conditions on Hom sets and functor values.
Compact generation is stated as a small compact generating family, independently
of a choice of its coproduct.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open Opposite

noncomputable section

universe w v u z

namespace CategoryTheory

namespace BrownRepresentability

section

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasCountableCoproducts D]

/-- Stacks 0GYG, Lemma 13.39.1: a set of objects satisfies the Brown-representability hypotheses
when it detects nonzero objects and maps from its members into countable coproducts factor
componentwise through countable coproducts of its members. -/
@[stacks 0GYG]
structure IsSet (S : Set D) : Prop where
  /-- Every nonzero object receives a nonzero morphism from a member of the set. -/
  detects_nonzero_objects {X : D} (hX : ¬ IsZero X) :
    ∃ E : D, E ∈ S ∧ ∃ f : E ⟶ X, f ≠ 0
  /-- Maps from a member into a countable coproduct factor componentwise through members. -/
  factors_through_countable_coproducts (X : ℕ → D) {E : D} (hE : E ∈ S) (α : E ⟶ ∐ X) :
    ∃ (E' : ℕ → D), (∀ n : ℕ, E' n ∈ S) ∧
      ∃ (β : ∀ n : ℕ, E' n ⟶ X n) (γ : E ⟶ ∐ E'),
        γ ≫ Limits.Sigma.map β = α

/-- Stacks 0GYG, Lemma 13.39.1: the set condition split into its detecting and
factorization clauses.  This is the componentwise interface used by downstream
constructions instead of rebuilding an `IsSet` structure literal. -/
@[stacks 0GYG "componentwise criterion"]
theorem isSet_iff (S : Set D) :
    IsSet S ↔
      (∀ {X : D}, ¬ IsZero X →
        ∃ E : D, E ∈ S ∧ ∃ f : E ⟶ X, f ≠ 0) ∧
      (∀ (X : ℕ → D) {E : D}, E ∈ S → (α : E ⟶ ∐ X) →
        ∃ (E' : ℕ → D), (∀ n : ℕ, E' n ∈ S) ∧
          ∃ (β : ∀ n : ℕ, E' n ⟶ X n) (γ : E ⟶ ∐ E'),
            γ ≫ Limits.Sigma.map β = α) := by
  constructor
  · intro h
    exact ⟨h.detects_nonzero_objects, h.factors_through_countable_coproducts⟩
  · rintro ⟨hdetect, hfactor⟩
    exact ⟨hdetect, hfactor⟩

end

namespace Construction

variable {D : Type u} [Category.{v} D]

section Generators

variable [HasZeroMorphisms D] [HasShift D ℤ]

/-- The set of integer shifts of a specified family. Its witnesses are the given objects,
rather than representatives chosen from an existence theorem. -/
def shiftedGenerators {I : Type w} (E : I → D) : Set D :=
  Set.range (fun p : I × ℤ ↦ E p.1⟦p.2⟧)

instance small_shiftedGenerators {I : Type z} [Small.{w} I] (E : I → D) :
    Small.{w} (shiftedGenerators E) := by
  unfold shiftedGenerators
  infer_instance

/-- The range of all integer shifts is stable under inverse shift up to the canonical
shift-composition isomorphism. Literal equality of iterated shifted objects is not required. -/
theorem shiftedGenerators_inverse_shift {I : Type w} (E : I → D)
    (K : shiftedGenerators E) :
    ∃ L : shiftedGenerators E, Nonempty (K.1⟦(-1 : ℤ)⟧ ≅ L.1) := by
  obtain ⟨K, hK⟩ := K
  obtain ⟨⟨i, n⟩, rfl⟩ := hK
  exact ⟨⟨E i⟦n + (-1 : ℤ)⟧, ⟨(i, n + (-1 : ℤ)), rfl⟩⟩,
    ⟨((shiftFunctorAdd D n (-1 : ℤ)).app (E i)).symm⟩⟩

/-- The integer shifts of a generating family detect nonzero objects. This is the detecting
clause of the Brown-set criterion, without any coproduct or compactness assumptions. -/
theorem shiftedGenerators_detects_nonzero_objects {I : Type w} (E : I → D)
    (hE : IsGeneratingFamily E) {X : D} (hX : ¬ IsZero X) :
    ∃ K : D, K ∈ shiftedGenerators E ∧ ∃ f : K ⟶ X, f ≠ 0 := by
  classical
  by_contra h
  apply hX
  rw [← hE]
  intro Y f hY
  obtain ⟨Z, n, e, hZ⟩ := hY
  obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff E Z).mp hZ
  have hz : e.inv ≫ f = 0 := by
    by_contra hf
    exact h ⟨_, ⟨(i, n), rfl⟩, e.inv ≫ f, hf⟩
  simpa using congrArg (fun g ↦ e.hom ≫ g) hz

end Generators

section CompactGenerators

variable [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive]

/-- Integer shifts preserve compactness, by the additive adjunction of the shift equivalence. -/
theorem isCompactObject_shift (K : D) (hK : IsCompactObject K) (n : ℤ) :
    IsCompactObject (K⟦n⟧) := by
  let adj : shiftFunctor D n ⊣ shiftFunctor D (-n) := (shiftEquiv D n).toAdjunction
  let e : preadditiveCoyoneda.obj (op (K⟦n⟧)) ≅
      (shiftFunctor D (-n)) ⋙ preadditiveCoyoneda.obj (op K) :=
    NatIso.ofComponents (fun Y ↦ (adj.homAddEquiv K Y).toAddCommGrpIso)
      (by intro Y Z f; ext g; exact adj.homEquiv_naturality_right g f)
  constructor
  intro I
  letI := hK.preservesCoproducts I
  exact preservesColimitsOfShape_of_natIso e.symm

omit [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] in
set_option backward.isDefEq.respectTransparency false in
/-- A map from a compact object to a small coproduct is a finite sum of maps into its
summands. This uses the direct sum of abelian groups and its explicit universal maps. -/
theorem compact_finite_sum (K : D) (hK : IsCompactObject K) {I : Type v}
    (X : I → D) [HasCoproduct X] (f : K ⟶ ∐ X) :
    ∃ (s : Finset I) (g : ∀ i, K ⟶ X i), ∑ i ∈ s, g i ≫ Sigma.ι X i = f := by
  classical
  let A := fun i ↦ K ⟶ X i
  let c : Cofan (fun i ↦ AddCommGrpCat.of (A i)) :=
    Cofan.mk (AddCommGrpCat.of (DirectSum I A))
      (fun i ↦ AddCommGrpCat.ofHom (DirectSum.of A i))
  let hc : IsColimit c :=
    { desc := fun s ↦ AddCommGrpCat.ofHom
        (DirectSum.toAddMonoid (β := A) (γ := s.pt) (fun i ↦ (s.ι.app ⟨i⟩).hom))
      fac := by
        rintro s ⟨i⟩
        ext x
        change DirectSum.toAddMonoid (β := A) (γ := s.pt) (fun j ↦ (s.ι.app ⟨j⟩).hom)
          (DirectSum.of A i x) = _
        exact DirectSum.toAddMonoid_of (β := A) (γ := s.pt)
          (fun j ↦ (s.ι.app ⟨j⟩).hom) i x
      uniq := by
        intro s m hm
        apply AddCommGrpCat.hom_ext
        apply DirectSum.addHom_ext
        intro i x
        change m (DirectSum.of A i x) = DirectSum.toAddMonoid (β := A) (γ := s.pt)
          (fun j ↦ (s.ι.app ⟨j⟩).hom) (DirectSum.of A i x)
        rw [DirectSum.toAddMonoid_of]
        exact congrArg (fun k ↦ k x) (hm ⟨i⟩) }
  let F := preadditiveCoyoneda.obj (op K)
  letI := hK.preservesCoproducts I
  let hx := isColimitCofanMkObjOfIsColimit F X _ (coproductIsCoproduct X)
  let e := hc.coconePointUniqueUpToIso hx
  let x : DirectSum I A := e.inv f
  have he (i : I) (a : A i) : e.hom (DirectSum.of A i a) = a ≫ Sigma.ι X i := by
    exact congrArg (fun k ↦ k a) (hc.comp_coconePointUniqueUpToIso_hom hx ⟨i⟩)
  refine ⟨x.support, fun i ↦ x i, ?_⟩
  calc
    ∑ i ∈ x.support, x i ≫ Sigma.ι X i =
        ∑ i ∈ x.support, e.hom (DirectSum.of A i (x i)) := by simp only [he]
    _ = e.hom (∑ i ∈ x.support, DirectSum.of A i (x i)) := by simp only [map_sum]
    _ = e.hom x := by rw [DirectSum.sum_support_of]
    _ = f := by exact congrArg (fun k ↦ k f) e.inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- The small set of shifts of compact generators satisfies both Brown-set conditions. -/
theorem shiftedGenerators_isSet [HasCoproducts.{v} D] {I : Type v} (E : I → D)
    (hcompact : ∀ i, IsCompactObject (E i)) (hgen : IsGeneratingFamily E) :
    BrownRepresentability.IsSet (shiftedGenerators E) := by
  classical
  constructor
  · exact shiftedGenerators_detects_nonzero_objects E hgen
  · intro X K hK α
    obtain ⟨⟨i, n⟩, rfl⟩ := hK
    let ε : ULift.{v} ℕ ≃ ℕ := Equiv.ulift
    let Y := X ∘ ε
    let e := Sigma.reindex ε X
    obtain ⟨s, g, hg⟩ := compact_finite_sum (E i⟦n⟧)
      (isCompactObject_shift (E i) (hcompact i) n) Y (α ≫ e.inv)
    let β : ∀ k : ℕ, E i⟦n⟧ ⟶ X k := fun k ↦ g (ULift.up k)
    have hr (k : ULift.{v} ℕ) : Sigma.ι Y k ≫ e.hom = Sigma.ι X (ε k) :=
      Sigma.ι_reindex_hom ε X k
    refine ⟨fun _ ↦ E i⟦n⟧, fun _ ↦ ⟨(i, n), rfl⟩,
      β, ∑ k ∈ s, Sigma.ι (fun _ : ℕ ↦ E i⟦n⟧) (ε k), ?_⟩
    calc
      (∑ k ∈ s, Sigma.ι (fun _ : ℕ ↦ E i⟦n⟧) (ε k)) ≫
          Limits.Sigma.map (f := fun _ : ℕ ↦ E i⟦n⟧) (g := X) β =
          ∑ k ∈ s, g k ≫ Sigma.ι X (ε k) := by
            simp only [Preadditive.sum_comp, Sigma.ι_map]
            apply Finset.sum_congr rfl
            intro k hk
            cases k
            rfl
      _ = (∑ k ∈ s, g k ≫ Sigma.ι Y k) ≫ e.hom := by
        simp only [Preadditive.sum_comp, Category.assoc, hr]
      _ = α := by rw [hg]; simp [e]

end CompactGenerators

section BrownShiftClosure

variable [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [HasCountableCoproducts D]

set_option backward.isDefEq.respectTransparency false in
/-- Closing a Brown set under integer shifts preserves its detecting and countable
factorization properties. The new factorizations use the shift adjunction and its
canonical coproduct comparison. -/
theorem shiftedGenerators_isSet_of_isSet (S : Set D) (hS : BrownRepresentability.IsSet S) :
    BrownRepresentability.IsSet (shiftedGenerators (fun E : S ↦ E.1)) := by
  classical
  constructor
  · intro X hX
    obtain ⟨E, hE, f, hf⟩ := hS.detects_nonzero_objects hX
    let e := (shiftFunctorZero D ℤ).app E
    refine ⟨E⟦(0 : ℤ)⟧, ⟨(⟨E, hE⟩, 0), rfl⟩, e.hom ≫ f, ?_⟩
    intro hz
    apply hf
    have h := congrArg (fun k ↦ e.inv ≫ k) hz
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp, comp_zero] using h
  · intro X E hE α
    obtain ⟨⟨E, n⟩, rfl⟩ := hE
    let adj : shiftFunctor D n ⊣ shiftFunctor D (-n) := (shiftEquiv D n).toAdjunction
    let G := shiftFunctor D (-n)
    let e := asIso (sigmaComparison G X)
    let a := adj.homEquiv E.1 (∐ X) α
    obtain ⟨E', hE', β, γ, hγ⟩ :=
      hS.factors_through_countable_coproducts (fun i : ℕ ↦ G.obj (X i)) E.2 (a ≫ e.inv)
    let E'' := fun i : ℕ ↦ E' i⟦n⟧
    let β' : ∀ i : ℕ, E'' i ⟶ X i := fun i ↦ (adj.homEquiv (E' i) (X i)).symm (β i)
    let σ : (∐ E') ⟶ G.obj (∐ E'') :=
      Sigma.desc (fun i ↦ adj.unit.app (E' i) ≫ G.map (Sigma.ι E'' i))
    let γ' := (adj.homEquiv E.1 (∐ E'')).symm (γ ≫ σ)
    have hβ (i : ℕ) : adj.unit.app (E' i) ≫ G.map (β' i) = β i := by
      simpa only [Adjunction.homEquiv_unit] using
        (adj.homEquiv (E' i) (X i)).apply_symm_apply (β i)
    have hσ : σ ≫ G.map (Limits.Sigma.map β') = Limits.Sigma.map β ≫ e.hom := by
      apply Sigma.hom_ext
      intro i
      simp only [σ, Sigma.ι_desc_assoc]
      rw [Category.assoc, ← G.map_comp, Sigma.ι_map, G.map_comp, ← Category.assoc, hβ]
      simp only [e, asIso_hom, Sigma.ι_map_assoc, ι_comp_sigmaComparison]
    refine ⟨E'', fun i ↦ ⟨(⟨E' i, hE' i⟩, n), rfl⟩, β', γ', ?_⟩
    apply (adj.homEquiv E.1 (∐ X)).injective
    rw [adj.homEquiv_naturality_right]
    rw [show adj.homEquiv E.1 (∐ E'') γ' = γ ≫ σ from
      (adj.homEquiv E.1 (∐ E'')).apply_symm_apply (γ ≫ σ)]
    change (γ ≫ σ) ≫ G.map (Limits.Sigma.map β') = a
    rw [Category.assoc, hσ, ← Category.assoc, hγ, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

end BrownShiftClosure

section CoproductElements

variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{z})

set_option backward.privateInPublic true in
private def coproductElementsIsLimit {I : Type w} (X : I → D) [HasCoproduct X]
    [PreservesLimitsOfShape (Discrete I) H] :
    IsLimit (Fan.mk ((H ⋙ forget _).obj (op (∐ X)))
      (fun i ↦ (H ⋙ forget _).map (Sigma.ι X i).op) :
      Fan (fun i ↦ (H ⋙ forget _).obj (op (X i)))) :=
  isLimitFanMkObjOfIsLimit (H ⋙ forget _) (fun i ↦ op (X i)) _
    (Cofan.IsColimit.op (coproductIsCoproduct X))

set_option backward.privateInPublic true in
private def coproductElement {I : Type w} (X : I → D) [HasCoproduct X]
    [PreservesLimitsOfShape (Discrete I) H]
    (a : ∀ i, H.obj (op (X i))) : H.obj (op (∐ X)) :=
  (Fan.IsLimit.lift (coproductElementsIsLimit H X)
    (A := PUnit.{z + 1}) (fun i ↦ ↾fun _ ↦ a i)) PUnit.unit

set_option backward.privateInPublic true in
private theorem coproductElement_ι {I : Type w} (X : I → D) [HasCoproduct X]
    [PreservesLimitsOfShape (Discrete I) H]
    (a : ∀ i, H.obj (op (X i))) (i : I) :
    H.map (Sigma.ι X i).op (coproductElement H X a) = a i := by
  exact congrArg (fun f ↦ f PUnit.unit)
    (Fan.IsLimit.fac (coproductElementsIsLimit H X) (fun i ↦ ↾fun _ : PUnit.{z + 1} ↦ a i) i)

variable [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H]

set_option backward.privateInPublic true in
private theorem preservesNatProducts : PreservesLimitsOfShape (Discrete ℕ) H :=
  preservesLimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{w}) H

end CoproductElements

section Cones

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

set_option backward.privateInPublic true in
private def coneObject {X Y : D} (f : X ⟶ Y) : D :=
  (distinguished_cocone_triangle f).choose

set_option backward.privateInPublic true in
private def coneInclusion {X Y : D} (f : X ⟶ Y) : Y ⟶ coneObject f :=
  (distinguished_cocone_triangle f).choose_spec.choose

set_option backward.privateInPublic true in
private def coneConnecting {X Y : D} (f : X ⟶ Y) : coneObject f ⟶ X⟦(1 : ℤ)⟧ :=
  (distinguished_cocone_triangle f).choose_spec.choose_spec.choose

set_option backward.privateInPublic true in
private theorem cone_distinguished {X Y : D} (f : X ⟶ Y) :
    Triangle.mk f (coneInclusion f) (coneConnecting f) ∈ distTriang D :=
  (distinguished_cocone_triangle f).choose_spec.choose_spec.choose_spec

variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{z}) [H.rightOp.IsHomological]
set_option backward.privateInPublic true in
private theorem exists_lift {X Y : D} (f : X ⟶ Y) (a : H.obj (op Y))
    (ha : H.map f.op a = 0) :
    ∃ b : H.obj (op (coneObject f)), H.map (coneInclusion f).op b = a := by
  have hS := (H.rightOp.map_distinguished_exact _ (cone_distinguished f)).unop
  exact (ShortComplex.ab_exact_iff _).mp hS a ha

set_option backward.privateInPublic true in
private theorem map_sub_apply {X Y : D} (f g : X ⟶ Y) (a : H.obj (op Y)) :
    H.map (f - g).op a = H.map f.op a - H.map g.op a := by
  change ((H.rightOp.map (f - g)).unop) a = _
  rw [H.rightOp.map_sub]
  rfl

end Cones

section Kernel

variable [HasCoproducts.{w} D] [LocallySmall.{w} D]
variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{z}) (S : Set D) [Small.{w} S]

set_option backward.privateInPublic true in
private abbrev kernelPairs (X : D) (a : H.obj (op X)) :=
  Σ E : S, {f : E.1 ⟶ X // H.map f.op a = 0}

set_option backward.privateInPublic true in
private def kernelFamily (X : D) (a : H.obj (op X)) :
    Shrink.{w} (kernelPairs H S X a) → D :=
  fun i ↦ ((equivShrink (kernelPairs H S X a)).symm i).1.1

set_option backward.privateInPublic true in
/-- The coproduct of generators indexed by morphisms annihilating a specified element. -/
def kernelObject (X : D) (a : H.obj (op X)) : D :=
  ∐ (kernelFamily H S X a)

set_option backward.privateInPublic true in
/-- The map from the kernel-indexed coproduct to the current approximation object. -/
def kernelMap (X : D) (a : H.obj (op X)) : kernelObject H S X a ⟶ X :=
  Sigma.desc (fun i ↦ ((equivShrink (kernelPairs H S X a)).symm i).2.1)

/-- Every generator morphism annihilating the current element occurs in the kernel coproduct.
The witness is its indexed coproduct inclusion. -/
theorem kernelMap_factors (X : D) (a : H.obj (op X)) (E : S) (f : E.1 ⟶ X)
    (hf : H.map f.op a = 0) :
    ∃ g : E.1 ⟶ kernelObject.{w} H S X a, g ≫ kernelMap H S X a = f := by
  have h (i : Shrink.{w} (kernelPairs H S X a)) :
      ∃ g : ((equivShrink (kernelPairs H S X a)).symm i).1.1 ⟶ kernelObject.{w} H S X a,
        g ≫ kernelMap H S X a = ((equivShrink (kernelPairs H S X a)).symm i).2.1 := by
    refine ⟨Sigma.ι (kernelFamily H S X a) i, ?_⟩
    exact Sigma.ι_desc _ i
  have h' := h (equivShrink (kernelPairs H S X a) ⟨E, f, hf⟩)
  rw [(equivShrink (kernelPairs H S X a)).symm_apply_apply] at h'
  exact h'

variable [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H]

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- The kernel-indexed coproduct map annihilates its defining element. -/
theorem kernelMap_element (X : D) (a : H.obj (op X)) :
    H.map (kernelMap H S X a).op a = 0 := by
  apply Concrete.isLimit_ext _ (coproductElementsIsLimit H (kernelFamily H S X a))
  intro i
  change H.map (Sigma.ι (kernelFamily H S X a) i.as).op
    (H.map (kernelMap H S X a).op a) = H.map _ 0
  dsimp only [kernelObject, kernelMap]
  simp only [map_zero, ← ConcreteCategory.comp_apply, ← H.map_comp, ← op_comp]
  simp only [Sigma.ι_desc]
  exact ((equivShrink (kernelPairs H S X a)).symm i.as).2.2

end Kernel

section Approximation

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasCoproducts.{w} D] [LocallySmall.{w} D]
variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{z}) [H.rightOp.IsHomological]
  [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H]
variable (S : Set D) [Small.{w} S] [∀ E : S, Small.{w} (H.obj (op E.1))]

set_option backward.privateInPublic true in
private def successor (p : Σ X : D, H.obj (op X)) : Σ X : D, H.obj (op X) :=
  ⟨coneObject (kernelMap H S p.1 p.2),
    (exists_lift H (kernelMap H S p.1 p.2) p.2 (kernelMap_element H S p.1 p.2)).choose⟩

set_option backward.privateInPublic true in
private abbrev seedPairs := Σ E : S, H.obj (op E.1)

set_option backward.privateInPublic true in
private def seedFamily : Shrink.{w} (seedPairs H S) → D :=
  fun i ↦ ((equivShrink (seedPairs H S)).symm i).1.1

set_option backward.privateInPublic true in
private def seedValue (i : Shrink.{w} (seedPairs H S)) : H.obj (op (seedFamily H S i)) :=
  ((equivShrink (seedPairs H S)).symm i).2

set_option backward.privateInPublic true in
private def stagePair : ℕ → Σ X : D, H.obj (op X)
  | 0 => ⟨∐ (seedFamily H S), coproductElement H (seedFamily H S) (seedValue H S)⟩
  | n + 1 => successor H S (stagePair n)

set_option backward.privateInPublic true in
/-- The object at stage `n` of the Brown approximation tower, with the seed at stage zero. -/
def stage (n : ℕ) : D := (stagePair H S n).1

set_option backward.privateInPublic true in
/-- The compatible element of the functor at the `n`th approximation stage. -/
def stageElement (n : ℕ) : H.obj (op (stage.{w} H S n)) := (stagePair H S n).2

/-- Every element at a generator is the pullback of the seed element along its indexed
coproduct inclusion. No final representability theorem is used here. -/
theorem stage_zero_surjective (E : S) (a : H.obj (op E.1)) :
    ∃ f : E.1 ⟶ stage.{w} H S 0, H.map f.op (stageElement.{w} H S 0) = a := by
  have h (i : Shrink.{w} (seedPairs H S)) :
      ∃ f : ((equivShrink (seedPairs H S)).symm i).1.1 ⟶ stage.{w} H S 0,
        H.map f.op (stageElement.{w} H S 0) = ((equivShrink (seedPairs H S)).symm i).2 := by
    refine ⟨Sigma.ι (seedFamily H S) i, ?_⟩
    exact coproductElement_ι H (seedFamily H S) (seedValue H S) i
  have h' := h (equivShrink (seedPairs H S) ⟨E, a⟩)
  rw [(equivShrink (seedPairs H S)).symm_apply_apply] at h'
  exact h'

set_option backward.privateInPublic true in
/-- The successor map obtained by taking the cone of the kernel-indexed coproduct map. -/
def transition (n : ℕ) : stage.{w} H S n ⟶ stage.{w} H S (n + 1) :=
  coneInclusion (kernelMap H S (stage.{w} H S n) (stageElement.{w} H S n))

set_option backward.privateInPublic true in
/-- Pullback along a successor map recovers the preceding stage element. -/
lemma transition_element (n : ℕ) :
    H.map (transition.{w} H S n).op (stageElement.{w} H S (n + 1)) = stageElement.{w} H S n :=
  (exists_lift H (kernelMap H S (stage.{w} H S n) (stageElement.{w} H S n))
    (stageElement.{w} H S n) (kernelMap_element H S _ _)).choose_spec

set_option backward.privateInPublic true in
/-- The sequential diagram of Brown approximation stages and their successor maps. -/
abbrev tower : ℕ ⥤ D := Functor.ofSequence (transition.{w} H S)

set_option backward.privateInPublic true in
private abbrev towerCoproduct : ColimitCocone (Discrete.functor (tower.{w} H S).obj) :=
  getColimitCocone _

set_option backward.privateInPublic true in
private def telescope : ∐ (tower.{w} H S).obj ⟶ ∐ (tower.{w} H S).obj :=
  Sequential.CoproductCocone.telescopeMap (tower.{w} H S) (towerCoproduct.{w} H S)

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
private theorem ι_telescope (n : ℕ) :
    Sigma.ι (tower.{w} H S).obj n ≫ telescope.{w} H S =
      Sigma.ι (tower.{w} H S).obj n - (tower.{w} H S).map (homOfLE (Nat.le_succ n)) ≫
        Sigma.ι (tower.{w} H S).obj (n + 1) := by
  change Sigma.ι (tower.{w} H S).obj n ≫ Sigma.desc _ = _
  exact (Sigma.ι_desc (fun n ↦ Sigma.ι (tower.{w} H S).obj n -
      (tower.{w} H S).map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι (tower.{w} H S).obj (n + 1)) n)

set_option backward.privateInPublic true in
private def towerElement : H.obj (op (∐ (tower.{w} H S).obj)) := by
  -- Local instance justification (proof-local temporary data): restrict the supplied product
  -- preservation to the countable telescope index.
  letI : PreservesLimitsOfShape (Discrete ℕ) H := preservesNatProducts H
  exact coproductElement H (tower.{w} H S).obj (stageElement.{w} H S)

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
private theorem towerElement_ι (n : ℕ) :
    H.map (Sigma.ι (tower.{w} H S).obj n).op (towerElement.{w} H S) = stageElement.{w} H S n := by
  -- Local instance justification (proof-local temporary data): the same countable
  -- product-preservation instance used to assemble the tower element.
  letI : PreservesLimitsOfShape (Discrete ℕ) H := preservesNatProducts H
  exact coproductElement_ι H (tower.{w} H S).obj (stageElement.{w} H S) n

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
private theorem telescope_zero : H.map (telescope.{w} H S).op (towerElement.{w} H S) = 0 := by
  -- Local instance justification (proof-local temporary data): use preserved countable
  -- products to test equality at every stage.
  letI : PreservesLimitsOfShape (Discrete ℕ) H := preservesNatProducts H
  apply Concrete.isLimit_ext _ (coproductElementsIsLimit H (tower.{w} H S).obj)
  intro n
  change H.map (Sigma.ι (tower.{w} H S).obj n.as).op
    (H.map (telescope.{w} H S).op (towerElement.{w} H S)) = H.map _ 0
  rw [map_zero]
  refine (congrArg (fun k ↦ k (towerElement.{w} H S))
    (H.map_comp (telescope.{w} H S).op (Sigma.ι (tower.{w} H S).obj n.as).op)).symm.trans ?_
  change H.map ((Sigma.ι (tower.{w} H S).obj n.as ≫ telescope.{w} H S).op)
    (towerElement.{w} H S) = 0
  rw [ι_telescope, map_sub_apply, towerElement_ι.{w} H S n.as]
  rw [op_comp, H.map_comp, ConcreteCategory.comp_apply, towerElement_ι.{w} H S (n.as + 1),
    Functor.ofSequence_map_homOfLE_succ]
  exact sub_eq_zero.mpr (transition_element.{w} H S n.as).symm

set_option backward.privateInPublic true in
/-- The homotopy colimit of the Brown approximation tower. -/
def approximationObject : D := coneObject (telescope.{w} H S)

set_option backward.privateInPublic true in
/-- The distinguished telescope triangle of the Brown approximation object. -/
def approximationPresentation :
    HomotopyColimit.Presentation (tower.{w} H S) (approximationObject.{w} H S) where
  coproduct := towerCoproduct.{w} H S
  toCocone := coneInclusion (telescope.{w} H S)
  connecting := coneConnecting (telescope.{w} H S)
  distinguished := cone_distinguished (telescope.{w} H S)

set_option backward.privateInPublic true in
/-- A lift of the compatible stage elements through the distinguished telescope triangle. -/
def approximationElement : H.obj (op (approximationObject.{w} H S)) :=
  (exists_lift H (telescope.{w} H S) (towerElement.{w} H S) (telescope_zero H S)).choose

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- The lifted telescope element restricts to the selected element at each stage. -/
lemma approximationElement_ι (n : ℕ) :
    H.map ((approximationPresentation.{w} H S).ι n).op (approximationElement.{w} H S) =
      stageElement.{w} H S n := by
  change H.map (Sigma.ι (tower.{w} H S).obj n ≫ coneInclusion (telescope.{w} H S)).op _ = _
  rw [op_comp, H.map_comp, ConcreteCategory.comp_apply]
  have hlift : H.map (coneInclusion (telescope.{w} H S)).op (approximationElement.{w} H S) =
      towerElement.{w} H S :=
    (exists_lift H (telescope.{w} H S) (towerElement.{w} H S) (telescope_zero H S)).choose_spec
  exact (congrArg (fun a ↦ H.map (Sigma.ι (tower.{w} H S).obj n).op a) hlift).trans
    (towerElement_ι H S n)

/-- The forward comparison, evaluated at an object. Its formula also makes sense when
functor values and source morphisms live in different universes. -/
def comparisonMap (Y : D) : (Y ⟶ approximationObject.{w} H S) →+ H.obj (op Y) where
  toFun f := H.map f.op (approximationElement.{w} H S)
  map_zero' := by
    change ((H.rightOp.map 0).unop) (approximationElement.{w} H S) = 0
    rw [H.rightOp.map_zero]
    rfl
  map_add' f g := by
    change ((H.rightOp.map (f + g)).unop) (approximationElement.{w} H S) = _
    rw [H.rightOp.map_add]
    rfl

end Approximation

section ApproximationLaws

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasCoproducts.{w} D] [LocallySmall.{w} D]
variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{z}) [H.rightOp.IsHomological]
  [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H]
variable (S : Set D) [Small.{w} S] [∀ E : S, Small.{w} (H.obj (op E.1))]

set_option backward.privateInPublic true in
/-- Each successor map kills the kernel-indexed coproduct map from which it was constructed. -/
theorem kernelMap_comp_transition (n : ℕ) :
    kernelMap H S (stage.{w} H S n) (stageElement.{w} H S n) ≫ transition.{w} H S n = 0 :=
  comp_distTriang_mor_zero₁₂ _ (cone_distinguished _)

/-- A generator morphism in the kernel at a stage is killed at the next stage. The
factorization is through its actual summand of the kernel-indexed coproduct. -/
theorem transition_kills_kernel (n : ℕ) (E : S) (f : E.1 ⟶ stage.{w} H S n)
    (hf : H.map f.op (stageElement.{w} H S n) = 0) :
    f ≫ transition.{w} H S n = 0 := by
  obtain ⟨g, rfl⟩ := kernelMap_factors H S _ _ E f hf
  rw [Category.assoc, kernelMap_comp_transition, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The explicitly constructed comparison is surjective at every generator. The witness
comes from the seed summand followed by the telescope inclusion. -/
theorem comparison_surjective_on_generators (E : S) :
    Function.Surjective (comparisonMap.{w} H S E.1) := by
  intro a
  obtain ⟨f, hf⟩ := stage_zero_surjective H S E a
  refine ⟨f ≫ (approximationPresentation.{w} H S).ι 0, ?_⟩
  change H.map (f ≫ (approximationPresentation.{w} H S).ι 0).op
    (approximationElement.{w} H S) = a
  rw [op_comp, H.map_comp, ConcreteCategory.comp_apply]
  exact (congrArg (fun b ↦ H.map f.op b) (approximationElement_ι.{w} H S 0)).trans hf

/-- Evaluation of the approximation comparison is pullback of the lifted element. -/
@[simp]
theorem comparisonMap_apply (Y : D) (f : Y ⟶ approximationObject.{w} H S) :
    comparisonMap.{w} H S Y f = H.map f.op (approximationElement.{w} H S) := rfl

end ApproximationLaws

section BrownCoreCountableKernels

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasCountableCoproducts D]

omit [HasCountableCoproducts D] in
set_option backward.isDefEq.respectTransparency false in
/-- A kernel calculation before shifting transports through the additive shift adjunction. -/
theorem shift_map_kernel_of_inverse_shift {X Y E : D} (f : X ⟶ Y)
    (hker : ∀ a : E⟦(-1 : ℤ)⟧ ⟶ X, a ≫ f = 0 → a = 0)
    (α : E ⟶ X⟦(1 : ℤ)⟧) (hα : α ≫ f⟦(1 : ℤ)⟧' = 0) : α = 0 := by
  let adj : shiftFunctor D (-1 : ℤ) ⊣ shiftFunctor D (1 : ℤ) :=
    (shiftEquiv D (1 : ℤ)).symm.toAdjunction
  let eX := adj.homAddEquiv E X
  let eY := adj.homAddEquiv E Y
  let a := eX.symm α
  have hea : eX a = α := eX.apply_symm_apply α
  have hecomp : eY (a ≫ f) = eX a ≫ f⟦(1 : ℤ)⟧' :=
    adj.homEquiv_naturality_right a f
  have ha : a ≫ f = 0 := by
    apply eY.injective
    rw [hecomp, hea, map_zero]
    exact hα
  rw [← hea, hker a ha, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The coproduct-to-product comparison intertwines the objectwise maps. -/
theorem sigmaMap_op_naturality {X Y : ℕ → D} (f : ∀ n, X n ⟶ Y n) :
    (Limits.Sigma.map f).op ≫ (opCoproductIsoProduct X).hom =
      (opCoproductIsoProduct Y).hom ≫ Limits.Pi.map (fun n ↦ (f n).op) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, opCoproductIsoProduct_hom_comp_π,
    Pi.map_π, ← op_comp, Sigma.ι_map]
  rw [← Category.assoc, opCoproductIsoProduct_hom_comp_π, ← op_comp]

open Pretriangulated.Opposite in
set_option backward.isDefEq.respectTransparency false in
/-- Hom into a countable coproduct of distinguished triangles is exact in the middle.
The proof uses the product triangle in the opposite category. -/
theorem coproduct_triangle_exact (T : ℕ → Triangle D)
    (hT : ∀ n, T n ∈ distTriang D) {E : D}
    (α : E ⟶ ∐ (fun n ↦ (T n).obj₂))
    (hα : α ≫ Limits.Sigma.map (fun n ↦ (T n).mor₂) = 0) :
    ∃ β : E ⟶ ∐ (fun n ↦ (T n).obj₁),
      β ≫ Limits.Sigma.map (fun n ↦ (T n).mor₁) = α := by
  let U := fun n ↦ (triangleOpEquivalence D).functor.obj (op (T n))
  let P := productTriangle U
  have hP : P ∈ distTriang Dᵒᵖ :=
    productTriangle_distinguished U (fun n ↦ op_distinguished _ (hT n))
  let e₁ := opCoproductIsoProduct (fun n ↦ (T n).obj₁)
  let e₂ := opCoproductIsoProduct (fun n ↦ (T n).obj₂)
  let e₃ := opCoproductIsoProduct (fun n ↦ (T n).obj₃)
  have hc₁ : (Limits.Sigma.map (fun n ↦ (T n).mor₁)).op ≫ e₁.hom =
      e₂.hom ≫ P.mor₂ := sigmaMap_op_naturality _
  have hc₂ : (Limits.Sigma.map (fun n ↦ (T n).mor₂)).op ≫ e₂.hom =
      e₃.hom ≫ P.mor₁ := sigmaMap_op_naturality _
  have hz : P.mor₁ ≫ (e₂.inv ≫ α.op) = 0 := by
    apply (cancel_epi e₃.hom).mp
    rw [← Category.assoc, ← hc₂, Category.assoc, Iso.hom_inv_id_assoc,
      ← op_comp, hα, op_zero, comp_zero]
  obtain ⟨β, hβ⟩ := P.yoneda_exact₂ hP (e₂.inv ≫ α.op) hz
  refine ⟨β.unop ≫ e₁.hom.unop, ?_⟩
  apply Quiver.Hom.op_inj
  change (Limits.Sigma.map (fun n ↦ (T n).mor₁)).op ≫ (e₁.hom ≫ β) = α.op
  rw [← Category.assoc, hc₁, Category.assoc, ← hβ, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The Brown factorization condition passes an implication between the component
kernels to the corresponding countable coproduct maps. -/
theorem countable_coproduct_kernel_implication (S : Set D)
    (hS : BrownRepresentability.IsSet S) {X Y Z : ℕ → D}
    (f : ∀ n, X n ⟶ Y n) (g : ∀ n, X n ⟶ Z n)
    (hfg : ∀ n (E : S) (a : E.1 ⟶ X n), a ≫ f n = 0 → a ≫ g n = 0)
    (E : S) (α : E.1 ⟶ ∐ X)
    (hα : α ≫ Limits.Sigma.map f = 0) : α ≫ Limits.Sigma.map g = 0 := by
  classical
  choose K κ η hT using fun n ↦ distinguished_cocone_triangle₁ (f n)
  let T := fun n ↦ Triangle.mk (κ n) (f n) (η n)
  obtain ⟨β, hβ⟩ := coproduct_triangle_exact T hT α hα
  change β ≫ Limits.Sigma.map κ = α at hβ
  obtain ⟨E', hE', δ, γ, hγ⟩ :=
    hS.factors_through_countable_coproducts K E.2 β
  have hz (n : ℕ) : (δ n ≫ κ n) ≫ g n = 0 := by
    apply hfg n ⟨E' n, hE' n⟩ (δ n ≫ κ n)
    have hκ : κ n ≫ f n = 0 := comp_distTriang_mor_zero₁₂ _ (hT n)
    rw [Category.assoc, hκ, comp_zero]
  rw [← hβ, ← hγ, Category.assoc, Category.assoc]
  have heq : Limits.Sigma.map δ ≫ Limits.Sigma.map κ ≫ Limits.Sigma.map g = 0 := by
    apply Sigma.hom_ext
    intro n
    simp only [Sigma.ι_map_assoc, Sigma.ι_map, comp_zero]
    rw [← Category.assoc, ← Category.assoc, hz, zero_comp]
  rw [heq, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The shift of a constant countable coproduct has an explicit retraction. -/
theorem constant_coproduct_shift_cancel (X : D) {E : D}
    (α : E ⟶ ∐ (fun _ : ℕ ↦ X))
    (hα : α ≫ Sigma.desc (fun n ↦ Sigma.ι (fun _ : ℕ ↦ X) (n + 1)) = 0) :
    α = 0 := by
  let q := Sigma.desc (fun n ↦ Sigma.ι (fun _ : ℕ ↦ X) (n + 1))
  let r : (∐ (fun _ : ℕ ↦ X)) ⟶ ∐ (fun _ : ℕ ↦ X) := Sigma.desc (fun n ↦ match n with
    | 0 => (0 : X ⟶ ∐ (fun _ : ℕ ↦ X))
    | n + 1 => Sigma.ι (fun _ : ℕ ↦ X) n)
  have hqr : q ≫ r = 𝟙 _ := by
    apply Sigma.hom_ext
    intro n
    simp only [q, r, Sigma.ι_desc_assoc, Sigma.ι_desc, Category.comp_id]
  calc
    α = (α ≫ q) ≫ r := by rw [Category.assoc, hqr, Category.comp_id]
    _ = 0 := by rw [hα, zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The telescope map for the constant sequence is split monic; its retraction
is the descent of the negative finite prefix sums of the coproduct inclusions. -/
theorem constant_coproduct_telescope_cancel (X : D) {E : D}
    (α : E ⟶ ∐ (fun _ : ℕ ↦ X))
    (hα : α ≫ (𝟙 _ - Sigma.desc (fun n ↦ Sigma.ι (fun _ : ℕ ↦ X) (n + 1))) = 0) :
    α = 0 := by
  let q := Sigma.desc (fun n ↦ Sigma.ι (fun _ : ℕ ↦ X) (n + 1))
  let r := Sigma.desc (fun n ↦ -∑ k ∈ Finset.range n, Sigma.ι (fun _ : ℕ ↦ X) k)
  have hqr : (𝟙 _ - q) ≫ r = 𝟙 _ := by
    apply Sigma.hom_ext
    intro n
    rw [← Category.assoc, Preadditive.comp_sub, Category.comp_id,
      Preadditive.sub_comp]
    simp only [q, r, Sigma.ι_desc_assoc, Sigma.ι_desc, Finset.sum_range_succ,
      sub_neg_eq_add, neg_add_cancel_left, Category.comp_id]
  calc
    α = (α ≫ (𝟙 _ - q)) ≫ r := by rw [Category.assoc, hqr, Category.comp_id]
    _ = 0 := by rw [hα, zero_comp]

end BrownCoreCountableKernels

section BrownCoreApproximationLaws

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasCoproducts.{v} D] [LocallySmall.{v} D]
variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{z}) [H.rightOp.IsHomological]
  [∀ J : Type v, PreservesLimitsOfShape (Discrete J) H]
variable (S : Set D) [Small.{v} S] [∀ E : S, Small.{v} (H.obj (op E.1))]

set_option backward.privateInPublic true in
/-- Consecutive legs of the constructed telescope agree along the transition map.
This follows directly from its distinguished triangle, without choosing a colimit. -/
theorem transition_comp_approximation_ι (n : ℕ) :
    transition.{v} H S n ≫ (approximationPresentation.{v} H S).ι (n + 1) =
      (approximationPresentation.{v} H S).ι n := by
  rw [← Functor.ofSequence_map_homOfLE_succ (transition.{v} H S) n]
  have h := congrArg (fun f ↦ Sigma.ι (tower.{v} H S).obj n ≫ f)
    (comp_distTriang_mor_zero₁₂ _ (cone_distinguished (telescope.{v} H S)))
  change Sigma.ι (tower.{v} H S).obj n ≫
    (telescope.{v} H S ≫ coneInclusion (telescope.{v} H S)) = _ at h
  rw [← Category.assoc, ι_telescope, Preadditive.sub_comp,
    Category.assoc] at h
  have h' : (approximationPresentation.{v} H S).ι n -
      (tower.{v} H S).map (homOfLE (Nat.le_succ n)) ≫
        (approximationPresentation.{v} H S).ι (n + 1) = 0 := by
    change Sigma.ι (tower.{v} H S).obj n ≫ coneInclusion (telescope.{v} H S) -
        (tower.{v} H S).map (homOfLE (Nat.le_succ n)) ≫
          Sigma.ι (tower.{v} H S).obj (n + 1) ≫ coneInclusion (telescope.{v} H S) = 0
    exact h.trans comp_zero
  exact (sub_eq_zero.mp h').symm

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the approximation elements along any finite part of the tower. -/
theorem tower_map_element (n : ℕ) :
    H.map ((tower.{v} H S).map (homOfLE (Nat.zero_le n))).op
      (stageElement.{v} H S n) = stageElement.{v} H S 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [← homOfLE_comp (Nat.zero_le n) (Nat.le_succ n), Functor.map_comp,
        op_comp, H.map_comp, ConcreteCategory.comp_apply,
        Functor.ofSequence_map_homOfLE_succ]
      exact (congrArg (fun a ↦ H.map ((tower.{v} H S).map
        (homOfLE (Nat.zero_le n))).op a) (transition_element.{v} H S n)).trans ih

set_option backward.isDefEq.respectTransparency false in
/-- Every leg agrees with the seed leg along the tower map from stage zero. -/
theorem tower_map_comp_approximation_ι (n : ℕ) :
    (tower.{v} H S).map (homOfLE (Nat.zero_le n)) ≫
      (approximationPresentation.{v} H S).ι n =
        (approximationPresentation.{v} H S).ι 0 := by
  induction n with
  | zero =>
      change (𝟙 _) ≫ (approximationPresentation.{v} H S).ι 0 = _
      exact Category.id_comp _
  | succ n ih =>
      rw [← homOfLE_comp (Nat.zero_le n) (Nat.le_succ n), Functor.map_comp,
        Category.assoc, Functor.ofSequence_map_homOfLE_succ,
        transition_comp_approximation_ι]
      exact ih

set_option backward.isDefEq.respectTransparency false in
/-- A generator map into a stage agrees with a seed map after the successor transition.
Only the difference of the two maps is killed. -/
theorem stage_to_successor_factors (n : ℕ) (E : S)
    (f : E.1 ⟶ stage.{v} H S n) :
    ∃ g : E.1 ⟶ stage.{v} H S 0,
      f ≫ transition.{v} H S n =
        (g ≫ (tower.{v} H S).map (homOfLE (Nat.zero_le n))) ≫ transition.{v} H S n := by
  obtain ⟨g, hg⟩ := stage_zero_surjective H S E
    (H.map f.op (stageElement.{v} H S n))
  let g' : E.1 ⟶ stage.{v} H S n :=
    g ≫ (tower.{v} H S).map (homOfLE (Nat.zero_le n))
  have hzero : H.map (f - g').op (stageElement.{v} H S n) = 0 := by
    rw [map_sub_apply]
    have hmap : H.map g'.op (stageElement.{v} H S n) =
        H.map g.op (stageElement.{v} H S 0) := by
      dsimp only [g']
      rw [op_comp, H.map_comp, ConcreteCategory.comp_apply]
      exact congrArg (fun a ↦ H.map g.op a) (tower_map_element.{v} H S n)
    exact sub_eq_zero.mpr (hg.symm.trans hmap.symm)
  have hkill := transition_kills_kernel H S n E (f - g') hzero
  rw [Preadditive.sub_comp, sub_eq_zero] at hkill
  exact ⟨g, hkill⟩

set_option backward.isDefEq.respectTransparency false in
/-- A generator map into a stage has the same image in the telescope as a seed map. -/
theorem stage_to_approximation_factors (n : ℕ) (E : S)
    (f : E.1 ⟶ stage.{v} H S n) :
    ∃ g : E.1 ⟶ stage.{v} H S 0,
      g ≫ (approximationPresentation.{v} H S).ι 0 =
        f ≫ (approximationPresentation.{v} H S).ι n := by
  obtain ⟨g, hkill⟩ := stage_to_successor_factors H S n E f
  have heq := congrArg (fun k ↦ k ≫ (approximationPresentation.{v} H S).ι (n + 1)) hkill
  simp only [Category.assoc, transition_comp_approximation_ι] at heq
  refine ⟨g, ?_⟩
  simpa only [Category.assoc, tower_map_comp_approximation_ι] using heq.symm

set_option backward.isDefEq.respectTransparency false in
/-- A seed morphism dies at any positive stage exactly when it dies at the first transition. -/
theorem seed_map_kernel_iff (n : ℕ) (E : S) (f : E.1 ⟶ stage.{v} H S 0) :
    f ≫ (tower.{v} H S).map (homOfLE (Nat.zero_le (n + 1))) = 0 ↔
      f ≫ transition.{v} H S 0 = 0 := by
  constructor
  · intro hf
    have hval : H.map f.op (stageElement.{v} H S 0) = 0 := by
      have hcomp : H.map
          (f ≫ (tower.{v} H S).map (homOfLE (Nat.zero_le (n + 1)))).op
          (stageElement.{v} H S (n + 1)) = H.map f.op (stageElement.{v} H S 0) := by
        rw [op_comp, H.map_comp, ConcreteCategory.comp_apply]
        exact congrArg (fun a ↦ H.map f.op a) (tower_map_element.{v} H S (n + 1))
      rw [← hcomp, hf]
      change (H.rightOp.map (0 : E.1 ⟶ stage.{v} H S (n + 1))).unop _ = 0
      rw [H.rightOp.map_zero]
      rfl
    exact transition_kills_kernel H S 0 E f hval
  · intro hf
    have hp : (tower.{v} H S).map (homOfLE (Nat.zero_le (n + 1))) =
        transition.{v} H S 0 ≫ (tower.{v} H S).map (homOfLE (Nat.succ_le_succ (Nat.zero_le n))) := by
      rw [← Functor.ofSequence_map_homOfLE_succ (transition.{v} H S) 0,
        ← Functor.map_comp, homOfLE_comp]
    rw [hp, ← Category.assoc, hf, zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The Brown countable factorization condition reduces maps into the tower coproduct,
after passage to the telescope, to seed maps. It does not assert that an arbitrary map
into the telescope lifts to the coproduct or factors through a stage. -/
theorem coproduct_to_approximation_factors (hS : BrownRepresentability.IsSet S) (E : S)
    (α : E.1 ⟶ ∐ (tower.{v} H S).obj) :
    ∃ g : E.1 ⟶ stage.{v} H S 0,
      g ≫ (approximationPresentation.{v} H S).ι 0 =
        α ≫ (approximationPresentation.{v} H S).toCocone := by
  classical
  obtain ⟨E', hE', β, γ, hγ⟩ :=
    hS.factors_through_countable_coproducts (tower.{v} H S).obj E.2 α
  choose δ hδ using fun n ↦ stage_to_approximation_factors H S n ⟨E' n, hE' n⟩ (β n)
  refine ⟨γ ≫ Sigma.desc δ, ?_⟩
  rw [Category.assoc, ← hγ, Category.assoc]
  congr 1
  apply Sigma.hom_ext
  intro n
  simp only [Sigma.ι_desc_assoc, Sigma.ι_map_assoc]
  exact hδ n

set_option backward.isDefEq.respectTransparency false in
/-- On the image of the tower coproduct, the comparison has trivial kernel at each
generator. Passing from this image to all maps into the telescope requires a separate
lifting argument. -/
theorem comparison_kernel_on_coproduct_image (hS : BrownRepresentability.IsSet S) (E : S)
    (α : E.1 ⟶ ∐ (tower.{v} H S).obj)
    (hα : comparisonMap.{v} H S E.1
      (α ≫ (approximationPresentation.{v} H S).toCocone) = 0) :
    α ≫ (approximationPresentation.{v} H S).toCocone = 0 := by
  obtain ⟨g, hg⟩ := coproduct_to_approximation_factors H S hS E α
  rw [← hg] at hα
  change H.map (g ≫ (approximationPresentation.{v} H S).ι 0).op
    (approximationElement.{v} H S) = 0 at hα
  rw [op_comp, H.map_comp, ConcreteCategory.comp_apply] at hα
  have hgzero : H.map g.op (stageElement.{v} H S 0) = 0 :=
    (congrArg (fun a ↦ H.map g.op a) (approximationElement_ι.{v} H S 0)).symm.trans hα
  have hkill := transition_kills_kernel H S 0 E g hgzero
  calc
    α ≫ (approximationPresentation.{v} H S).toCocone =
        g ≫ (approximationPresentation.{v} H S).ι 0 := hg.symm
    _ = (g ≫ transition.{v} H S 0) ≫
        (approximationPresentation.{v} H S).ι 1 := by
          rw [Category.assoc, transition_comp_approximation_ι]
    _ = 0 := by rw [hkill, zero_comp]

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- The telescope map is injective on morphisms from the Brown set. The proof uses
the countable kernel implication twice, and explicit retractions for the constant
coproduct shift and telescope. -/
theorem approximation_telescope_kernel (hS : BrownRepresentability.IsSet S) (E : S)
    (α : E.1 ⟶ ∐ (tower.{v} H S).obj)
    (hα : α ≫ telescope.{v} H S = 0) : α = 0 := by
  classical
  let X := (tower.{v} H S).obj
  let B := fun _ : ℕ ↦ stage.{v} H S 0
  let C := fun _ : ℕ ↦ stage.{v} H S 1
  let p : ∀ n : ℕ, stage.{v} H S 0 ⟶ X n :=
    fun n ↦ (tower.{v} H S).map (homOfLE (Nat.zero_le n))
  let s : (∐ X) ⟶ ∐ X :=
    Sigma.desc (fun n ↦ transition.{v} H S n ≫ Sigma.ι X (n + 1))
  let q : (∐ B) ⟶ ∐ B := Sigma.desc (fun n ↦ Sigma.ι B (n + 1))
  let q' : (∐ C) ⟶ ∐ C := Sigma.desc (fun n ↦ Sigma.ι C (n + 1))
  let j : (∐ B) ⟶ ∐ X := Limits.Sigma.map p
  let Q : (∐ B) ⟶ ∐ C := Limits.Sigma.map (fun _ : ℕ ↦ transition.{v} H S 0)
  have ht : telescope.{v} H S = 𝟙 _ - s := by
    apply Sigma.hom_ext
    intro n
    rw [ι_telescope, Functor.ofSequence_map_homOfLE_succ,
      Preadditive.comp_sub, Category.comp_id]
    simp only [s, X, Sigma.ι_desc]
  have hp (n : ℕ) : p n ≫ transition.{v} H S n = p (n + 1) := by
    dsimp only [p]
    rw [← Functor.ofSequence_map_homOfLE_succ (transition.{v} H S) n,
      ← Functor.map_comp, homOfLE_comp]
  have hjs : j ≫ s = q ≫ j := by
    apply Sigma.hom_ext
    intro n
    simp only [j, s, q, Sigma.ι_map_assoc, Sigma.ι_desc_assoc,
      Category.assoc, Sigma.ι_desc, Sigma.ι_map]
    rw [← Category.assoc, hp]
  have hjt : j ≫ telescope.{v} H S = (𝟙 _ - q) ≫ j := by
    rw [ht, Preadditive.comp_sub, Category.comp_id,
      Preadditive.sub_comp, Category.id_comp, hjs]
  have hqQ : q ≫ Q = Q ≫ q' := by
    apply Sigma.hom_ext
    intro n
    simp only [q, q', Q, Sigma.ι_desc_assoc, Sigma.ι_map_assoc,
      Sigma.ι_desc, Sigma.ι_map]
  have hTQ : (𝟙 _ - q) ≫ Q = Q ≫ (𝟙 _ - q') := by
    rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
      Category.comp_id, hqQ]
  have hcombined : q ≫ (𝟙 _ - q) ≫ Q = Q ≫ q' ≫ (𝟙 _ - q') := by
    rw [hTQ, ← Category.assoc, hqQ, Category.assoc]
  obtain ⟨E', hE', β, γ, hγ⟩ :=
    hS.factors_through_countable_coproducts X E.2 α
  choose δ hδ using fun n ↦ stage_to_successor_factors H S n ⟨E' n, hE' n⟩ (β n)
  let b : E.1 ⟶ ∐ B := γ ≫ Limits.Sigma.map δ
  have himages : α ≫ s = b ≫ q ≫ j := by
    dsimp only [b]
    rw [← hγ]
    simp only [Category.assoc]
    congr 1
    apply Sigma.hom_ext
    intro n
    simp only [s, q, j, Sigma.ι_map_assoc, Sigma.ι_desc_assoc,
      Sigma.ι_desc, Sigma.ι_map, Category.assoc]
    have hn : β n ≫ transition.{v} H S n = (δ n ≫ p n) ≫ transition.{v} H S n := hδ n
    simpa only [Category.assoc, hp] using
      congrArg (fun k ↦ k ≫ Sigma.ι X (n + 1)) hn
  have ha : α = b ≫ q ≫ j := by
    have h := hα
    rw [ht, Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
    exact h.trans himages
  have hv : (b ≫ q ≫ (𝟙 _ - q)) ≫ j = 0 := by
    have h := hα
    rw [ha] at h
    simp only [Category.assoc, hjt] at h
    simpa only [Category.assoc] using h
  have hker (n : ℕ) (F : S) (a : F.1 ⟶ stage.{v} H S 0)
      (h : a ≫ p n = 0) : a ≫ transition.{v} H S 0 = 0 := by
    cases n with
    | zero =>
        change a ≫ (𝟙 _) = 0 at h
        rw [Category.comp_id] at h
        rw [h, zero_comp]
    | succ n => exact (seed_map_kernel_iff H S n F a).mp h
  have hu₀ := countable_coproduct_kernel_implication S hS p
    (fun _ : ℕ ↦ transition.{v} H S 0) hker E (b ≫ q ≫ (𝟙 _ - q)) hv
  change (b ≫ q ≫ (𝟙 _ - q)) ≫ Q = 0 at hu₀
  simp only [Category.assoc] at hu₀
  rw [hcombined] at hu₀
  have hu : ((b ≫ Q) ≫ q') ≫ (𝟙 _ - q') = 0 := by
    simpa only [Category.assoc] using hu₀
  have hbQ : b ≫ Q = 0 :=
    constant_coproduct_shift_cancel (stage.{v} H S 1) (b ≫ Q)
      (constant_coproduct_telescope_cancel (stage.{v} H S 1) ((b ≫ Q) ≫ q') hu)
  have hbplus : b ≫ Limits.Sigma.map (fun n : ℕ ↦ p (n + 1)) = 0 :=
    countable_coproduct_kernel_implication S hS
      (fun _ : ℕ ↦ transition.{v} H S 0) (fun n : ℕ ↦ p (n + 1))
      (fun n F a h ↦ (seed_map_kernel_iff H S n F a).mpr h) E b hbQ
  let tail : (∐ (fun n : ℕ ↦ X (n + 1))) ⟶ ∐ X :=
    Sigma.desc (fun n ↦ Sigma.ι X (n + 1))
  have htail : q ≫ j = Limits.Sigma.map (fun n : ℕ ↦ p (n + 1)) ≫ tail := by
    apply Sigma.hom_ext
    intro n
    simp only [q, j, tail, Sigma.ι_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_map,
      Category.assoc, Sigma.ι_desc]
  rw [ha, htail, ← Category.assoc, hbplus, zero_comp]

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- The same kernel statement after a shift, transported through the additive shift adjunction. -/
theorem approximation_telescope_shift_kernel (hS : BrownRepresentability.IsSet S)
    (hshift : ∀ E : S, ∃ F : S, Nonempty (E.1⟦(-1 : ℤ)⟧ ≅ F.1)) (E : S)
    (α : E.1 ⟶ (∐ (tower.{v} H S).obj)⟦(1 : ℤ)⟧)
    (hα : α ≫ (telescope.{v} H S)⟦(1 : ℤ)⟧' = 0) : α = 0 := by
  apply shift_map_kernel_of_inverse_shift (telescope.{v} H S) ?_ α hα
  intro a ha
  obtain ⟨F, ⟨e⟩⟩ := hshift E
  have hz := approximation_telescope_kernel H S hS F (e.inv ≫ a) (by
    rw [Category.assoc, ha, comp_zero])
  have h := congrArg (fun k ↦ e.hom ≫ k) hz
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, comp_zero] using h

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- Every generator map into the approximation lifts to the tower coproduct.
The lift follows from the distinguished telescope triangle and the shifted kernel lemma. -/
theorem approximation_lift_from_generator (hS : BrownRepresentability.IsSet S)
    (hshift : ∀ E : S, ∃ F : S, Nonempty (E.1⟦(-1 : ℤ)⟧ ≅ F.1)) (E : S)
    (f : E.1 ⟶ approximationObject.{v} H S) :
    ∃ α : E.1 ⟶ ∐ (tower.{v} H S).obj,
      α ≫ (approximationPresentation.{v} H S).toCocone = f := by
  have hc : coneConnecting (telescope.{v} H S) ≫ (telescope.{v} H S)⟦(1 : ℤ)⟧' = 0 :=
    comp_distTriang_mor_zero₃₁ _ (cone_distinguished (telescope.{v} H S))
  have hf : f ≫ coneConnecting (telescope.{v} H S) = 0 :=
    approximation_telescope_shift_kernel H S hS hshift E _ (by
      rw [Category.assoc, hc, comp_zero])
  obtain ⟨α, hα⟩ := (Triangle.mk (telescope.{v} H S)
    (coneInclusion (telescope.{v} H S)) (coneConnecting (telescope.{v} H S))).coyoneda_exact₃
      (cone_distinguished (telescope.{v} H S)) f hf
  exact ⟨α, hα.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The constructed comparison is bijective at the generators once the Brown set
is closed under the inverse shift. -/
theorem comparison_bijective_on_generators (hS : BrownRepresentability.IsSet S)
    (hshift : ∀ E : S, ∃ F : S, Nonempty (E.1⟦(-1 : ℤ)⟧ ≅ F.1)) (E : S) :
    Function.Bijective (comparisonMap.{v} H S E.1) := by
  refine ⟨?_, comparison_surjective_on_generators H S E⟩
  intro f g hfg
  apply sub_eq_zero.mp
  obtain ⟨α, hα⟩ := approximation_lift_from_generator H S hS hshift E (f - g)
  rw [← hα]
  apply comparison_kernel_on_coproduct_image H S hS E α
  rw [hα, map_sub, hfg, sub_self]

end BrownCoreApproximationLaws

section ComparisonClosure

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

set_option backward.isDefEq.respectTransparency false in
/-- The five lemma for a transformation of cohomological functors, at the third
object of a distinguished triangle. The two following shifted components are explicit. -/
theorem homological_comparison_third
    {F G : Dᵒᵖ ⥤ AddCommGrpCat.{z}} [F.rightOp.IsHomological]
    [G.rightOp.IsHomological] (η : F ⟶ G)
    (T : Triangle D) (hT : T ∈ distTriang D)
    [IsIso (η.app (op T.obj₁))] [IsIso (η.app (op T.obj₂))]
    [IsIso (η.app (op (T.obj₁⟦(1 : ℤ)⟧)))]
    [IsIso (η.app (op (T.obj₂⟦(1 : ℤ)⟧)))] :
    IsIso (η.app (op T.obj₃)) := by
  let R (K : D ⥤ AddCommGrpCat.{z}ᵒᵖ) := ComposableArrows.mk₄
    (K.map T.mor₁) (K.map T.mor₂) (K.map T.mor₃) (K.map T.rotate.mor₃)
  have hex (K : D ⥤ AddCommGrpCat.{z}ᵒᵖ) [K.IsHomological] : (R K).Exact := by
    exact ComposableArrows.exact_of_δ₀
      (K.map_distinguished_exact T hT).exact_toComposableArrows
      (ComposableArrows.exact_of_δ₀
        (K.map_distinguished_exact T.rotate (rot_of_distTriang T hT)).exact_toComposableArrows
        (K.map_distinguished_exact T.rotate.rotate
          (rot_of_distTriang T.rotate (rot_of_distTriang T hT))).exact_toComposableArrows)
  let α := η.rightOp
  let φ : R G.rightOp ⟶ R F.rightOp := ComposableArrows.homMk₄
    (α.app T.obj₁) (α.app T.obj₂) (α.app T.obj₃)
    (α.app (T.obj₁⟦(1 : ℤ)⟧)) (α.app (T.obj₂⟦(1 : ℤ)⟧))
    (α.naturality T.mor₁) (α.naturality T.mor₂)
    (α.naturality T.mor₃) (α.naturality T.rotate.mor₃)
  have hi := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (hex G.rightOp) (hex F.rightOp) φ
    (by change Epi (η.app (op T.obj₁)).op; infer_instance)
    (by change IsIso (η.app (op T.obj₂)).op; infer_instance)
    (by change IsIso (η.app (op (T.obj₁⟦(1 : ℤ)⟧))).op; infer_instance)
    (by change Mono (η.app (op (T.obj₂⟦(1 : ℤ)⟧))).op; infer_instance)
  change IsIso (η.app (op T.obj₃)).op at hi
  exact isIso_of_op _

omit [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
set_option backward.isDefEq.respectTransparency false in
/-- Invertibility of a component transports along the specified source isomorphism. -/
theorem comparison_iso_transport {F G : Dᵒᵖ ⥤ AddCommGrpCat.{z}} (η : F ⟶ G)
    {X Y : D} (e : X ≅ Y) [IsIso (η.app (op X))] : IsIso (η.app (op Y)) := by
  have he : η.app (op Y) = F.map e.hom.op ≫ η.app (op X) ≫ G.map e.inv.op := by
    rw [← η.naturality, ← Category.assoc, ← F.map_comp, ← op_comp, e.inv_hom_id,
      op_id, F.map_id, Category.id_comp]
  rw [he]
  infer_instance

omit [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- A product-preserving transformation is bijective on a coproduct when it is
bijective on the summands. Both directions use the actual coproduct evaluation cone. -/
theorem comparison_coproduct {F G : Dᵒᵖ ⥤ AddCommGrpCat.{z}} (η : F ⟶ G)
    {I : Type v} (X : I → D) [HasCoproduct X]
    [PreservesLimitsOfShape (Discrete I) F] [PreservesLimitsOfShape (Discrete I) G]
    (hX : ∀ i, Function.Bijective (η.app (op (X i)))) :
    Function.Bijective (η.app (op (∐ X))) := by
  constructor
  · intro a b hab
    apply Concrete.isLimit_ext _ (coproductElementsIsLimit F X)
    intro i
    apply (hX i.as).injective
    have hn (x) := congrArg (fun f ↦ f x) (η.naturality (Sigma.ι X i.as).op)
    change η.app (op (X i.as)) (F.map (Sigma.ι X i.as).op a) =
      η.app (op (X i.as)) (F.map (Sigma.ι X i.as).op b)
    simp only [ConcreteCategory.comp_apply] at hn
    rw [hn a, hn b, hab]
  · intro b
    choose a ha using fun i ↦ (hX i).surjective (G.map (Sigma.ι X i).op b)
    refine ⟨coproductElement F X a, ?_⟩
    apply Concrete.isLimit_ext _ (coproductElementsIsLimit G X)
    intro i
    change G.map (Sigma.ι X i.as).op (η.app (op (∐ X)) _) = _
    have hn := congrArg (fun f ↦ f (coproductElement F X a))
      (η.naturality (Sigma.ι X i.as).op)
    change _ = G.map (Sigma.ι X i.as).op b
    simp only [ConcreteCategory.comp_apply] at hn
    rw [← hn, coproductElement_ι, ha]

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- Every stage and the telescope inherit a property closed under isomorphisms,
small coproducts, and cones, once all the generators have the property. -/
theorem approximation_mem
    [HasCoproducts.{v} D]
    (H : Dᵒᵖ ⥤ AddCommGrpCat.{v}) [H.rightOp.IsHomological]
    [∀ J : Type v, PreservesLimitsOfShape (Discrete J) H]
    (S : Set D) [Small.{v} S] [∀ E : S, Small.{v} (H.obj (op E.1))]
    (P : D → Prop) (hS : ∀ E : S, P E.1)
    (hiso : ∀ {X Y : D}, (X ≅ Y) → P X → P Y)
    (hcoprod : ∀ (I : Type v) (X : I → D), (∀ i, P (X i)) → P (∐ X))
    (hcone : ∀ (T : Triangle D), T ∈ distTriang D → P T.obj₁ → P T.obj₂ → P T.obj₃) :
    P (approximationObject.{v} H S) := by
  have hstage : ∀ n, P (stage.{v} H S n) := by
    intro n
    induction n with
    | zero => exact hcoprod _ (seedFamily.{v} H S) (fun i ↦ hS _)
    | succ n hn =>
      exact hcone _ (cone_distinguished (kernelMap.{v} H S _ _))
        (hcoprod _ (kernelFamily.{v} H S _ _) (fun i ↦ hS _)) hn
  have hsum : P (∐ (tower.{v} H S).obj) := by
    exact hiso (Sigma.reindex Equiv.ulift.{v} (tower.{v} H S).obj)
      (hcoprod _ (fun i : ULift.{v} ℕ ↦ (tower.{v} H S).obj i.down)
        (fun i ↦ hstage i.down))
  exact hcone _ (cone_distinguished (telescope.{v} H S)) hsum hsum

end ComparisonClosure

section Criterion

variable [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] [HasCoproducts.{v} D]

omit [IsTriangulated D] [HasCoproducts.{v} D] in
set_option backward.isDefEq.respectTransparency false in
/-- A detecting family reflects isomorphisms using surjectivity before a cone and
injectivity after one shift. No compactness or coproduct factorization is needed here. -/
theorem isIso_of_detecting_surjective_shift_injective (S : Set D)
    (hdetect : ∀ {Z : D}, ¬ IsZero Z →
      ∃ E : D, E ∈ S ∧ ∃ k : E ⟶ Z, k ≠ 0)
    {X Y : D} (f : X ⟶ Y)
    (hsurj : ∀ E : S, Function.Surjective (fun g : E.1 ⟶ X ↦ g ≫ f))
    (hinj : ∀ E : S, Function.Injective
      (fun g : E.1 ⟶ X⟦(1 : ℤ)⟧ ↦ g ≫ f⟦(1 : ℤ)⟧')) : IsIso f := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hhf : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  apply (Triangle.isZero₃_iff_isIso₁ (Triangle.mk f g h) hT).mp
  change IsZero Z
  by_contra hz
  obtain ⟨E, hE, k, hk⟩ := hdetect hz
  have hkh : k ≫ h = 0 := by
    apply hinj ⟨E, hE⟩
    change (k ≫ h) ≫ f⟦(1 : ℤ)⟧' = 0 ≫ f⟦(1 : ℤ)⟧'
    rw [zero_comp, Category.assoc, hhf, comp_zero]
  obtain ⟨l, hl⟩ := (Triangle.mk f g h).coyoneda_exact₃ hT k hkh
  obtain ⟨m, hm⟩ := hsurj ⟨E, hE⟩ l
  apply hk
  change k = l ≫ g at hl
  change m ≫ f = l at hm
  rw [hl, ← hm, Category.assoc, hfg, comp_zero]

section Reconstruction

omit [IsTriangulated D] [HasCoproducts.{v} D] in
theorem representable_rightOp_isHomological (Y : D) :
    (preadditiveYoneda.obj Y).rightOp.IsHomological := by
  constructor
  intro T hT
  exact (preadditiveYoneda_map_distinguished T hT Y).op

omit [IsTriangulated D] [HasCoproducts.{v} D] in
theorem representable_preservesProducts (Y : D) (I : Type v) :
    PreservesLimitsOfShape (Discrete I) (preadditiveYoneda.obj Y) := by
  letI : PreservesLimitsOfShape (Discrete I)
      (preadditiveYoneda.obj Y ⋙ forget AddCommGrpCat) := by
    change PreservesLimitsOfShape (Discrete I) (yoneda.obj Y)
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget AddCommGrpCat)

omit [IsTriangulated D] in
set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- Applying the approximation to a representable functor reconstructs its target.
The morphism is the actual lifted telescope element, and detecting the zero cone
proves its invertibility. -/
theorem representable_approximation_isIso (Y : D) (S : Set D) [Small.{v} S]
    (hS : BrownRepresentability.IsSet S)
    (hshift : ∀ E : S, ∃ F : S, Nonempty (E.1⟦(-1 : ℤ)⟧ ≅ F.1)) :
    letI := representable_rightOp_isHomological Y
    letI : ∀ I : Type v, PreservesLimitsOfShape (Discrete I) (preadditiveYoneda.obj Y) :=
      representable_preservesProducts Y
    letI : ∀ E : S, Small.{v} ((preadditiveYoneda.obj Y).obj (op E.1)) :=
      fun E ↦ inferInstanceAs (Small.{v} (E.1 ⟶ Y))
    IsIso (approximationElement.{v} (preadditiveYoneda.obj Y) S) := by
  let H := preadditiveYoneda.obj Y
  letI : H.rightOp.IsHomological := representable_rightOp_isHomological Y
  letI : ∀ I : Type v, PreservesLimitsOfShape (Discrete I) H :=
    representable_preservesProducts Y
  letI : ∀ E : S, Small.{v} (H.obj (op E.1)) :=
    fun E ↦ inferInstanceAs (Small.{v} (E.1 ⟶ Y))
  let ε : approximationObject.{v} H S ⟶ Y := approximationElement.{v} H S
  refine isIso_of_detecting_surjective_shift_injective S
    (fun {_} hz ↦ hS.detects_nonzero_objects hz) ε ?_ ?_
  · intro E
    exact comparison_surjective_on_generators H S E
  · intro E a b hab
    apply sub_eq_zero.mp
    apply shift_map_kernel_of_inverse_shift ε ?_ (a - b) ?_
    · intro k hk
      obtain ⟨F, ⟨e⟩⟩ := hshift E
      have hz : e.inv ≫ k = 0 := by
        apply (comparison_bijective_on_generators H S hS hshift F).injective
        change (e.inv ≫ k) ≫ ε = 0 ≫ ε
        rw [Category.assoc, hk, comp_zero, zero_comp]
      have h := congrArg (fun l ↦ e.hom ≫ l) hz
      simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, comp_zero] using h
    · rw [Preadditive.sub_comp]
      exact sub_eq_zero.mpr hab

end Reconstruction

end Criterion

section Representation

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [htri : IsTriangulated D]
  [HasCoproducts.{v} D]
variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{z}) [H.rightOp.IsHomological]
  [∀ J : Type v, PreservesLimitsOfShape (Discrete J) H]
variable (S : Set D) [Small.{v} S]
  [∀ E : shiftedGenerators (fun E : S ↦ E.1), Small.{v} (H.obj (op E.1))]

/-- The telescope used to represent `H`, after closing the supplied set under shifts.
This object does not use the Brown isomorphism theorem. -/
abbrev representationObject : D :=
  approximationObject.{v} H (shiftedGenerators (fun E : S ↦ E.1))

/-- The canonical forward comparison as a morphism in a common universe of types. -/
def comparison (Y : D) :
    ULift.{z} (Y ⟶ representationObject H S) ⟶ ULift.{v} (H.obj (op Y)) :=
  ↾fun f ↦ ULift.up (comparisonMap.{v} H (shiftedGenerators (fun E : S ↦ E.1)) Y f.down)

/-- Universe lifts preserve the exactness of a contravariant homological functor. -/
theorem ulift_rightOp_isHomological
    (K : Dᵒᵖ ⥤ AddCommGrpCat.{w}) [K.rightOp.IsHomological] :
    (K ⋙ AddCommGrpCat.uliftFunctor.{z}).rightOp.IsHomological := by
  change (K.rightOp ⋙ AddCommGrpCat.uliftFunctor.{z, w}.op).IsHomological
  refine { exact := ?_ }
  intro T hT
  rw [← ShortComplex.exact_unop_iff]
  apply (ShortComplex.ab_exact_iff _).mpr
  intro x hx
  have h := (ShortComplex.ab_exact_iff _).mp
    (K.rightOp.map_distinguished_exact T hT).unop
  obtain ⟨y, hy⟩ := h x.down (congrArg ULift.down hx)
  exact ⟨ULift.up y, congrArg ULift.up hy⟩

/-- The additive comparison in a common universe is the explicit forward map. -/
def liftedComparison :
    preadditiveYoneda.obj (representationObject H S) ⋙ AddCommGrpCat.uliftFunctor.{z} ⟶
      H ⋙ AddCommGrpCat.uliftFunctor.{v} where
  app Y := AddCommGrpCat.ofHom
    { toFun := fun f ↦ ULift.up (comparisonMap.{v} H
        (shiftedGenerators (fun E : S ↦ E.1)) Y.unop f.down)
      map_zero' := congrArg ULift.up (map_zero _)
      map_add' := fun f g ↦ congrArg ULift.up (map_add _ f.down g.down) }
  naturality := by
    intro Y Z f
    ext g
    change ULift.up (H.map (f.unop ≫ g.down).op _) =
      ULift.up (H.map f (H.map g.down.op _))
    rw [op_comp, H.map_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
include htri in
/-- The specified telescope comparison is invertible. Generator bijectivity propagates
through coproducts, shifts and distinguished triangles; applying the same approximation to
representable functors then reconstructs every object (Stacks 0GYG). -/
theorem comparison_isIso (hS : IsSet S) (Y : D) : IsIso (comparison H S Y) := by
  classical
  let S' := shiftedGenerators (fun E : S ↦ E.1)
  let η := liftedComparison H S
  let F := preadditiveYoneda.obj (representationObject H S) ⋙ AddCommGrpCat.uliftFunctor.{z}
  let G := H ⋙ AddCommGrpCat.uliftFunctor.{v}
  letI : (preadditiveYoneda.obj (representationObject H S)).rightOp.IsHomological :=
    representable_rightOp_isHomological _
  letI : F.rightOp.IsHomological := ulift_rightOp_isHomological _
  letI : G.rightOp.IsHomological := ulift_rightOp_isHomological H
  letI : ∀ I : Type v, PreservesLimitsOfShape (Discrete I)
      (preadditiveYoneda.obj (representationObject H S)) := representable_preservesProducts _
  letI : ∀ I : Type v, PreservesLimitsOfShape (Discrete I) F := fun _ ↦ inferInstance
  letI : ∀ I : Type v, PreservesLimitsOfShape (Discrete I) G := fun _ ↦ inferInstance
  have hη (E : S) (n : ℤ) : Function.Bijective (η.app (op (E.1⟦n⟧))) := by
    have hb := comparison_bijective_on_generators H S' (shiftedGenerators_isSet_of_isSet S hS)
      (shiftedGenerators_inverse_shift (fun E : S ↦ E.1)) ⟨E.1⟦n⟧, ⟨(E, n), rfl⟩⟩
    exact ULift.up_bijective.comp (hb.comp Equiv.ulift.bijective)
  let P : D → Prop := fun Z ↦ ∀ n : ℤ, IsIso (η.app (op (Z⟦n⟧)))
  have hiso : ∀ {Z W : D}, (Z ≅ W) → P Z → P W := by
    intro Z W e hZ n
    letI := hZ n
    exact comparison_iso_transport η ((shiftFunctor D n).mapIso e)
  have hshift : ∀ (Z : D) (n : ℤ), P Z → P (Z⟦n⟧) := by
    intro Z n hZ m
    letI := hZ (n + m)
    exact comparison_iso_transport η ((shiftFunctorAdd D n m).app Z)
  have hcoprod : ∀ (I : Type v) (Z : I → D), (∀ i, P (Z i)) → P (∐ Z) := by
    intro I Z hZ n
    let W := fun i ↦ (Z i)⟦n⟧
    have hw := comparison_coproduct η W (fun i ↦
      (ConcreteCategory.isIso_iff_bijective _).mp (hZ i n))
    letI : IsIso (η.app (op (∐ W))) := (ConcreteCategory.isIso_iff_bijective _).mpr hw
    exact comparison_iso_transport η (asIso (sigmaComparison (shiftFunctor D n) Z))
  have hcone : ∀ (T : Triangle D), T ∈ distTriang D → P T.obj₁ → P T.obj₂ → P T.obj₃ := by
    intro T hT h₁ h₂ n
    let T' := (shiftFunctor (Triangle D) n).obj T
    letI : IsIso (η.app (op T'.obj₁)) := by simpa [T', Triangle.shiftFunctor, Triangle.mk] using h₁ n
    letI : IsIso (η.app (op T'.obj₂)) := by simpa [T', Triangle.shiftFunctor, Triangle.mk] using h₂ n
    letI : IsIso (η.app (op (T'.obj₁⟦(1 : ℤ)⟧))) := by
      simpa [T', Triangle.shiftFunctor, Triangle.mk] using hshift T.obj₁ n h₁ (1 : ℤ)
    letI : IsIso (η.app (op (T'.obj₂⟦(1 : ℤ)⟧))) := by
      simpa [T', Triangle.shiftFunctor, Triangle.mk] using hshift T.obj₂ n h₂ (1 : ℤ)
    simpa [T', Triangle.shiftFunctor, Triangle.mk] using
      homological_comparison_third η T' (Triangle.shift_distinguished T hT n)
  have hall (Z : D) : P Z := by
    let hS' := shiftedGenerators_isSet_of_isSet S hS
    let hshift' := shiftedGenerators_inverse_shift (fun E : S ↦ E.1)
    let K := preadditiveYoneda.obj Z
    letI : K.rightOp.IsHomological := representable_rightOp_isHomological Z
    letI : ∀ I : Type v, PreservesLimitsOfShape (Discrete I) K := representable_preservesProducts Z
    letI : ∀ E : S', Small.{v} (K.obj (op E.1)) := fun E ↦ inferInstanceAs (Small.{v} (E.1 ⟶ Z))
    have hg : ∀ E : S', P E.1 := by
      rintro ⟨_, ⟨⟨E, n⟩, rfl⟩⟩
      apply hshift _ n
      intro m
      exact (ConcreteCategory.isIso_iff_bijective _).mpr (hη E m)
    have ha := approximation_mem K S' P hg hiso hcoprod hcone
    letI := representable_approximation_isIso Z S' hS' hshift'
    exact hiso (asIso (approximationElement.{v} K S')) ha
  letI := hall Y 0
  have hi := comparison_iso_transport η ((shiftFunctorZero D ℤ).app Y)
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  exact (ConcreteCategory.isIso_iff_bijective (η.app (op Y))).mp hi

/-- The inverse is uniquely determined by the explicit comparison map. No representing
object or arbitrary isomorphism is selected from a representability assertion. -/
def representationHomEquiv (hS : IsSet S) (Y : D) :
    (Y ⟶ representationObject H S) ≃ H.obj (op Y) := by
  letI := comparison_isIso H S hS Y
  exact (Equiv.ulift.symm.trans (asIso (comparison H S Y)).toEquiv).trans Equiv.ulift

/-- The unlifted comparison is bijective because its specified universe lift is invertible. -/
theorem comparisonMap_bijective (hS : IsSet S) (Y : D) :
    Function.Bijective
      (comparisonMap.{v} H (shiftedGenerators (fun E : S ↦ E.1)) Y) :=
  (representationHomEquiv H S hS Y).bijective

/-- Naturality of the forward comparison follows directly from functoriality. -/
theorem representationHomEquiv_comp (hS : IsSet S) {Y Y' : D}
    (f : Y' ⟶ Y) (g : Y ⟶ representationObject H S) :
    representationHomEquiv H S hS Y' (f ≫ g) =
      H.map f.op (representationHomEquiv H S hS Y g) := by
  change H.map (f ≫ g).op _ = H.map f.op (H.map g.op _)
  rw [op_comp, H.map_comp]
  rfl

end Representation

section SameUniverse

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasCoproducts.{v} D]
variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{v}) [H.rightOp.IsHomological]
  [∀ J : Type v, PreservesLimitsOfShape (Discrete J) H]

/-- The additive representing isomorphism has the constructed comparison as its forward
map; only its unique inverse uses `comparison_isIso`. -/
def representationIso (S : Set D) [Small.{v} S] (hS : IsSet S) :
    preadditiveYoneda.obj (representationObject H S) ≅ H :=
  NatIso.ofComponents (fun Y ↦
    ({ toEquiv := representationHomEquiv H S hS Y.unop
       map_add' := fun f g ↦
         (comparisonMap.{v} H (shiftedGenerators (fun E : S ↦ E.1)) Y.unop).map_add f g } :
      (Y.unop ⟶ representationObject H S) ≃+ H.obj Y).toAddCommGrpIso)
    (by
      intro Y Y' f
      ext g
      exact representationHomEquiv_comp H S hS f.unop g)

end SameUniverse

end Construction

section

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasCoproducts.{v} D]

/-- Stacks 0GYG, Lemma 13.39.1: a contravariant homological functor that sends direct sums to
products is represented when the source triangulated category has a Brown-representability set
small in the morphism universe. -/
@[stacks 0GYG, stacks 0GZB "generic representability criterion"]
theorem existsRepresentation
    (S : Set D) [Small.{v} S] (hS : IsSet S) (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    (hH : H.rightOp.IsHomological)
    [∀ J : Type v, PreservesLimitsOfShape (Discrete J) H] :
    ∃ X : D, Nonempty (preadditiveYoneda.obj X ≅ H) := by
  letI := hH
  exact ⟨Construction.representationObject H S, ⟨Construction.representationIso H S hS⟩⟩

/-- Explicit-preservation bridge for `existsRepresentation`; the canonical entry point uses
typeclass search for product preservation. -/
@[stacks 0GYG, stacks 0GZB "explicit preservation bridge"]
theorem existsRepresentation_of
    (S : Set D) [Small.{v} S] (hS : IsSet S) (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    (hH : H.rightOp.IsHomological)
    (hprod : ∀ J : Type v, PreservesLimitsOfShape (Discrete J) H) :
    ∃ X : D, Nonempty (preadditiveYoneda.obj X ≅ H) := by
  letI := hprod
  exact existsRepresentation S hS H hH

/-- The Brown-representability criterion also yields representability of the underlying
`Type`-valued functor, the standard form used by adjoint-functor arguments. -/
@[stacks 0GYG, stacks 0GZB "underlying representability"]
theorem isRepresentable
    (S : Set D) [Small.{v} S] (hS : IsSet S) (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    (hH : H.rightOp.IsHomological)
    [∀ J : Type v, PreservesLimitsOfShape (Discrete J) H] :
    (H ⋙ forget AddCommGrpCat).IsRepresentable := by
  letI := hH
  exact Functor.IsRepresentable.mk'
    (Functor.isoWhiskerRight (Construction.representationIso H S hS) (forget _))

/-- Explicit-preservation bridge for `isRepresentable`. -/
@[stacks 0GYG, stacks 0GZB "explicit representability bridge"]
theorem isRepresentable_of
    (S : Set D) [Small.{v} S] (hS : IsSet S) (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    (hH : H.rightOp.IsHomological)
    (hprod : ∀ J : Type v, PreservesLimitsOfShape (Discrete J) H) :
    (H ⋙ forget AddCommGrpCat).IsRepresentable := by
  letI := hprod
  exact isRepresentable S hS H hH

/-- Universe-lifted bridge from Brown representability for consumers whose target `Type`
universe is fixed one level higher. -/
@[stacks 0GYG, stacks 0GZB "universe-lifted representability"]
theorem isRepresentableUlift
    (S : Set D) [Small.{v} S] (hS : IsSet S) (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    (hH : H.rightOp.IsHomological)
    [∀ J : Type v, PreservesLimitsOfShape (Discrete J) H] :
    ((H ⋙ forget AddCommGrpCat) ⋙ uliftFunctor.{v}).IsRepresentable := by
  letI := isRepresentable S hS H hH
  infer_instance

/-- Explicit-preservation bridge for `isRepresentableUlift`. -/
@[stacks 0GYG, stacks 0GZB "explicit universe-lifted representability bridge"]
theorem isRepresentableUlift_of
    (S : Set D) [Small.{v} S] (hS : IsSet S) (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    (hH : H.rightOp.IsHomological)
    (hprod : ∀ J : Type v, PreservesLimitsOfShape (Discrete J) H) :
    ((H ⋙ forget AddCommGrpCat) ⋙ uliftFunctor.{v}).IsRepresentable := by
  letI := hprod
  exact isRepresentableUlift S hS H hH

/-- Stacks 0A8F, Lemma 13.38.1: a contravariant homological functor that sends coproducts to
products is represented on a compactly generated triangulated category. -/
@[stacks 0A8F]
theorem ofCompactGeneration (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    (hD : ∃ (I : Type v) (E : I → D),
      (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E)
    (hH : H.rightOp.IsHomological)
    [∀ J : Type v, PreservesLimitsOfShape (Discrete J) H] :
    ∃ X : D, Nonempty (preadditiveYoneda.obj X ≅ H) := by
  obtain ⟨I, E, hcompact, hgen⟩ := hD
  exact existsRepresentation (Construction.shiftedGenerators E)
    (Construction.shiftedGenerators_isSet E hcompact hgen) H hH

/-- Explicit-preservation bridge for compact-generation Brown representability. -/
@[stacks 0A8F "explicit preservation bridge"]
theorem ofCompactGeneration_of (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    (hD : ∃ (I : Type v) (E : I → D),
      (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E)
    (hH : H.rightOp.IsHomological)
    (hprod : ∀ J : Type v, PreservesLimitsOfShape (Discrete J) H) :
    ∃ X : D, Nonempty (preadditiveYoneda.obj X ≅ H) := by
  letI := hprod
  exact ofCompactGeneration H hD hH

/-- The compactly generated Brown theorem also gives representability of the underlying
`Type`-valued functor, the form used by adjoint-functor arguments. -/
@[stacks 0A8F]
theorem isRepresentable_ofCompactGeneration (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    (hD : ∃ (I : Type v) (E : I → D),
      (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E)
    (hH : H.rightOp.IsHomological)
    [∀ J : Type v, PreservesLimitsOfShape (Discrete J) H] :
    (H ⋙ forget AddCommGrpCat).IsRepresentable := by
  obtain ⟨I, E, hcompact, hgen⟩ := hD
  exact isRepresentable (Construction.shiftedGenerators E)
    (Construction.shiftedGenerators_isSet E hcompact hgen) H hH

/-- Explicit-preservation bridge for the `Type`-valued compact-generation theorem. -/
@[stacks 0A8F "explicit representability bridge"]
theorem isRepresentable_ofCompactGeneration_of
    (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    (hD : ∃ (I : Type v) (E : I → D),
      (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E)
    (hH : H.rightOp.IsHomological)
    (hprod : ∀ J : Type v, PreservesLimitsOfShape (Discrete J) H) :
    (H ⋙ forget AddCommGrpCat).IsRepresentable := by
  letI := hprod
  exact isRepresentable_ofCompactGeneration H hD hH

end

end BrownRepresentability

namespace Functor.Brown

universe v₁ v₂ u₁ u₂

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasZeroObject D] [HasZeroObject D']
  [HasShift D ℤ] [HasShift D' ℤ]
  [Preadditive D] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D']

variable [_root_.CategoryTheory.IsTriangulated D]
  [HasCoproducts.{v₁} D]

omit [_root_.CategoryTheory.IsTriangulated D]
  [HasCoproducts.{v₁} D] in
/-- The Hom functor used by Brown's adjoint construction is homological by the exactness
of Yoneda on the distinguished triangle obtained by applying `F`. -/
theorem homFunctor_rightOp_isHomological
    (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] (Y : D') :
    (F.op ⋙ preadditiveYoneda.obj Y).rightOp.IsHomological := by
  constructor
  intro T hT
  exact (preadditiveYoneda_map_distinguished _ (F.map_distinguished T hT) Y).op

omit [_root_.CategoryTheory.IsTriangulated D] [HasCoproducts.{v₁} D]
  [HasZeroObject D] [HasZeroObject D'] [Pretriangulated D] [Pretriangulated D']
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] in
/-- Coproduct preservation by `F` and the arbitrary-limit form of Yoneda imply product
preservation by the Hom functor, independently of its value universe. -/
theorem homFunctor_preservesProducts (F : D ⥤ D')
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) F] (Y : D') (J : Type v₁) :
    PreservesLimitsOfShape (Discrete J) (F.op ⋙ preadditiveYoneda.obj Y) := by
  letI : PreservesColimitsOfShape (Discrete J)ᵒᵖ F :=
    preservesColimitsOfShape_of_equiv (Discrete.opposite J).symm F
  letI : PreservesLimitsOfShape (Discrete J) F.op := preservesLimitsOfShape_op (Discrete J) F
  letI : PreservesLimitsOfShape (Discrete J)
      (preadditiveYoneda.obj Y ⋙ forget AddCommGrpCat) := by
    change PreservesLimitsOfShape (Discrete J) (yoneda.obj Y)
    infer_instance
  letI : PreservesLimitsOfShape (Discrete J) (preadditiveYoneda.obj Y) :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (forget AddCommGrpCat)
  infer_instance

/-- The object of the right adjoint is constructed before invoking the Brown isomorphism
law. In particular it needs no detecting or factorization proof for the set. -/
def rightAdjointObjectOfSet
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) F]
    (S : _root_.Set D) [Small.{v₁} S] (Y : D') : D := by
  letI : (F.op ⋙ preadditiveYoneda.obj Y).rightOp.IsHomological :=
    homFunctor_rightOp_isHomological F Y
  letI : ∀ J : Type v₁,
      PreservesLimitsOfShape (Discrete J) (F.op ⋙ preadditiveYoneda.obj Y) :=
    homFunctor_preservesProducts F Y
  letI : ∀ K : BrownRepresentability.Construction.shiftedGenerators (fun E : S ↦ E.1),
      Small.{v₁} ((F.op ⋙ preadditiveYoneda.obj Y).obj (op K.1)) :=
    fun K ↦ inferInstanceAs (Small.{v₁} (F.obj K.1 ⟶ Y))
  exact BrownRepresentability.Construction.representationObject
    (F.op ⋙ preadditiveYoneda.obj Y) S

/-- The right adjoint at `Y` is the Brown telescope for `Hom(F(-), Y)`. Its morphism
map only inverts the specified forward comparison, using its named bijectivity law. -/
def rightAdjointOfSet
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) F]
    (S : _root_.Set D) [Small.{v₁} S] (hS : BrownRepresentability.IsSet S) : D' ⥤ D := by
  letI (Y : D') : (F.op ⋙ preadditiveYoneda.obj Y).rightOp.IsHomological :=
    homFunctor_rightOp_isHomological F Y
  letI (Y : D') : ∀ J : Type v₁,
      PreservesLimitsOfShape (Discrete J) (F.op ⋙ preadditiveYoneda.obj Y) :=
    homFunctor_preservesProducts F Y
  letI (Y : D') :
      ∀ K : BrownRepresentability.Construction.shiftedGenerators (fun E : S ↦ E.1),
      Small.{v₁} ((F.op ⋙ preadditiveYoneda.obj Y).obj (op K.1)) :=
    fun K ↦ inferInstanceAs (Small.{v₁} (F.obj K.1 ⟶ Y))
  let e := fun X Y ↦
    (BrownRepresentability.Construction.representationHomEquiv
      (F.op ⋙ preadditiveYoneda.obj Y) S hS X).symm
  exact Adjunction.rightAdjointOfEquiv e (by
    intro X' X Y f g
    apply (BrownRepresentability.Construction.representationHomEquiv
      (F.op ⋙ preadditiveYoneda.obj Y) S hS X').injective
    rw [BrownRepresentability.Construction.representationHomEquiv_comp]
    exact (BrownRepresentability.Construction.representationHomEquiv
      (F.op ⋙ preadditiveYoneda.obj Y) S hS X').apply_symm_apply (F.map f ≫ g) |>.trans
        (congrArg (fun k ↦ F.map f ≫ k)
          ((BrownRepresentability.Construction.representationHomEquiv
            (F.op ⋙ preadditiveYoneda.obj Y) S hS X).apply_symm_apply g)).symm)

/-- Evaluation of the constructed functor recovers its explicitly constructed telescope. -/
@[simp]
theorem rightAdjointOfSet_obj
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) F]
    (S : _root_.Set D) [Small.{v₁} S] (hS : BrownRepresentability.IsSet S) (Y : D') :
    (rightAdjointOfSet F S hS).obj Y = rightAdjointObjectOfSet F S Y := rfl

/-- The adjunction on the constructed Brown-set right adjoint. -/
def adjunctionOfSet
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) F]
    (S : _root_.Set D) [Small.{v₁} S] (hS : BrownRepresentability.IsSet S) :
    F ⊣ rightAdjointOfSet F S hS := by
  letI (Y : D') : (F.op ⋙ preadditiveYoneda.obj Y).rightOp.IsHomological :=
    homFunctor_rightOp_isHomological F Y
  letI (Y : D') : ∀ J : Type v₁,
      PreservesLimitsOfShape (Discrete J) (F.op ⋙ preadditiveYoneda.obj Y) :=
    homFunctor_preservesProducts F Y
  letI (Y : D') :
      ∀ K : BrownRepresentability.Construction.shiftedGenerators (fun E : S ↦ E.1),
      Small.{v₁} ((F.op ⋙ preadditiveYoneda.obj Y).obj (op K.1)) :=
    fun K ↦ inferInstanceAs (Small.{v₁} (F.obj K.1 ⟶ Y))
  let e := fun X Y ↦
    (BrownRepresentability.Construction.representationHomEquiv
      (F.op ⋙ preadditiveYoneda.obj Y) S hS X).symm
  exact Adjunction.adjunctionOfEquivRight e (by
    intro X' X Y f g
    apply (BrownRepresentability.Construction.representationHomEquiv
      (F.op ⋙ preadditiveYoneda.obj Y) S hS X').injective
    rw [BrownRepresentability.Construction.representationHomEquiv_comp]
    exact (BrownRepresentability.Construction.representationHomEquiv
      (F.op ⋙ preadditiveYoneda.obj Y) S hS X').apply_symm_apply (F.map f ≫ g) |>.trans
        (congrArg (fun k ↦ F.map f ≫ k)
          ((BrownRepresentability.Construction.representationHomEquiv
            (F.op ⋙ preadditiveYoneda.obj Y) S hS X).apply_symm_apply g)).symm)

namespace Compact

/-- The right adjoint for a specified compact generating family, using the same telescope
construction as the general Brown-set criterion. -/
def rightAdjointOfGenerators {I : Type v₁} (E : I → D)
    (hcompact : ∀ i, IsCompactObject (E i)) (hgen : IsGeneratingFamily E)
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) F] : D' ⥤ D :=
  rightAdjointOfSet F (BrownRepresentability.Construction.shiftedGenerators E)
    (BrownRepresentability.Construction.shiftedGenerators_isSet E hcompact hgen)

/-- The adjunction on the specified telescope-valued functor. -/
def adjunctionOfGenerators {I : Type v₁} (E : I → D)
    (hcompact : ∀ i, IsCompactObject (E i)) (hgen : IsGeneratingFamily E)
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) F] :
    F ⊣ rightAdjointOfGenerators E hcompact hgen F :=
  adjunctionOfSet F (BrownRepresentability.Construction.shiftedGenerators E)
    (BrownRepresentability.Construction.shiftedGenerators_isSet E hcompact hgen)

/-- Stacks 0A8G: an exact coproduct-preserving functor out of a compactly generated
triangulated category is a left adjoint. -/
@[stacks 0A8G]
theorem isLeftAdjoint
    (hD : ∃ (I : Type v₁) (E : I → D),
      (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E)
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) F] :
    F.IsLeftAdjoint := by
  obtain ⟨I, E, hcompact, hgen⟩ := hD
  exact (adjunctionOfGenerators E hcompact hgen F).isLeftAdjoint

/-- The right adjoint supplied by compact-generation Brown representability is triangulated for
the canonical shift comparison induced by its adjunction. -/
@[stacks 0A8G]
theorem hasTriangulatedRightAdjoint
    (hD : ∃ (I : Type v₁) (E : I → D),
      (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E)
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) F] :
    ∃ (G : D' ⥤ D) (adj : F ⊣ G),
      G.IsTriangulatedWith (adj.rightAdjointCommShift ℤ) := by
  obtain ⟨I, E, hcompact, hgen⟩ := hD
  let adj := adjunctionOfGenerators E hcompact hgen F
  refine ⟨rightAdjointOfGenerators E hcompact hgen F, adj, ?_⟩
  letI := adj.rightAdjointCommShift ℤ
  letI := adj.commShift_of_leftAdjoint ℤ
  exact adj.isTriangulated_rightAdjoint

end Compact

namespace Set

/-- A Brown-representability set small in the morphism universe makes every exact
coproduct-preserving functor out of the source category a left adjoint. -/
@[stacks 0GZB "generic left-adjoint criterion"]
theorem isLeftAdjoint
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) F]
    (hD : ∃ S : _root_.Set D, Small.{v₁} S ∧ BrownRepresentability.IsSet S) :
    F.IsLeftAdjoint := by
  obtain ⟨S, hsmall, hS⟩ := hD
  letI := hsmall
  exact (adjunctionOfSet F S hS).isLeftAdjoint

/-- Stacks 0GYH: under the small Brown-set hypothesis, an exact coproduct-preserving functor
has a triangulated right adjoint. -/
@[stacks 0GYH, stacks 0GZB "generic triangulated-right-adjoint criterion"]
theorem hasTriangulatedRightAdjoint
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) F]
    (hD : ∃ S : _root_.Set D, Small.{v₁} S ∧ BrownRepresentability.IsSet S) :
    ∃ (G : D' ⥤ D) (adj : F ⊣ G),
      G.IsTriangulatedWith (adj.rightAdjointCommShift ℤ) := by
  obtain ⟨S, hsmall, hS⟩ := hD
  letI := hsmall
  let adj := adjunctionOfSet F S hS
  refine ⟨rightAdjointOfSet F S hS, adj, ?_⟩
  letI := adj.rightAdjointCommShift ℤ
  letI := adj.commShift_of_leftAdjoint ℤ
  exact adj.isTriangulated_rightAdjoint

end Set

end Functor.Brown

end CategoryTheory
