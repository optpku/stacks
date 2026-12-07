module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactResolution
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

universe u

namespace CompactModule

section ScalarCore

set_option backward.isDefEq.respectTransparency false

variable (Λ : Type u) [Ring Λ] (M : CompactModule Λ)

/-- The largest scalar-stable subgroup contained in an additive subgroup.
Its elements are specified by all scalar multiples, without choosing a refinement. -/
def scalarCore (A : OpenAddSubgroup M.toModule) : Submodule Λ M.toModule where
  carrier := {m | ∀ a : Λ, a • m ∈ (A : Set M.toModule)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy a
    rw [smul_add]
    exact A.add_mem (hx a) (hy a)
  smul_mem' := by
    intro a x hx b
    simpa only [mul_smul] using hx (b * a)

@[simp]
theorem mem_scalarCore (A : OpenAddSubgroup M.toModule) (m : M.toModule) :
    m ∈ scalarCore Λ M A ↔ ∀ a : Λ, a • m ∈ (A : Set M.toModule) := Iff.rfl

theorem scalarCore_le (A : OpenAddSubgroup M.toModule) :
    (scalarCore Λ M A : Set M.toModule) ⊆ A := by
  intro m hm
  simpa only [one_smul] using hm 1

/-- Only the finiteness of the scalars is needed for openness of the scalar core. -/
theorem scalarCore_isOpen [Finite Λ] (A : OpenAddSubgroup M.toModule) :
    IsOpen (scalarCore Λ M A : Set M.toModule) := by
  change IsOpen {m : M.toModule | ∀ a : Λ, a • m ∈ (A : Set M.toModule)}
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun a ↦ A.isOpen.preimage (continuous_const_smul a)

end ScalarCore

end CompactModule

namespace CompactRepresentation

variable (Λ G : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Finite continuous quotient indices: actual open invariant submodules. -/
structure OpenInvariantSubmodule (M : Cat Λ G) where
  submodule : Submodule Λ M.obj.V.toModule
  isOpen : IsOpen (submodule : Set M.obj.V.toModule)
  stable : ∀ g : G, submodule ≤ submodule.comap (CompactModule.linear Λ (M.obj.ρ g))

namespace OpenInvariantSubmodule

variable {Λ G} {M : Cat Λ G}

instance : Preorder (OpenInvariantSubmodule Λ G M) where
  le U V := U.submodule ≤ V.submodule
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans

section Neighborhoods

set_option backward.isDefEq.respectTransparency false

omit [Finite Λ] [IsTopologicalGroup G] in
/-- The invariant core is the intersection of the actual action preimages. -/
def invariantCore (U : Submodule Λ M.obj.V.toModule) : Submodule Λ M.obj.V.toModule :=
  ⨅ g : G, U.comap (CompactModule.linear Λ (M.obj.ρ g))

omit [Finite Λ] [IsTopologicalGroup G] in
theorem mem_invariantCore (U : Submodule Λ M.obj.V.toModule) (m : M.obj.V.toModule) :
    m ∈ invariantCore U ↔ ∀ g : G, CompactModule.linear Λ (M.obj.ρ g) m ∈ U := by
  simp only [invariantCore, Submodule.mem_iInf, Submodule.mem_comap]

omit [Finite Λ] [IsTopologicalGroup G] in
theorem invariantCore_le (U : Submodule Λ M.obj.V.toModule) : invariantCore U ≤ U := by
  intro m hm
  have h := (mem_invariantCore U m).mp hm 1
  rw [map_one] at h
  exact h

omit [Finite Λ] [IsTopologicalGroup G] in
theorem invariantCore_stable (U : Submodule Λ M.obj.V.toModule) (g : G) :
    invariantCore U ≤ (invariantCore U).comap (CompactModule.linear Λ (M.obj.ρ g)) := by
  intro m hm
  apply (mem_invariantCore U _).mpr
  intro h
  have hh := (mem_invariantCore U m).mp hm (h * g)
  rw [map_mul] at hh
  exact hh

omit [Finite Λ] [IsTopologicalGroup G] in
/-- Compactness of the acting group makes its invariant core open. Joint continuity
gives a uniform neighbourhood at zero by the compact tube lemma. -/
theorem invariantCore_isOpen [CompactSpace G] (U : Submodule Λ M.obj.V.toModule)
    (hU : IsOpen (U : Set M.obj.V.toModule)) :
    IsOpen (invariantCore U : Set M.obj.V.toModule) := by
  apply (invariantCore U).toAddSubgroup.isOpen_of_mem_nhds (g := 0)
  change ∀ᶠ m in nhds (0 : M.obj.V.toModule), m ∈ invariantCore U
  have h := (isCompact_univ : IsCompact (Set.univ : Set G)).eventually_forall_of_forall_eventually
    (x₀ := (0 : M.obj.V.toModule))
    (P := fun m g ↦ CompactModule.linear Λ (M.obj.ρ g) m ∈ U) (by
      intro g _
      exact (hU.preimage (M.property.comp (continuous_snd.prodMk continuous_fst))).mem_nhds
        (by
          change CompactModule.linear Λ (M.obj.ρ g) 0 ∈ U
          simpa only [map_zero] using U.zero_mem))
  simpa only [Set.mem_univ, forall_true_left, ← mem_invariantCore] using h

/-- An explicit open invariant refinement of an open additive subgroup. -/
def ofOpenAddSubgroup [CompactSpace G] (A : OpenAddSubgroup M.obj.V.toModule) :
    OpenInvariantSubmodule Λ G M where
  submodule := invariantCore (CompactModule.scalarCore Λ M.obj.V A)
  isOpen := invariantCore_isOpen _ (CompactModule.scalarCore_isOpen Λ M.obj.V A)
  stable := invariantCore_stable _

omit [IsTopologicalGroup G] in
theorem ofOpenAddSubgroup_le [CompactSpace G] (A : OpenAddSubgroup M.obj.V.toModule) :
    ((ofOpenAddSubgroup A).submodule : Set M.obj.V.toModule) ⊆ A := by
  intro m hm
  exact CompactModule.scalarCore_le Λ M.obj.V A (invariantCore_le _ hm)

omit [IsTopologicalGroup G] in
/-- Open invariant submodules are cofinal among all neighbourhoods of zero. -/
theorem exists_le_nhds_zero [CompactSpace G] (V : Set M.obj.V.toModule)
    (hV : V ∈ nhds (0 : M.obj.V.toModule)) :
    ∃ U : OpenInvariantSubmodule Λ G M, (U.submodule : Set M.obj.V.toModule) ⊆ V := by
  obtain ⟨A, _, hA⟩ := (CompactModule.finiteCoefficient_nhds_zero_hasBasis Λ M.obj.V).mem_iff.mp hV
  exact ⟨ofOpenAddSubgroup A, (ofOpenAddSubgroup_le A).trans hA⟩

omit [IsTopologicalGroup G] in
theorem nhds_zero_hasBasis [CompactSpace G] :
    (nhds (0 : M.obj.V.toModule)).HasBasis
      (fun _ : OpenInvariantSubmodule Λ G M ↦ True) (fun U ↦ (U.submodule : Set _)) := by
  refine ⟨fun V ↦ ⟨fun hV ↦ ?_, ?_⟩⟩
  · obtain ⟨U, hU⟩ := exists_le_nhds_zero V hV
    exact ⟨U, trivial, hU⟩
  · rintro ⟨U, _, hU⟩
    exact Filter.mem_of_superset (U.isOpen.mem_nhds U.submodule.zero_mem) hU

/-- Binary intersections remain actual open invariant submodules. -/
def inf (U V : OpenInvariantSubmodule Λ G M) : OpenInvariantSubmodule Λ G M where
  submodule := U.submodule ⊓ V.submodule
  isOpen := U.isOpen.inter V.isOpen
  stable := by
    intro g m hm
    exact ⟨U.stable g hm.1, V.stable g hm.2⟩

omit [Finite Λ] [IsTopologicalGroup G] in
@[simp]
theorem mem_inf (U V : OpenInvariantSubmodule Λ G M) (m : M.obj.V.toModule) :
    m ∈ (U.inf V).submodule ↔ m ∈ U.submodule ∧ m ∈ V.submodule := Iff.rfl

/-- The empty intersection is the whole module; every finite intersection is an index. -/
def finsetInf (s : Finset (OpenInvariantSubmodule Λ G M)) : OpenInvariantSubmodule Λ G M where
  submodule := ⨅ U ∈ s, U.submodule
  isOpen := by
    simpa only [Submodule.coe_iInf] using
      (isOpen_biInter_finset (s := s) fun U _ ↦ U.isOpen)
  stable := by
    intro g m hm
    change CompactModule.linear Λ (M.obj.ρ g) m ∈ ⨅ U ∈ s, U.submodule
    simp only [Submodule.mem_iInf] at hm ⊢
    exact fun U hU ↦ U.stable g (hm U hU)

omit [Finite Λ] [IsTopologicalGroup G] in
@[simp]
theorem mem_finsetInf (s : Finset (OpenInvariantSubmodule Λ G M)) (m : M.obj.V.toModule) :
    m ∈ (finsetInf s).submodule ↔ ∀ U ∈ s, m ∈ U.submodule := by
  simp only [finsetInf, Submodule.mem_iInf]

omit [Finite Λ] [IsTopologicalGroup G] in
theorem finsetInf_le (s : Finset (OpenInvariantSubmodule Λ G M))
    (U : OpenInvariantSubmodule Λ G M) (hU : U ∈ s) : finsetInf s ≤ U := by
  change (⨅ V ∈ s, V.submodule) ≤ U.submodule
  exact (iInf_le _ U).trans (iInf_le _ hU)

omit [IsTopologicalGroup G] in
/-- The cofinal invariant neighbourhoods separate points of the Hausdorff module. -/
theorem eq_zero_of_mem [CompactSpace G] (m : M.obj.V.toModule)
    (hm : ∀ U : OpenInvariantSubmodule Λ G M, m ∈ U.submodule) : m = 0 := by
  by_contra h
  have hV : ({m}ᶜ : Set M.obj.V.toModule) ∈ nhds (0 : M.obj.V.toModule) :=
    isOpen_compl_singleton.mem_nhds (by simpa only [Set.mem_compl_iff,
      Set.mem_singleton_iff] using Ne.symm h)
  obtain ⟨U, hU⟩ := exists_le_nhds_zero _ hV
  exact hU (hm U) rfl

omit [IsTopologicalGroup G] in
theorem iInf_submodule_eq_bot [CompactSpace G] :
    (⨅ U : OpenInvariantSubmodule Λ G M, U.submodule) = ⊥ := by
  apply le_antisymm _ bot_le
  intro m hm
  apply (Submodule.mem_bot Λ).mpr
  exact eq_zero_of_mem m (by simpa only [Submodule.mem_iInf] using hm)

end Neighborhoods

def quotient (U : OpenInvariantSubmodule Λ G M) := M.obj.V.toModule ⧸ U.submodule

instance (U : OpenInvariantSubmodule Λ G M) : AddCommGroup (quotient U) :=
  inferInstanceAs (AddCommGroup (M.obj.V.toModule ⧸ U.submodule))
instance (U : OpenInvariantSubmodule Λ G M) : Module Λ (quotient U) :=
  inferInstanceAs (Module Λ (M.obj.V.toModule ⧸ U.submodule))

instance finite_quotient (U : OpenInvariantSubmodule Λ G M) : Finite (quotient U) :=
  AddSubgroup.quotient_finite_of_isOpen U.submodule.toAddSubgroup U.isOpen

/-- The actual descended group action on the finite coefficient quotient. -/
def action (U : OpenInvariantSubmodule Λ G M) (g : G) : quotient U →ₗ[Λ] quotient U :=
  U.submodule.mapQ U.submodule (CompactModule.linear Λ (M.obj.ρ g)) (U.stable g)

def quotientMap {U V : OpenInvariantSubmodule Λ G M} (h : U ≤ V) :
    quotient U →ₗ[Λ] quotient V :=
  U.submodule.mapQ V.submodule LinearMap.id h

omit [Finite Λ] [IsTopologicalGroup G] in
theorem quotientMap_action {U V : OpenInvariantSubmodule Λ G M} (h : U ≤ V)
    (g : G) (x : quotient U) :
    quotientMap h (action U g x) = action V g (quotientMap h x) := by
  obtain ⟨m, rfl⟩ := U.submodule.mkQ_surjective x
  rfl

/-- Group-basis balancing for the RIGHT trivial module Λ and LEFT finite
quotient M/U. This is the explicit relative tensor presentation over Λ[G];
the continuous finite action factors through a finite group quotient. -/
def tensorRelations (U : OpenInvariantSubmodule Λ G M) :
    Submodule Λ (Λ ⊗[Λ] quotient U) :=
  Submodule.span Λ (Set.range (fun gax : G × Λ × quotient U ↦
    gax.2.1 ⊗ₜ[Λ] action U gax.1 gax.2.2 - gax.2.1 ⊗ₜ[Λ] gax.2.2))

def tensorCarrier (U : OpenInvariantSubmodule Λ G M) :=
  (Λ ⊗[Λ] quotient U) ⧸ tensorRelations U

instance (U : OpenInvariantSubmodule Λ G M) : AddCommGroup (tensorCarrier U) :=
  inferInstanceAs (AddCommGroup ((Λ ⊗[Λ] quotient U) ⧸ tensorRelations U))
instance (U : OpenInvariantSubmodule Λ G M) : Module Λ (tensorCarrier U) :=
  inferInstanceAs (Module Λ ((Λ ⊗[Λ] quotient U) ⧸ tensorRelations U))
instance finite_tensor (U : OpenInvariantSubmodule Λ G M) : Finite (tensorCarrier U) := by
  haveI : Finite (Λ ⊗[Λ] quotient U) :=
    Finite.of_surjective (TensorProduct.lid Λ (quotient U)).symm
      (TensorProduct.lid Λ (quotient U)).symm.surjective
  exact Finite.of_surjective (tensorRelations U).mkQ (tensorRelations U).mkQ_surjective

/-- Actual finite discrete tensor stage. -/
def tensorStage (U : OpenInvariantSubmodule Λ G M) : CompactModule Λ := by
  letI : TopologicalSpace (tensorCarrier U) := ⊥
  letI : DiscreteTopology (tensorCarrier U) := ⟨rfl⟩
  letI : ContinuousConstSMul Λ (tensorCarrier U) := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  exact { toModule := ModuleCat.of Λ (tensorCarrier U) }

def tensorMap {U V : OpenInvariantSubmodule Λ G M} (h : U ≤ V) : tensorStage U ⟶ tensorStage V :=
  { toLinearMap := (tensorRelations U).mapQ (tensorRelations V)
      (TensorProduct.map (LinearMap.id : Λ →ₗ[Λ] Λ) (quotientMap h)) (by
        apply Submodule.span_le.mpr
        rintro _ ⟨⟨g, a, x⟩, rfl⟩
        change TensorProduct.map (LinearMap.id : Λ →ₗ[Λ] Λ) (quotientMap h)
          (a ⊗ₜ[Λ] action U g x - a ⊗ₜ[Λ] x) ∈ tensorRelations V
        simp only [map_sub, TensorProduct.map_tmul, LinearMap.id_apply,
          quotientMap_action]
        exact Submodule.subset_span ⟨(g, a, quotientMap h x), rfl⟩)
    cont := by
      letI : DiscreteTopology (tensorStage U).toModule := ⟨rfl⟩
      exact continuous_of_discreteTopology }

/-- Projection m ↦ [1 ⊗ (m mod U)], before taking compact coinvariants. -/
def projection (U : OpenInvariantSubmodule Λ G M) : M.obj.V.toModule →ₗ[Λ] tensorCarrier U :=
  (tensorRelations U).mkQ.comp
    ((TensorProduct.mk Λ Λ (quotient U) 1).comp U.submodule.mkQ)

omit [Finite Λ] [IsTopologicalGroup G] in
theorem projection_continuous (U : OpenInvariantSubmodule Λ G M) :
    @Continuous M.obj.V.toModule (tensorStage U).toModule
      inferInstance (tensorStage U).topology (projection U) := by
  letI : TopologicalSpace (quotient U) :=
    inferInstanceAs (TopologicalSpace (M.obj.V.toModule ⧸ U.submodule))
  letI : TopologicalSpace (tensorCarrier U) := (tensorStage U).topology
  letI : DiscreteTopology (quotient U) :=
    QuotientAddGroup.discreteTopology (N := U.submodule.toAddSubgroup) U.isOpen
  exact (continuous_of_discreteTopology (β := tensorCarrier U) (f := fun x : quotient U ↦
    (tensorRelations U).mkQ (1 ⊗ₜ[Λ] x))).comp U.submodule.continuous_mkQ

omit [Finite Λ] [IsTopologicalGroup G] in
theorem projection_surjective (U : OpenInvariantSubmodule Λ G M) :
    Function.Surjective (projection U) := by
  intro x
  obtain ⟨t, rfl⟩ := (tensorRelations U).mkQ_surjective x
  obtain ⟨b, hb⟩ := (TensorProduct.lid Λ (quotient U)).symm.surjective t
  obtain ⟨m, rfl⟩ := U.submodule.mkQ_surjective b
  refine ⟨m, ?_⟩
  change (tensorRelations U).mkQ (1 ⊗ₜ[Λ] U.submodule.mkQ m) =
    (tensorRelations U).mkQ t
  rw [← hb]
  rfl

omit [Finite Λ] [IsTopologicalGroup G] in
set_option backward.isDefEq.respectTransparency false in
/-- A stage whose submodule contains the closed action relations detects its
ordinary coefficient quotient, since its tensor relations are all zero. -/
theorem projection_eq_zero_iff_of_relations_le (U : OpenInvariantSubmodule Λ G M)
    (hR : relations Λ G M ≤ U.submodule) (m : M.obj.V.toModule) :
    projection U m = 0 ↔ m ∈ U.submodule := by
  have hact (g : G) (x : quotient U) : action U g x = x := by
    obtain ⟨n, rfl⟩ := U.submodule.mkQ_surjective x
    change U.submodule.mkQ (CompactModule.linear Λ (M.obj.ρ g) n) = U.submodule.mkQ n
    apply (Submodule.Quotient.eq U.submodule).mpr
    apply hR
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span ⟨(g, n), rfl⟩
  have hT : tensorRelations U = ⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, a, x⟩, rfl⟩
    change a ⊗ₜ[Λ] action U g x - a ⊗ₜ[Λ] x ∈ (⊥ : Submodule Λ (Λ ⊗[Λ] quotient U))
    rw [hact, sub_self]
    exact (⊥ : Submodule Λ (Λ ⊗[Λ] quotient U)).zero_mem
  constructor
  · intro hm
    change (tensorRelations U).mkQ (1 ⊗ₜ[Λ] U.submodule.mkQ m) = 0 at hm
    have ht := (Submodule.Quotient.mk_eq_zero (tensorRelations U)).mp hm
    rw [hT] at ht
    have ht0 := (Submodule.mem_bot Λ).mp ht
    have hq : U.submodule.mkQ m = 0 := by
      simpa only [TensorProduct.lid_tmul, one_smul, map_zero] using
        congrArg (TensorProduct.lid Λ (quotient U)) ht0
    exact (Submodule.Quotient.mk_eq_zero U.submodule).mp hq
  · intro hm
    have hm0 : (U.submodule.mkQ m : quotient U) = 0 :=
      (Submodule.Quotient.mk_eq_zero U.submodule).mpr hm
    exact (congrArg (fun x : quotient U ↦ (tensorRelations U).mkQ (1 ⊗ₜ[Λ] x)) hm0).trans
      (by simp)

set_option backward.isDefEq.respectTransparency false in
theorem relations_le_kernel (U : OpenInvariantSubmodule Λ G M) :
    relations Λ G M ≤ LinearMap.ker (projection U) := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, x⟩, rfl⟩
    change projection U (CompactModule.linear Λ (M.obj.ρ g) x - x) = 0
    rw [map_sub, sub_eq_zero]
    change (tensorRelations U).mkQ (1 ⊗ₜ[Λ] action U g (U.submodule.mkQ x)) =
      (tensorRelations U).mkQ (1 ⊗ₜ[Λ] U.submodule.mkQ x)
    apply (Submodule.Quotient.eq (tensorRelations U)).2
    exact Submodule.subset_span ⟨(g, 1, U.submodule.mkQ x), rfl⟩
  · change IsClosed ((projection U) ⁻¹' ({0} : Set (tensorStage U).toModule))
    letI : TopologicalSpace (tensorCarrier U) := (tensorStage U).topology
    letI : T2Space (tensorCarrier U) := (tensorStage U).t2
    exact isClosed_singleton.preimage (projection_continuous U)

/-- The actual quotient map from continuous coinvariants to each tensor stage. -/
def fromCoinvariants (U : OpenInvariantSubmodule Λ G M) :
    coinvariants Λ G M ⟶ tensorStage U :=
  { toLinearMap := (relations Λ G M).liftQ (projection U) (relations_le_kernel U)
    cont := continuous_quot_lift _ (projection_continuous U) }

end OpenInvariantSubmodule

set_option backward.isDefEq.respectTransparency false in
/-- All finite tensor stages and their actual quotient-induced maps. -/
def finiteTensorDiagram (M : Cat Λ G) : OpenInvariantSubmodule Λ G M ⥤ CompactModule Λ where
  obj := OpenInvariantSubmodule.tensorStage
  map f := OpenInvariantSubmodule.tensorMap (leOfHom f)
  map_id := by
    intro U
    apply ContinuousLinearMap.ext
    intro x
    change (show U.tensorStage.toModule →L[Λ] U.tensorStage.toModule from
      OpenInvariantSubmodule.tensorMap _) x = x
    obtain ⟨t, rfl⟩ := (OpenInvariantSubmodule.tensorRelations U).mkQ_surjective x
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b =>
        obtain ⟨m, rfl⟩ := U.submodule.mkQ_surjective b
        rfl
    | add x y hx hy =>
        simpa only [map_add, ContinuousLinearMap.map_add] using congrArg₂ (· + ·) hx hy
  map_comp := by
    intro U V W f g
    apply ContinuousLinearMap.ext
    intro x
    change (show U.tensorStage.toModule →L[Λ] W.tensorStage.toModule from
      OpenInvariantSubmodule.tensorMap _) x =
      (show V.tensorStage.toModule →L[Λ] W.tensorStage.toModule from
        OpenInvariantSubmodule.tensorMap _) ((show U.tensorStage.toModule →L[Λ]
          V.tensorStage.toModule from OpenInvariantSubmodule.tensorMap _) x)
    obtain ⟨t, rfl⟩ := (OpenInvariantSubmodule.tensorRelations U).mkQ_surjective x
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b =>
        obtain ⟨m, rfl⟩ := U.submodule.mkQ_surjective b
        rfl
    | add x y hx hy =>
        simpa only [map_add, ContinuousLinearMap.map_add] using congrArg₂ (· + ·) hx hy

set_option backward.isDefEq.respectTransparency false in
/-- Compatible families form a closed submodule of the product of the finite
tensor stages. This construction supplies the limit data without duality. -/
def finiteTensorThreads (M : Cat Λ G) :
    Submodule Λ (∀ U : OpenInvariantSubmodule Λ G M,
      (OpenInvariantSubmodule.tensorStage U).toModule) where
  carrier := {x | ∀ (U V : OpenInvariantSubmodule Λ G M) (f : U ⟶ V),
    CompactModule.linear Λ ((finiteTensorDiagram Λ G M).map f) (x U) = x V}
  zero_mem' := by
    intro U V f
    exact LinearMap.map_zero _
  add_mem' := by
    intro x y hx hy U V f
    change CompactModule.linear Λ ((finiteTensorDiagram Λ G M).map f)
      (x U + y U) = x V + y V
    rw [LinearMap.map_add, hx U V f, hy U V f]
  smul_mem' := by
    intro a x hx U V f
    change CompactModule.linear Λ ((finiteTensorDiagram Λ G M).map f)
      (a • x U) = a • x V
    rw [LinearMap.map_smul, hx U V f]

/-- Compactness supplies a simultaneous representative for every compatible
family of finite tensors. This does not require compactness of the group. -/
theorem finiteTensorThreads_exists_representative (M : Cat Λ G)
    (x : finiteTensorThreads Λ G M) :
    ∃ m : M.obj.V.toModule, ∀ U : OpenInvariantSubmodule Λ G M,
      OpenInvariantSubmodule.projection U m = x.val U := by
  letI : Nonempty (OpenInvariantSubmodule Λ G M) :=
    ⟨⟨⊤, isOpen_univ, fun _ ↦ le_top⟩⟩
  let fibers (U : OpenInvariantSubmodule Λ G M) : Set M.obj.V.toModule :=
    {m | OpenInvariantSubmodule.projection U m = x.val U}
  have hc (U : OpenInvariantSubmodule Λ G M) : IsClosed (fibers U) :=
    by
      letI : TopologicalSpace (OpenInvariantSubmodule.tensorCarrier U) :=
        (OpenInvariantSubmodule.tensorStage U).topology
      letI : T2Space (OpenInvariantSubmodule.tensorCarrier U) :=
        (OpenInvariantSubmodule.tensorStage U).t2
      exact isClosed_eq (OpenInvariantSubmodule.projection_continuous U) continuous_const
  have hmono {U V : OpenInvariantSubmodule Λ G M} (h : U ≤ V) :
      fibers U ⊆ fibers V := by
    intro m hm
    have hx := x.property U V (homOfLE h)
    change CompactModule.linear Λ (OpenInvariantSubmodule.tensorMap h)
      (x.val U) = x.val V at hx
    rw [← hm] at hx
    exact hx
  have hd : Directed (· ⊇ ·) fibers := by
    intro U V
    let W : OpenInvariantSubmodule Λ G M :=
      ⟨U.submodule ⊓ V.submodule, U.isOpen.inter V.isOpen, by
        intro g m hm
        exact ⟨U.stable g hm.1, V.stable g hm.2⟩⟩
    have hWU : W ≤ U := show U.submodule ⊓ V.submodule ≤ U.submodule from inf_le_left
    have hWV : W ≤ V := show U.submodule ⊓ V.submodule ≤ V.submodule from inf_le_right
    exact ⟨W, hmono hWU, hmono hWV⟩
  obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    fibers hd (fun U ↦ OpenInvariantSubmodule.projection_surjective U (x.val U))
    (fun U ↦ (hc U).isCompact) hc
  exact ⟨m, Set.mem_iInter.mp hm⟩

omit [Finite Λ] [IsTopologicalGroup G] in
theorem finiteTensorThreads_isClosed (M : Cat Λ G) :
    IsClosed (finiteTensorThreads Λ G M).carrier := by
  change IsClosed {x : ∀ U : OpenInvariantSubmodule Λ G M,
      (OpenInvariantSubmodule.tensorStage U).toModule |
    ∀ (U V : OpenInvariantSubmodule Λ G M) (f : U ⟶ V),
    CompactModule.linear Λ ((finiteTensorDiagram Λ G M).map f) (x U) = x V}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun U ↦ isClosed_iInter fun V ↦ isClosed_iInter fun f ↦
    isClosed_eq (X := (OpenInvariantSubmodule.tensorStage V).toModule)
      ((show (OpenInvariantSubmodule.tensorStage U).toModule →L[Λ]
      (OpenInvariantSubmodule.tensorStage V).toModule from
        (finiteTensorDiagram Λ G M).map f).continuous.comp
      (continuous_apply U)) (continuous_apply V)

/-- The actual inverse-limit cone, with coordinate projections. -/
def finiteTensorLimitCone (M : Cat Λ G) : Cone (finiteTensorDiagram Λ G M) := by
  letI : CompactSpace (finiteTensorThreads Λ G M) :=
    isCompact_iff_compactSpace.mp (finiteTensorThreads_isClosed Λ G M).isCompact
  letI : ContinuousConstSMul Λ (finiteTensorThreads Λ G M) :=
    Topology.IsInducing.subtypeVal.continuousConstSMul id rfl
  exact
    { pt := { toModule := ModuleCat.of Λ (finiteTensorThreads Λ G M) }
      π :=
        { app := fun U ↦
            { toLinearMap := (LinearMap.proj U).comp (finiteTensorThreads Λ G M).subtype
              cont := (continuous_apply U).comp continuous_subtype_val }
          naturality := by
            intro U V f
            apply ContinuousLinearMap.ext
            intro x
            exact (x.property U V f).symm } }

set_option backward.isDefEq.respectTransparency false in
def finiteTensorLimitCone_isLimit (M : Cat Λ G) :
    IsLimit (finiteTensorLimitCone Λ G M) where
  lift s :=
    { toLinearMap :=
        { toFun := fun x ↦ ⟨fun U ↦ CompactModule.linear Λ (s.π.app U) x, by
            intro U V f
            exact congrArg (fun k ↦ CompactModule.linear Λ k x) (s.w f)⟩
          map_add' := by intros; apply Subtype.ext; funext U; exact map_add _ _ _
          map_smul' := by intros; apply Subtype.ext; funext U; exact map_smul _ _ _ }
      cont := (continuous_pi fun U ↦ (show s.pt.toModule →L[Λ]
        (OpenInvariantSubmodule.tensorStage U).toModule from s.π.app U).continuous).subtype_mk
          (fun x U V f ↦ congrArg (fun k ↦ CompactModule.linear Λ k x) (s.w f)) }
  fac s U := by apply ContinuousLinearMap.ext; intro x; rfl
  uniq s m hm := by
    change (show s.pt.toModule →L[Λ] (finiteTensorThreads Λ G M) from m) = _
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    funext U
    exact congrArg (fun k ↦ CompactModule.linear Λ k x) (hm U)

instance finiteTensorDiagram_hasLimit (M : Cat Λ G) : HasLimit (finiteTensorDiagram Λ G M) :=
  HasLimit.mk ⟨finiteTensorLimitCone Λ G M, finiteTensorLimitCone_isLimit Λ G M⟩

/-- The independently constructed completed trivial tensor: inverse limit of
the finite balanced tensor stages, NOT defined as continuous coinvariants. -/
def completedTrivialTensor (M : Cat Λ G) : CompactModule Λ :=
  limit (finiteTensorDiagram Λ G M)

def tensorComparisonCone (M : Cat Λ G) : Cone (finiteTensorDiagram Λ G M) where
  pt := coinvariants Λ G M
  π :=
    { app := OpenInvariantSubmodule.fromCoinvariants
      naturality := by
        intro U V f
        apply ContinuousLinearMap.ext
        intro x
        obtain ⟨m, rfl⟩ := (relations Λ G M).mkQ_surjective x
        rfl }

/-- The comparison is the map with specified finite-stage projections. -/
def coinvariantsToCompletedTensor (M : Cat Λ G) :
    coinvariants Λ G M ⟶ completedTrivialTensor Λ G M :=
  limit.lift _ (tensorComparisonCone Λ G M)

set_option backward.isDefEq.respectTransparency false in
/-- Surjectivity follows from simultaneous compact representatives, without
any neighbourhood-basis theorem or compactness assumption on the group. -/
theorem coinvariantsToCompletedTensor_surjective (M : Cat Λ G) :
    Function.Surjective (CompactModule.linear Λ (coinvariantsToCompletedTensor Λ G M)) := by
  let c : LimitCone (finiteTensorDiagram Λ G M) :=
    ⟨finiteTensorLimitCone Λ G M, finiteTensorLimitCone_isLimit Λ G M⟩
  let e := limit.isoLimitCone c
  have hi : Function.Injective (CompactModule.linear Λ e.hom) := by
    apply Function.LeftInverse.injective (g := CompactModule.linear Λ e.inv)
    intro z
    exact congrArg (fun k ↦ CompactModule.linear Λ k z) e.hom_inv_id
  intro y
  let y' : finiteTensorThreads Λ G M := CompactModule.linear Λ e.hom y
  obtain ⟨m, hm⟩ := finiteTensorThreads_exists_representative Λ G M y'
  refine ⟨(relations Λ G M).mkQ m, ?_⟩
  apply hi
  apply Subtype.ext
  funext U
  change CompactModule.linear Λ
    (coinvariantsToCompletedTensor Λ G M ≫ (limit.isoLimitCone c).hom ≫ c.cone.π.app U)
      ((relations Λ G M).mkQ m) = y'.val U
  rw [limit.isoLimitCone_hom_π]
  change CompactModule.linear Λ
    (limit.lift _ (tensorComparisonCone Λ G M) ≫ limit.π _ U)
      ((relations Λ G M).mkQ m) = y'.val U
  rw [limit.lift_π]
  exact hm U

set_option backward.isDefEq.respectTransparency false in
/-- Open scalar submodules of the coinvariant quotient detect the kernel of the
specified finite-stage comparison, without using character duality. -/
theorem coinvariantsToCompletedTensor_injective (M : Cat Λ G) :
    Function.Injective (CompactModule.linear Λ (coinvariantsToCompletedTensor Λ G M)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hne
  have hV : ({x}ᶜ : Set (coinvariants Λ G M).toModule) ∈ nhds (0 : (coinvariants Λ G M).toModule) :=
    isOpen_compl_singleton.mem_nhds (by simpa only [Set.mem_compl_iff,
      Set.mem_singleton_iff] using Ne.symm hne)
  obtain ⟨A, _, hA⟩ := (CompactModule.finiteCoefficient_nhds_zero_hasBasis Λ
    (coinvariants Λ G M)).mem_iff.mp hV
  let S := CompactModule.scalarCore Λ (coinvariants Λ G M) A
  let q := (relations Λ G M).mkQ
  have hq (g : G) (m : M.obj.V.toModule) :
      q (CompactModule.linear Λ (M.obj.ρ g) m) = q m :=
    congrArg (fun k ↦ CompactModule.linear Λ k m) (action_comp_quotientMap Λ G M g)
  let U : OpenInvariantSubmodule Λ G M :=
    { submodule := S.comap q
      isOpen := (CompactModule.scalarCore_isOpen Λ (coinvariants Λ G M) A).preimage
        (relations Λ G M).continuous_mkQ
      stable := by
        intro g m hm
        change q (CompactModule.linear Λ (M.obj.ρ g) m) ∈ S
        rw [hq]
        exact hm }
  have hR : relations Λ G M ≤ U.submodule := by
    intro m hm
    change q m ∈ S
    have hm0 : q m = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hm
    rw [hm0]
    exact S.zero_mem
  obtain ⟨m, rfl⟩ := (relations Λ G M).mkQ_surjective x
  have hp : OpenInvariantSubmodule.projection U m = 0 := by
    change CompactModule.linear Λ ((tensorComparisonCone Λ G M).π.app U) (q m) = 0
    have hπ := congrArg (fun y ↦ CompactModule.linear Λ
      (limit.π (finiteTensorDiagram Λ G M) U) y) hx
    change CompactModule.linear Λ (limit.lift _ (tensorComparisonCone Λ G M) ≫
      limit.π (finiteTensorDiagram Λ G M) U) (q m) = _ at hπ
    rw [limit.lift_π] at hπ
    exact hπ.trans (CompactModule.linear Λ (limit.π (finiteTensorDiagram Λ G M) U)).map_zero
  have hmU := (OpenInvariantSubmodule.projection_eq_zero_iff_of_relations_le U hR m).mp hp
  have hmA := CompactModule.scalarCore_le Λ (coinvariants Λ G M) A hmU
  exact hA hmA rfl

set_option backward.isDefEq.respectTransparency false in
/-- Compactness gives surjectivity, and open scalar submodules of the coinvariant
quotient detect the kernel. Thus the specified comparison has a continuous inverse. -/
instance coinvariantsToCompletedTensor_isIso [CompactSpace G] (M : Cat Λ G) :
    IsIso (coinvariantsToCompletedTensor Λ G M) := by
  let e := LinearEquiv.ofBijective (CompactModule.linear Λ (coinvariantsToCompletedTensor Λ G M))
    ⟨coinvariantsToCompletedTensor_injective Λ G M,
      coinvariantsToCompletedTensor_surjective Λ G M⟩
  have hc : Continuous e.toEquiv := (coinvariantsToCompletedTensor Λ G M).cont
  let h := e.toEquiv.toHomeomorphOfContinuousClosed hc hc.isClosedMap
  let g : completedTrivialTensor Λ G M ⟶ coinvariants Λ G M :=
    { toLinearMap := e.symm.toLinearMap
      cont := h.continuous_symm }
  exact ⟨⟨g, by
    apply ContinuousLinearMap.ext
    intro x
    exact e.left_inv x, by
    apply ContinuousLinearMap.ext
    intro x
    exact e.right_inv x⟩⟩

def completedTensorComparison [CompactSpace G] (M : Cat Λ G) :
    coinvariants Λ G M ≅ completedTrivialTensor Λ G M :=
  asIso (coinvariantsToCompletedTensor Λ G M)

theorem completedTensorComparison_projection [CompactSpace G] (M : Cat Λ G)
    (U : OpenInvariantSubmodule Λ G M) :
    (completedTensorComparison Λ G M).hom ≫ limit.π (finiteTensorDiagram Λ G M) U =
      OpenInvariantSubmodule.fromCoinvariants U := by
  exact limit.lift_π _ _

end CompactRepresentation
