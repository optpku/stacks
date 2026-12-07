module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompletedTensorDerived

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace CompactRepresentation

variable (Λ G : Type u) [CommRing Λ] [hΛ : Finite Λ]
variable [Group G] [TopologicalSpace G] [hG : IsTopologicalGroup G] [hcG : CompactSpace G]

/-- Finite continuous quotient with its actual discrete topology. -/
def finiteQuotientStage (M : Cat Λ G) (U : OpenInvariantSubmodule Λ G M) :
    CompactModule Λ := by
  letI : Finite (OpenInvariantSubmodule.quotient U) :=
    AddSubgroup.quotient_finite_of_isOpen U.submodule.toAddSubgroup U.isOpen
  letI : TopologicalSpace (OpenInvariantSubmodule.quotient U) := ⊥
  letI : DiscreteTopology (OpenInvariantSubmodule.quotient U) := ⟨rfl⟩
  letI : ContinuousConstSMul Λ (OpenInvariantSubmodule.quotient U) :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  exact { toModule := ModuleCat.of Λ (OpenInvariantSubmodule.quotient U) }

def finiteQuotientMap {M : Cat Λ G} {U V : OpenInvariantSubmodule Λ G M} (h : U ≤ V) :
    finiteQuotientStage Λ G M U ⟶ finiteQuotientStage Λ G M V :=
  { toLinearMap := OpenInvariantSubmodule.quotientMap h
    cont := by
      letI : DiscreteTopology (finiteQuotientStage Λ G M U).toModule := ⟨rfl⟩
      exact continuous_of_discreteTopology }

set_option backward.isDefEq.respectTransparency false in
def finiteQuotientDiagram (M : Cat Λ G) :
    OpenInvariantSubmodule Λ G M ⥤ CompactModule Λ where
  obj := finiteQuotientStage Λ G M
  map f := finiteQuotientMap Λ G (leOfHom f)
  map_id := by
    intro U
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨m, rfl⟩ := U.submodule.mkQ_surjective x
    rfl
  map_comp := by
    intro U V W f g
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨m, rfl⟩ := U.submodule.mkQ_surjective x
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Compatible coordinates in the product of the actual finite quotients. -/
def finiteQuotientThreads (M : Cat Λ G) :
    Submodule Λ (∀ U : OpenInvariantSubmodule Λ G M,
      (finiteQuotientStage Λ G M U).toModule) where
  carrier := {x | ∀ (U V : OpenInvariantSubmodule Λ G M) (f : U ⟶ V),
    CompactModule.linear Λ ((finiteQuotientDiagram Λ G M).map f) (x U) = x V}
  zero_mem' := by
    intro U V f
    exact LinearMap.map_zero _
  add_mem' := by
    intro x y hx hy U V f
    change CompactModule.linear Λ ((finiteQuotientDiagram Λ G M).map f)
      (x U + y U) = x V + y V
    rw [LinearMap.map_add, hx U V f, hy U V f]
  smul_mem' := by
    intro a x hx U V f
    change CompactModule.linear Λ ((finiteQuotientDiagram Λ G M).map f)
      (a • x U) = a • x V
    rw [LinearMap.map_smul, hx U V f]

omit hΛ hG hcG in
/-- The compatibility conditions are closed equalizers of continuous maps. -/
theorem finiteQuotientThreads_isClosed (M : Cat Λ G) :
    IsClosed (finiteQuotientThreads Λ G M).carrier := by
  change IsClosed {x : ∀ U : OpenInvariantSubmodule Λ G M,
      (finiteQuotientStage Λ G M U).toModule |
    ∀ (U V : OpenInvariantSubmodule Λ G M) (f : U ⟶ V),
    CompactModule.linear Λ ((finiteQuotientDiagram Λ G M).map f) (x U) = x V}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun U ↦ isClosed_iInter fun V ↦ isClosed_iInter fun f ↦
    isClosed_eq (X := (finiteQuotientStage Λ G M V).toModule)
      ((show (finiteQuotientStage Λ G M U).toModule →L[Λ]
      (finiteQuotientStage Λ G M V).toModule from
        (finiteQuotientDiagram Λ G M).map f).continuous.comp
      (continuous_apply U)) (continuous_apply V)

/-- The closed submodule of compatible coordinates, with coordinate projections. -/
def finiteQuotientLimitCone (M : Cat Λ G) : Cone (finiteQuotientDiagram Λ G M) := by
  letI : CompactSpace (finiteQuotientThreads Λ G M) :=
    isCompact_iff_compactSpace.mp (finiteQuotientThreads_isClosed Λ G M).isCompact
  letI : ContinuousConstSMul Λ (finiteQuotientThreads Λ G M) :=
    Topology.IsInducing.subtypeVal.continuousConstSMul id rfl
  exact
    { pt := { toModule := ModuleCat.of Λ (finiteQuotientThreads Λ G M) }
      π :=
        { app := fun U ↦
            { toLinearMap := (LinearMap.proj U).comp (finiteQuotientThreads Λ G M).subtype
              cont := (continuous_apply U).comp continuous_subtype_val }
          naturality := by
            intro U V f
            apply ContinuousLinearMap.ext
            intro x
            exact (x.property U V f).symm } }

set_option backward.isDefEq.respectTransparency false in
/-- A cone lifts by assembling its coordinates; equality is coordinatewise. -/
def finiteQuotientLimitCone_isLimit (M : Cat Λ G) :
    IsLimit (finiteQuotientLimitCone Λ G M) where
  lift s :=
    { toLinearMap :=
        { toFun := fun x ↦ ⟨fun U ↦ CompactModule.linear Λ (s.π.app U) x, by
            intro U V f
            exact congrArg (fun k ↦ CompactModule.linear Λ k x) (s.w f)⟩
          map_add' := by intros; apply Subtype.ext; funext U; exact map_add _ _ _
          map_smul' := by intros; apply Subtype.ext; funext U; exact map_smul _ _ _ }
      cont := (continuous_pi fun U ↦ (show s.pt.toModule →L[Λ]
        (finiteQuotientStage Λ G M U).toModule from s.π.app U).continuous).subtype_mk
          (fun x U V f ↦ congrArg (fun k ↦ CompactModule.linear Λ k x) (s.w f)) }
  fac s U := by apply ContinuousLinearMap.ext; intro x; rfl
  uniq s m hm := by
    change (show s.pt.toModule →L[Λ] (finiteQuotientThreads Λ G M) from m) = _
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    funext U
    exact congrArg (fun k ↦ CompactModule.linear Λ k x) (hm U)

instance finiteQuotientDiagram_hasLimit (M : Cat Λ G) :
    HasLimit (finiteQuotientDiagram Λ G M) :=
  HasLimit.mk ⟨finiteQuotientLimitCone Λ G M, finiteQuotientLimitCone_isLimit Λ G M⟩

def finiteQuotientProjection (M : Cat Λ G) (U : OpenInvariantSubmodule Λ G M) :
    M.obj.V ⟶ finiteQuotientStage Λ G M U :=
  { toLinearMap := U.submodule.mkQ
    cont := by
      letI : DiscreteTopology (M.obj.V.toModule ⧸ U.submodule) :=
        QuotientAddGroup.discreteTopology (N := U.submodule.toAddSubgroup) U.isOpen
      exact (continuous_of_discreteTopology
        (β := (finiteQuotientStage Λ G M U).toModule)
        (f := fun x : M.obj.V.toModule ⧸ U.submodule ↦ x)).comp
          U.submodule.continuous_mkQ }

omit hΛ hG hcG in
/-- Every compatible family of finite quotient coordinates has a common
representative, by compactness and the finite intersection property. -/
theorem finiteQuotientThreads_exists_representative (M : Cat Λ G)
    (x : finiteQuotientThreads Λ G M) :
    ∃ m : M.obj.V.toModule, ∀ U : OpenInvariantSubmodule Λ G M,
      U.submodule.mkQ m = x.val U := by
  letI : Nonempty (OpenInvariantSubmodule Λ G M) :=
    ⟨⟨⊤, isOpen_univ, fun _ ↦ le_top⟩⟩
  let fibers (U : OpenInvariantSubmodule Λ G M) : Set M.obj.V.toModule :=
    {m | U.submodule.mkQ m = x.val U}
  have hc (U : OpenInvariantSubmodule Λ G M) : IsClosed (fibers U) := by
    letI : DiscreteTopology (M.obj.V.toModule ⧸ U.submodule) :=
      QuotientAddGroup.discreteTopology (N := U.submodule.toAddSubgroup) U.isOpen
    exact isClosed_eq U.submodule.continuous_mkQ continuous_const
  have hmono {U V : OpenInvariantSubmodule Λ G M} (h : U ≤ V) :
      fibers U ⊆ fibers V := by
    intro m hm
    have hx := x.property U V (homOfLE h)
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
    fibers hd (fun U ↦ U.submodule.mkQ_surjective (x.val U))
    (fun U ↦ (hc U).isCompact) hc
  exact ⟨m, Set.mem_iInter.mp hm⟩

set_option backward.isDefEq.respectTransparency false in
def finiteQuotientCone (M : Cat Λ G) : Cone (finiteQuotientDiagram Λ G M) where
  pt := M.obj.V
  π :=
    { app := finiteQuotientProjection Λ G M
      naturality := by
        intro U V f
        apply ContinuousLinearMap.ext
        intro m
        rfl }

/-- The comparison is specified by ALL actual finite quotient projections. -/
def toFiniteQuotientLimit (M : Cat Λ G) : M.obj.V ⟶ limit (finiteQuotientDiagram Λ G M) :=
  limit.lift _ (finiteQuotientCone Λ G M)

omit hG in
set_option backward.isDefEq.respectTransparency false in
/-- The invariant open quotients separate points. The scalar intersection is
finite, and compactness of the acting group makes the invariant core open. -/
theorem finiteQuotient_eq_zero_of_projections
    (M : Cat Λ G) (m : M.obj.V.toModule)
    (hm : ∀ U : OpenInvariantSubmodule Λ G M, U.submodule.mkQ m = 0) : m = 0 := by
  by_contra hne
  have hV : ({m}ᶜ : Set M.obj.V.toModule) ∈ nhds (0 : M.obj.V.toModule) :=
    isOpen_compl_singleton.mem_nhds (by simpa only [Set.mem_compl_iff,
      Set.mem_singleton_iff] using Ne.symm hne)
  obtain ⟨A, _, hA⟩ := (CompactModule.finiteCoefficient_nhds_zero_hasBasis Λ
    M.obj.V).mem_iff.mp hV
  let S : Submodule Λ M.obj.V.toModule :=
    { carrier := {x | ∀ a : Λ, a • x ∈ (A : Set M.obj.V.toModule)}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy a
        rw [smul_add]
        exact A.add_mem (hx a) (hy a)
      smul_mem' := by
        intro a x hx b
        simpa only [mul_smul] using hx (b * a) }
  have hS : IsOpen (S : Set M.obj.V.toModule) := by
    change IsOpen {x : M.obj.V.toModule | ∀ a : Λ, a • x ∈ (A : Set _)}
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun a ↦ A.isOpen.preimage (continuous_const_smul a)
  let T : Submodule Λ M.obj.V.toModule :=
    ⨅ g : G, S.comap (CompactModule.linear Λ (M.obj.ρ g))
  have hTmem (x : M.obj.V.toModule) : x ∈ T ↔
      ∀ g : G, CompactModule.linear Λ (M.obj.ρ g) x ∈ S := by
    simp only [T, Submodule.mem_iInf, Submodule.mem_comap]
  have hT : IsOpen (T : Set M.obj.V.toModule) := by
    apply T.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
    change ∀ᶠ x in nhds (0 : M.obj.V.toModule), x ∈ T
    have h := (isCompact_univ : IsCompact (Set.univ : Set G)).eventually_forall_of_forall_eventually
      (x₀ := (0 : M.obj.V.toModule))
      (P := fun x g ↦ CompactModule.linear Λ (M.obj.ρ g) x ∈ S) (by
        intro g _
        exact (hS.preimage (M.property.comp (continuous_snd.prodMk continuous_fst))).mem_nhds
          (by
            change CompactModule.linear Λ (M.obj.ρ g) 0 ∈ S
            simpa only [map_zero] using S.zero_mem))
    simpa only [Set.mem_univ, forall_true_left, ← hTmem] using h
  let U : OpenInvariantSubmodule Λ G M :=
    { submodule := T
      isOpen := hT
      stable := by
        intro g x hx
        apply (hTmem _).mpr
        intro h
        have hh := (hTmem x).mp hx (h * g)
        rw [map_mul] at hh
        exact hh }
  have hmT : m ∈ T := (Submodule.Quotient.mk_eq_zero _).mp (hm U)
  have hmS := (hTmem m).mp hmT 1
  have hρ : CompactModule.linear Λ (M.obj.ρ 1) m = m := by
    rw [map_one]
    rfl
  rw [hρ] at hmS
  change ∀ a : Λ, a • m ∈ (A : Set M.obj.V.toModule) at hmS
  have hmA : m ∈ (A : Set M.obj.V.toModule) := by
    simpa only [one_smul] using hmS 1
  exact hA hmA rfl

set_option backward.isDefEq.respectTransparency false in
theorem toFiniteQuotientLimit_injective (M : Cat Λ G) :
    Function.Injective (CompactModule.linear Λ (toFiniteQuotientLimit Λ G M)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply finiteQuotient_eq_zero_of_projections Λ G M x
  intro U
  have hπ := congrArg (fun y ↦ CompactModule.linear Λ
    (limit.π (finiteQuotientDiagram Λ G M) U) y) hx
  change CompactModule.linear Λ (limit.lift _ (finiteQuotientCone Λ G M) ≫
    limit.π (finiteQuotientDiagram Λ G M) U) x = _ at hπ
  rw [limit.lift_π] at hπ
  exact hπ.trans (map_zero _)

omit hΛ hG hcG in
set_option backward.isDefEq.respectTransparency false in
theorem toFiniteQuotientLimit_surjective (M : Cat Λ G) :
    Function.Surjective (CompactModule.linear Λ (toFiniteQuotientLimit Λ G M)) := by
  intro x
  let e := limit.isoLimitCone
    (⟨finiteQuotientLimitCone Λ G M, finiteQuotientLimitCone_isLimit Λ G M⟩ :
      LimitCone (finiteQuotientDiagram Λ G M))
  obtain ⟨m, hm⟩ := finiteQuotientThreads_exists_representative Λ G M
    (CompactModule.linear Λ e.hom x)
  refine ⟨m, ?_⟩
  have he : CompactModule.linear Λ e.hom (CompactModule.linear Λ
      (toFiniteQuotientLimit Λ G M) m) = CompactModule.linear Λ e.hom x := by
    apply Subtype.ext
    funext U
    change CompactModule.linear Λ (toFiniteQuotientLimit Λ G M ≫ e.hom ≫
      (finiteQuotientLimitCone Λ G M).π.app U) m = _
    rw [show e.hom ≫ (finiteQuotientLimitCone Λ G M).π.app U =
      limit.π (finiteQuotientDiagram Λ G M) U from limit.isoLimitCone_hom_π _ U]
    change CompactModule.linear Λ (limit.lift _ (finiteQuotientCone Λ G M) ≫
      limit.π (finiteQuotientDiagram Λ G M) U) m = _
    rw [limit.lift_π]
    exact hm U
  have h := congrArg (CompactModule.linear Λ e.inv) he
  change CompactModule.linear Λ (e.hom ≫ e.inv) _ =
    CompactModule.linear Λ (e.hom ≫ e.inv) _ at h
  rw [e.hom_inv_id] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Finite coefficients give a profinite additive group; compactness of G
makes invariant open submodules cofinal in its neighbourhood basis. -/
instance toFiniteQuotientLimit_isIso [Finite Λ] [IsTopologicalGroup G] [CompactSpace G]
    (M : Cat Λ G) :
    IsIso (toFiniteQuotientLimit Λ G M) := by
  let e := LinearEquiv.ofBijective (CompactModule.linear Λ (toFiniteQuotientLimit Λ G M))
    ⟨toFiniteQuotientLimit_injective Λ G M, toFiniteQuotientLimit_surjective Λ G M⟩
  have hc : Continuous e.toEquiv := (toFiniteQuotientLimit Λ G M).cont
  let h := e.toEquiv.toHomeomorphOfContinuousClosed hc hc.isClosedMap
  let g : limit (finiteQuotientDiagram Λ G M) ⟶ M.obj.V :=
    { toLinearMap := e.symm.toLinearMap
      cont := h.continuous_symm }
  exact ⟨⟨g, by
    apply ContinuousLinearMap.ext
    intro x
    exact e.left_inv x, by
    apply ContinuousLinearMap.ext
    intro x
    exact e.right_inv x⟩⟩

def finiteQuotientLimitIso (M : Cat Λ G) : M.obj.V ≅ limit (finiteQuotientDiagram Λ G M) :=
  asIso (toFiniteQuotientLimit Λ G M)

theorem finiteQuotientLimitIso_projection (M : Cat Λ G) (U : OpenInvariantSubmodule Λ G M) :
    (finiteQuotientLimitIso Λ G M).hom ≫ limit.π (finiteQuotientDiagram Λ G M) U =
      finiteQuotientProjection Λ G M U := by
  exact limit.lift_π _ _

/-- The completed ring acts through the actual finite action kernel. -/
def finiteCompletedEnd (M : Cat Λ G) (U : OpenInvariantSubmodule Λ G M)
    (r : completedGroupRing Λ G) : finiteQuotientStage Λ G M U ⟶ finiteQuotientStage Λ G M U :=
  { toLinearMap := finiteCompletedAction Λ G M U r
    cont := by
      letI : DiscreteTopology (finiteQuotientStage Λ G M U).toModule := ⟨rfl⟩
      exact continuous_of_discreteTopology }

omit hΛ hG hcG in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility is imposed on these explicit finite actions, not supplied
as an arbitrary realization or ring-action witness. -/
theorem finiteCompletedEnd_naturality (M : Cat Λ G)
    {U V : OpenInvariantSubmodule Λ G M} (h : U ≤ V) (r : completedGroupRing Λ G) :
    finiteCompletedEnd Λ G M U r ≫ finiteQuotientMap Λ G h =
      finiteQuotientMap Λ G h ≫ finiteCompletedEnd Λ G M V r := by
  have hk : OpenInvariantSubmodule.normalKernel U ≤
      OpenInvariantSubmodule.normalKernel V := by
    intro g hg
    change OpenInvariantSubmodule.representation U g = 1 at hg
    change OpenInvariantSubmodule.representation V g = 1
    apply LinearMap.ext
    intro x
    obtain ⟨m, rfl⟩ := V.submodule.mkQ_surjective x
    exact congrArg (OpenInvariantSubmodule.quotientMap h)
      (congrArg (fun f : Module.End Λ (OpenInvariantSubmodule.quotient U) ↦
        f (U.submodule.mkQ m)) hg)
  have ha (s : MonoidAlgebra Λ (G ⧸ (OpenInvariantSubmodule.normalKernel U).toSubgroup))
      (x : OpenInvariantSubmodule.quotient U) :
      OpenInvariantSubmodule.quotientMap h (OpenInvariantSubmodule.groupAlgebraAction U s x) =
        OpenInvariantSubmodule.groupAlgebraAction V
          (CompletedGroupRing.transition Λ G hk s) (OpenInvariantSubmodule.quotientMap h x) := by
    induction s using MonoidAlgebra.induction_linear with
    | zero => simp
    | add s t hs ht =>
        simp only [map_add, LinearMap.add_apply, hs, ht]
    | single q c =>
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        simpa [OpenInvariantSubmodule.groupAlgebraAction,
          OpenInvariantSubmodule.quotientRepresentation, OpenInvariantSubmodule.representation,
          CompletedGroupRing.transition] using
            congrArg (fun y ↦ c • y) (OpenInvariantSubmodule.quotientMap_action h g x)
  apply ContinuousLinearMap.ext
  intro x
  change OpenInvariantSubmodule.quotientMap h
      (OpenInvariantSubmodule.groupAlgebraAction U (r.val _) x) =
    OpenInvariantSubmodule.groupAlgebraAction V (r.val _)
      (OpenInvariantSubmodule.quotientMap h x)
  rw [ha, r.property hk]

set_option backward.isDefEq.respectTransparency false in
def completedEndCone (M : Cat Λ G) (r : completedGroupRing Λ G) :
    Cone (finiteQuotientDiagram Λ G M) where
  pt := limit (finiteQuotientDiagram Λ G M)
  π :=
    { app := fun U ↦ limit.π (finiteQuotientDiagram Λ G M) U ≫ finiteCompletedEnd Λ G M U r
      naturality := by
        intro U V f
        change limit.π (finiteQuotientDiagram Λ G M) V ≫ finiteCompletedEnd Λ G M V r =
          (limit.π (finiteQuotientDiagram Λ G M) U ≫ finiteCompletedEnd Λ G M U r) ≫
            finiteQuotientMap Λ G (leOfHom f)
        rw [Category.assoc, finiteCompletedEnd_naturality Λ G M (leOfHom f) r,
          ← Category.assoc]
        change _ = (limit.π (finiteQuotientDiagram Λ G M) U ≫
          (finiteQuotientDiagram Λ G M).map f) ≫ _
        rw [limit.w] }

/-- Endomorphism constructed by the universal property of the inverse limit. -/
def completedEndOnLimit (M : Cat Λ G) (r : completedGroupRing Λ G) :
    limit (finiteQuotientDiagram Λ G M) ⟶ limit (finiteQuotientDiagram Λ G M) :=
  limit.lift _ (completedEndCone Λ G M r)

omit hΛ hG hcG in
/-- The lifted endomorphism has exactly the specified finite coordinates. -/
theorem completedEndOnLimit_projection (M : Cat Λ G) (U : OpenInvariantSubmodule Λ G M)
    (r : completedGroupRing Λ G) :
    completedEndOnLimit Λ G M r ≫ limit.π (finiteQuotientDiagram Λ G M) U =
      limit.π (finiteQuotientDiagram Λ G M) U ≫ finiteCompletedEnd Λ G M U r :=
  limit.lift_π _ _

/-- Actual action on the given compact module, transported by the specified
finite-quotient comparison, not by an independent isomorphism. -/
def completedEnd (M : Cat Λ G) (r : completedGroupRing Λ G) : M.obj.V ⟶ M.obj.V :=
  (finiteQuotientLimitIso Λ G M).hom ≫ completedEndOnLimit Λ G M r ≫
    (finiteQuotientLimitIso Λ G M).inv

set_option backward.isDefEq.respectTransparency false in
/-- Transport through the specified comparison preserves every quotient coordinate. -/
theorem completedEnd_projection (M : Cat Λ G) (U : OpenInvariantSubmodule Λ G M)
    (r : completedGroupRing Λ G) :
    completedEnd Λ G M r ≫ finiteQuotientProjection Λ G M U =
      finiteQuotientProjection Λ G M U ≫ finiteCompletedEnd Λ G M U r := by
  rw [← finiteQuotientLimitIso_projection Λ G M U]
  simp only [completedEnd, Category.assoc, Iso.inv_hom_id_assoc,
    completedEndOnLimit_projection]

set_option backward.isDefEq.respectTransparency false in
theorem completedEnd_apply_projection (M : Cat Λ G) (U : OpenInvariantSubmodule Λ G M)
    (r : completedGroupRing Λ G) (m : M.obj.V.toModule) :
    U.submodule.mkQ (CompactModule.linear Λ (completedEnd Λ G M r) m) =
      finiteCompletedAction Λ G M U r (U.submodule.mkQ m) :=
  congrArg (fun f ↦ CompactModule.linear Λ f m) (completedEnd_projection Λ G M U r)

omit hG in
/-- Equality on all actual finite quotients detects equality in the compact module. -/
theorem finiteQuotient_ext (M : Cat Λ G) {m n : M.obj.V.toModule}
    (h : ∀ U : OpenInvariantSubmodule Λ G M, U.submodule.mkQ m = U.submodule.mkQ n) :
    m = n := by
  apply sub_eq_zero.mp
  apply finiteQuotient_eq_zero_of_projections Λ G M
  intro U
  rw [map_sub, h U, sub_self]

set_option backward.isDefEq.respectTransparency false in
def completedAction (M : Cat Λ G) : completedGroupRing Λ G →+* Module.End Λ M.obj.V.toModule where
  toFun r := CompactModule.linear Λ (completedEnd Λ G M r)
  map_zero' := by
    apply LinearMap.ext
    intro m
    apply finiteQuotient_ext Λ G M
    intro U
    change U.submodule.mkQ (CompactModule.linear Λ (completedEnd Λ G M 0) m) = 0
    rw [completedEnd_apply_projection, map_zero]
    rfl
  map_one' := by
    apply LinearMap.ext
    intro m
    apply finiteQuotient_ext Λ G M
    intro U
    change U.submodule.mkQ (CompactModule.linear Λ (completedEnd Λ G M 1) m) = U.submodule.mkQ m
    rw [completedEnd_apply_projection, map_one]
    rfl
  map_add' := by
    intro r s
    apply LinearMap.ext
    intro m
    apply finiteQuotient_ext Λ G M
    intro U
    change U.submodule.mkQ (CompactModule.linear Λ (completedEnd Λ G M (r + s)) m) =
      U.submodule.mkQ (CompactModule.linear Λ (completedEnd Λ G M r) m +
        CompactModule.linear Λ (completedEnd Λ G M s) m)
    simp only [map_add, completedEnd_apply_projection, LinearMap.add_apply]
  map_mul' := by
    intro r s
    apply LinearMap.ext
    intro m
    apply finiteQuotient_ext Λ G M
    intro U
    change U.submodule.mkQ (CompactModule.linear Λ (completedEnd Λ G M (r * s)) m) =
      U.submodule.mkQ (CompactModule.linear Λ (completedEnd Λ G M r)
        (CompactModule.linear Λ (completedEnd Λ G M s) m))
    simp only [completedEnd_apply_projection, map_mul, Module.End.mul_apply]

theorem completedAction_projection (M : Cat Λ G) (U : OpenInvariantSubmodule Λ G M)
    (r : completedGroupRing Λ G) (m : M.obj.V.toModule) :
    U.submodule.mkQ (completedAction Λ G M r m) =
      finiteCompletedAction Λ G M U r (U.submodule.mkQ m) :=
  completedEnd_apply_projection Λ G M U r m

set_option backward.isDefEq.respectTransparency false in
/-- The action recovers the original coefficient action. -/
theorem completedAction_scalar (M : Cat Λ G) (a : Λ) (m : M.obj.V.toModule) :
    completedAction Λ G M (completedGroupRing.ofScalar Λ G a) m = a • m := by
  apply finiteQuotient_ext Λ G M
  intro U
  rw [completedAction_projection]
  change OpenInvariantSubmodule.groupAlgebraAction U
      (completedGroupRing.π Λ G (OpenInvariantSubmodule.normalKernel U)
        (completedGroupRing.ofScalar Λ G a)) (U.submodule.mkQ m) = U.submodule.mkQ (a • m)
  rw [completedGroupRing.π_ofScalar]
  change OpenInvariantSubmodule.groupAlgebraAction U (algebraMap Λ _ a)
    (U.submodule.mkQ m) = _
  rw [AlgHom.commutes]
  exact (U.submodule.mkQ.map_smul a m).symm

/-- Every ring element acts by the continuous map actually constructed above. -/
theorem completedAction_continuous (M : Cat Λ G) (r : completedGroupRing Λ G) :
    Continuous (completedAction Λ G M r) :=
  (show M.obj.V.toModule →L[Λ] M.obj.V.toModule from completedEnd Λ G M r).cont

end CompactRepresentation
