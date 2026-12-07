module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactCompletedAction

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u

namespace ActualCompactCompletedModules
variable (Λ G : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The module action is Kuhn's actual inverse-limit completed action. -/
def obj (M : CompactRepresentation.Cat Λ G) : ModuleCat.{u} (completedGroupRing Λ G) :=
  -- Local instance justification (defeq pin): define the action by the specified completed-action ring homomorphism.
  letI := Module.compHom M.obj.V.toModule (CompactRepresentation.completedAction Λ G M)
  ModuleCat.of (completedGroupRing Λ G) M.obj.V.toModule

set_option backward.isDefEq.respectTransparency false in
/-- Continuous equivariant linear maps commute with every finite-stage
completed action, hence with its inverse-limit action. -/
theorem map_completedAction {M N : CompactRepresentation.Cat Λ G} (f : M ⟶ N)
    (r : completedGroupRing Λ G) (x : M.obj.V.toModule) :
    CompactModule.linear Λ f.hom.hom (CompactRepresentation.completedAction Λ G M r x) =
    CompactRepresentation.completedAction Λ G N r (CompactModule.linear Λ f.hom.hom x) := by
  classical
  let F := CompactModule.linear Λ f.hom.hom
  have hc (g : G) (m : M.obj.V.toModule) :
      F (CompactModule.linear Λ (M.obj.ρ g) m) =
        CompactModule.linear Λ (N.obj.ρ g) (F m) :=
    congrArg (fun k ↦ CompactModule.linear Λ k m) (f.hom.comm g)
  apply CompactRepresentation.finiteQuotient_ext Λ G N
  intro V
  let U : CompactRepresentation.OpenInvariantSubmodule Λ G M :=
    { submodule := V.submodule.comap F
      isOpen := V.isOpen.preimage f.hom.hom.cont
      stable := by
        intro g m hm
        change F (CompactModule.linear Λ (M.obj.ρ g) m) ∈ V.submodule
        rw [hc]
        exact V.stable g hm }
  let L : CompactRepresentation.OpenInvariantSubmodule.quotient U →ₗ[Λ]
      CompactRepresentation.OpenInvariantSubmodule.quotient V :=
    U.submodule.mapQ V.submodule F le_rfl
  have hL (m : M.obj.V.toModule) : L (U.submodule.mkQ m) = V.submodule.mkQ (F m) := rfl
  have hact (g : G) (y : CompactRepresentation.OpenInvariantSubmodule.quotient U) :
      L (CompactRepresentation.OpenInvariantSubmodule.action U g y) =
        CompactRepresentation.OpenInvariantSubmodule.action V g (L y) := by
    obtain ⟨m, rfl⟩ := U.submodule.mkQ_surjective y
    exact congrArg V.submodule.mkQ (hc g m)
  let K := CompactRepresentation.OpenInvariantSubmodule.normalKernel U ⊓
    CompactRepresentation.OpenInvariantSubmodule.normalKernel V
  have hKU : K ≤ CompactRepresentation.OpenInvariantSubmodule.normalKernel U := inf_le_left
  have hKV : K ≤ CompactRepresentation.OpenInvariantSubmodule.normalKernel V := inf_le_right
  have ha (s : MonoidAlgebra Λ (G ⧸ K.toSubgroup))
      (y : CompactRepresentation.OpenInvariantSubmodule.quotient U) :
      L (CompactRepresentation.OpenInvariantSubmodule.groupAlgebraAction U
        (CompletedGroupRing.transition Λ G hKU s) y) =
      CompactRepresentation.OpenInvariantSubmodule.groupAlgebraAction V
        (CompletedGroupRing.transition Λ G hKV s) (L y) := by
    induction s using MonoidAlgebra.induction_linear with
    | zero => simp
    | add s t hs ht =>
        simp only [map_add, LinearMap.add_apply, hs, ht]
    | single q c =>
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        simpa [CompactRepresentation.OpenInvariantSubmodule.groupAlgebraAction,
          CompactRepresentation.OpenInvariantSubmodule.quotientRepresentation,
          CompactRepresentation.OpenInvariantSubmodule.representation,
          CompletedGroupRing.transition] using congrArg (fun z ↦ c • z) (hact g y)
  change V.submodule.mkQ (F (CompactRepresentation.completedAction Λ G M r x)) = _
  rw [← hL, CompactRepresentation.completedAction_projection,
    CompactRepresentation.completedAction_projection]
  change L (CompactRepresentation.OpenInvariantSubmodule.groupAlgebraAction U (r.val _) _) =
    CompactRepresentation.OpenInvariantSubmodule.groupAlgebraAction V (r.val _) _
  rw [← r.property hKU, ← r.property hKV]
  exact ha (r.val K) (U.submodule.mkQ x)

def map {M N : CompactRepresentation.Cat Λ G} (f : M ⟶ N) : obj Λ G M ⟶ obj Λ G N :=
  -- Local instance justification (defeq pin): use exactly the source and target completed actions defining obj.
  letI := Module.compHom M.obj.V.toModule (CompactRepresentation.completedAction Λ G M)
  -- Local instance justification (defeq pin): use the identical target action chosen by obj.
  letI := Module.compHom N.obj.V.toModule (CompactRepresentation.completedAction Λ G N)
  ModuleCat.ofHom (show obj Λ G M →ₗ[completedGroupRing Λ G] obj Λ G N from
    { toFun := CompactModule.linear Λ f.hom.hom
      map_add' := (CompactModule.linear Λ f.hom.hom).map_add
      map_smul' := map_completedAction Λ G f })

def functor : CompactRepresentation.Cat Λ G ⥤ ModuleCat.{u} (completedGroupRing Λ G) where
  obj := obj Λ G
  map := map Λ G
  map_id := by
    intro M
    apply ModuleCat.hom_ext
    rfl
  map_comp := by
    intro M N P f g
    apply ModuleCat.hom_ext
    rfl

instance functor_additive : (functor Λ G).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting compact topology is exact here: continuous images of compact
modules in Hausdorff modules are already closed. -/
instance functor_preservesFiniteLimits : PreservesFiniteLimits (functor Λ G) := by
  letI : ∀ {M N : CompactModule Λ} (f : M ⟶ N),
      PreservesLimit (parallelPair f 0) (CompactModule.forget Λ) :=
    fun {_ _} f ↦ Functor.PreservesHomology.preservesKernel (CompactModule.forget Λ) f
  letI := Functor.preservesFiniteLimits_of_preservesKernels (CompactModule.forget Λ)
  letI : PreservesFiniteLimits
      (functor Λ G ⋙ forget₂ (ModuleCat (completedGroupRing Λ G)) AddCommGrpCat) := by
    change PreservesFiniteLimits
      (CompactRepresentation.underlyingFunctor Λ G ⋙ CompactModule.forget Λ ⋙
        forget₂ (ModuleCat Λ) AddCommGrpCat)
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (functor Λ G)
    (forget₂ (ModuleCat (completedGroupRing Λ G)) AddCommGrpCat)

set_option backward.isDefEq.respectTransparency false in
instance functor_preservesFiniteColimits : PreservesFiniteColimits (functor Λ G) := by
  letI : ∀ {M N : CompactModule Λ} (f : M ⟶ N),
      PreservesColimit (parallelPair f 0) (CompactModule.forget Λ) :=
    fun {_ _} f ↦ Functor.PreservesHomology.preservesCokernel (CompactModule.forget Λ) f
  letI := Functor.preservesFiniteColimits_of_preservesCokernels (CompactModule.forget Λ)
  letI : PreservesFiniteColimits
      (functor Λ G ⋙ forget₂ (ModuleCat (completedGroupRing Λ G)) AddCommGrpCat) := by
    change PreservesFiniteColimits
      (CompactRepresentation.underlyingFunctor Λ G ⋙ CompactModule.forget Λ ⋙
        forget₂ (ModuleCat Λ) AddCommGrpCat)
    infer_instance
  exact preservesFiniteColimits_of_reflects_of_preserves (functor Λ G)
    (forget₂ (ModuleCat (completedGroupRing Λ G)) AddCommGrpCat)

end ActualCompactCompletedModules
