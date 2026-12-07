module

public import Mathlib.Topology.Order
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import ReasLib.CategoryTheory.Sites.TopologicalRing
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.StructureSheaf

/-!
# Inverse-limit topology on stage global-section rings

The stage-limit ring carries the topology induced by its projections to the
discrete stage rings. Affine étale sections of topological-ring sheaves can be
compared with their underlying ring-valued sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AffineFormalAlgebraicSpace (AffineEtaleOver)
open scoped Topology

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

variable {S : Scheme.{u}}

/-- Carrier of the inverse-limit ring of stage global sections of a diagram of
schemes over `S`. -/
def StageLimitCarrier {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) : Type u :=
  (stageLimitRing D : Type u)

/-- `StageLimitCarrier D` is the underlying type of `stageLimitRing D`. -/
theorem StageLimitCarrier_eq {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) :
    StageLimitCarrier D = (stageLimitRing D : Type u) := rfl

/-- The inverse-limit carrier inherits the ring structure of `stageLimitRing`. -/
instance instRingStageLimitCarrier {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) :
    Ring (StageLimitCarrier D) :=
  inferInstanceAs (Ring (stageLimitRing D : Type u))

/-- Projection from the inverse-limit carrier onto the stage `i` ring. -/
def stageLimitTopRing_π {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) (i : Λ) :
    StageLimitCarrier D →+* (stageGlobalSectionsFunctor D).obj (op i) :=
  (stageLimitRing_π D i).hom

/-- Inverse-limit topology on `StageLimitCarrier D`: the infimum of the
topologies induced by the stage projections from the discrete topology on each
stage ring. -/
@[reducible] def stageLimitTopology {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) :
    TopologicalSpace (StageLimitCarrier D) :=
  ⨅ i : Λ, TopologicalSpace.induced (stageLimitTopRing_π D i)
    (⊥ : TopologicalSpace ((stageGlobalSectionsFunctor D).obj (op i)))

/-- The topology on `StageLimitCarrier D` is the inverse-limit topology. -/
instance instTopologicalSpaceStageLimitCarrier {Λ : Type u} [Preorder Λ]
    (D : Λ ⥤ Over S) : TopologicalSpace (StageLimitCarrier D) :=
  stageLimitTopology D

/-- Stage global-section rings are commutative, so the inverse-limit carrier is
a commutative ring. -/
instance instCommRingStageLimitCarrier {Λ : Type u} [Preorder Λ]
    (D : Λ ⥤ Over S) : CommRing (StageLimitCarrier D) where
  toRing := inferInstanceAs (Ring (StageLimitCarrier D))
  mul_comm := by
    intro x y
    apply Concrete.limit_ext (stageGlobalSectionsFunctor D)
    intro i
    change (stageLimitTopRing_π D i.unop) (x * y) =
      (stageLimitTopRing_π D i.unop) (y * x)
    simp only [map_mul]
    letI : CommRing ((stageGlobalSectionsFunctor D).obj i) :=
      inferInstanceAs (CommRing Γ((D.obj i.unop).left, ⊤))
    exact mul_comm _ _

/-- The inverse-limit topology makes the stage-limit carrier a topological
ring. -/
instance instIsTopologicalRingStageLimitCarrier {Λ : Type u} [Preorder Λ]
    (D : Λ ⥤ Over S) : IsTopologicalRing (StageLimitCarrier D) := by
  have hπ (i : Λ) : Continuous[stageLimitTopology D, ⊥] (stageLimitTopRing_π D i) :=
    continuous_iInf_dom continuous_induced_dom
  refine { continuous_add := ?_, continuous_mul := ?_, continuous_neg := ?_ }
  · change Continuous[_, stageLimitTopology D] _
    apply continuous_iInf_rng.mpr
    intro i
    apply continuous_induced_rng.mpr
    letI : TopologicalSpace ((stageGlobalSectionsFunctor D).obj (op i)) := ⊥
    letI : DiscreteTopology ((stageGlobalSectionsFunctor D).obj (op i)) :=
      discreteTopology_bot _
    simpa only [Function.comp_def, map_add] using
      continuous_add.comp₂ ((hπ i).comp continuous_fst) ((hπ i).comp continuous_snd)
  · change Continuous[_, stageLimitTopology D] _
    apply continuous_iInf_rng.mpr
    intro i
    apply continuous_induced_rng.mpr
    letI : TopologicalSpace ((stageGlobalSectionsFunctor D).obj (op i)) := ⊥
    letI : DiscreteTopology ((stageGlobalSectionsFunctor D).obj (op i)) :=
      discreteTopology_bot _
    simpa only [Function.comp_def, map_mul] using
      continuous_mul.comp₂ ((hπ i).comp continuous_fst) ((hπ i).comp continuous_snd)
  · change Continuous[_, stageLimitTopology D] _
    apply continuous_iInf_rng.mpr
    intro i
    apply continuous_induced_rng.mpr
    letI : TopologicalSpace ((stageGlobalSectionsFunctor D).obj (op i)) := ⊥
    letI : DiscreteTopology ((stageGlobalSectionsFunctor D).obj (op i)) :=
      discreteTopology_bot _
    simpa only [Function.comp_def, map_neg] using continuous_neg.comp (hπ i)

/-- The inverse-limit topology is the infimum of the topologies induced by the
discrete stage projections. -/
theorem stageLimitTopology_eq_iInf {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) :
    stageLimitTopology D =
      ⨅ i : Λ, TopologicalSpace.induced (stageLimitTopRing_π D i)
        (⊥ : TopologicalSpace ((stageGlobalSectionsFunctor D).obj (op i))) := rfl

/-- Each stage projection is continuous for the inverse-limit topology when the
stage ring is discrete. -/
theorem stageLimitTopRing_π_continuous {Λ : Type u} [Preorder Λ]
    (D : Λ ⥤ Over S) (i : Λ) :
    Continuous[stageLimitTopology D, ⊥] (stageLimitTopRing_π D i) :=
  continuous_iInf_dom continuous_induced_dom

/-- The kernels of the stage projections are open additive subgroups of the
inverse-limit topology. -/
theorem isOpen_ker_stageLimitTopRing_π {Λ : Type u} [Preorder Λ]
    (D : Λ ⥤ Over S) (i : Λ) :
    IsOpen (RingHom.ker (stageLimitTopRing_π D i) : Set (StageLimitCarrier D)) := by
  letI : TopologicalSpace ((stageGlobalSectionsFunctor D).obj (op i)) := ⊥
  letI : DiscreteTopology ((stageGlobalSectionsFunctor D).obj (op i)) :=
    discreteTopology_bot _
  exact (isOpen_discrete ({0} : Set ((stageGlobalSectionsFunctor D).obj (op i)))).preimage
    (stageLimitTopRing_π_continuous D i)

/-- The kernels of the stage projections form a fundamental system of open
neighbourhoods of `0`. -/
theorem stageLimitTopology_hasBasis_ker {Λ : Type u} [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (D : Λ ⥤ Over S) :
    (nhds (0 : StageLimitCarrier D)).HasBasis (fun _ : Λ ↦ True)
      (fun i ↦ (RingHom.ker (stageLimitTopRing_π D i) : Set (StageLimitCarrier D))) := by
  change (@nhds _ (stageLimitTopology D) 0).HasBasis _ _
  rw [stageLimitTopology, nhds_iInf]
  have h (i : Λ) :
      @nhds _ (TopologicalSpace.induced (stageLimitTopRing_π D i) ⊥) 0 =
        Filter.principal (RingHom.ker (stageLimitTopRing_π D i) : Set (StageLimitCarrier D)) := by
    letI : TopologicalSpace ((stageGlobalSectionsFunctor D).obj (op i)) := ⊥
    letI : DiscreteTopology ((stageGlobalSectionsFunctor D).obj (op i)) :=
      discreteTopology_bot _
    rw [nhds_induced, nhds_discrete]
    simp only [map_zero, Filter.comap_pure]
    rfl
  simp_rw [h]
  apply Filter.hasBasis_iInf_principal
  have hker {i j : Λ} (hij : i ≤ j) :
      (RingHom.ker (stageLimitTopRing_π D j) : Set (StageLimitCarrier D)) ⊆
        (RingHom.ker (stageLimitTopRing_π D i) : Set (StageLimitCarrier D)) := by
    intro x hx
    have hw := congrArg (fun f => f x)
      (limit.w (stageGlobalSectionsFunctor D) (homOfLE hij).op)
    change (stageLimitTopRing_π D i) x = 0
    change (stageLimitTopRing_π D j) x = 0 at hx
    change ((stageGlobalSectionsFunctor D).map (homOfLE hij).op).hom
      ((stageLimitTopRing_π D j) x) = (stageLimitTopRing_π D i) x at hw
    rw [← hw, hx, map_zero]
  intro i j
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact ⟨k, hker hik, hker hjk⟩

/-- Inverse-limit ring of stage global sections, as a topological commutative
ring. -/
def stageLimitTopRing {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) :
    TopCommRingCat.{u} :=
  TopCommRingCat.of (StageLimitCarrier D)

/-- Forgetting the topology on `stageLimitTopRing D` recovers `stageLimitRing D`. -/
theorem stageLimitTopRing_forgetToRing {Λ : Type u} [Preorder Λ]
    (D : Λ ⥤ Over S) :
    (forget₂ TopCommRingCat CommRingCat ⋙ forget₂ CommRingCat RingCat).obj
      (stageLimitTopRing D) = stageLimitRing D := rfl

/-- Forgetting only as far as commutative rings yields the commutative ring
underlying `stageLimitRing D`. -/
theorem stageLimitTopRing_forget {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) :
    ((forget₂ TopCommRingCat CommRingCat).obj (stageLimitTopRing D) : Type u) =
      (stageLimitRing D : Type u) := rfl

/-- Value of a sheaf of topological rings on the affine étale object `U_red`. -/
abbrev structureSheafTopSections {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [R : Reduction X]
    (𝒪 : Sheaf (AlgebraicSpace.smallEtaleTopology (reduction X)) TopCommRingCat.{u})
    (U : AffineEtaleOver X) : TopCommRingCat.{u} :=
  𝒪.obj.obj
    (op ((AlgebraicSpace.affineEtaleInclusion (reduction X)).obj
        ((ReductionData.toAffineEtale R.toReductionData).obj U)))

/-- `structureSheafTopSections 𝒪 U` is the value of `𝒪` on the image of
`(ReductionData.toAffineEtale R.toReductionData).obj U` in the small étale site. -/
theorem structureSheafTopSections_obj {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [R : Reduction X]
    (𝒪 : Sheaf (AlgebraicSpace.smallEtaleTopology (reduction X)) TopCommRingCat.{u})
    (U : AffineEtaleOver X) :
    structureSheafTopSections 𝒪 U =
      𝒪.obj.obj
        (op ((AlgebraicSpace.affineEtaleInclusion (reduction X)).obj
            ((ReductionData.toAffineEtale R.toReductionData).obj U))) := rfl

/-- Forgetting the topology on topological-ring sections recovers the ring-valued
structure-sheaf sections. -/
theorem forget_structureSheafTopSections {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [R : Reduction X]
    (𝒪 : Sheaf (AlgebraicSpace.smallEtaleTopology (reduction X)) TopCommRingCat.{u})
    (U : AffineEtaleOver X) :
    (forget₂ TopCommRingCat CommRingCat ⋙ forget₂ CommRingCat RingCat).obj
      (structureSheafTopSections 𝒪 U) =
      structureSheafSections (topCommRingSheafToRingSheaf 𝒪) U := rfl

end AlgebraicGeometry.FormalAlgebraicSpace
