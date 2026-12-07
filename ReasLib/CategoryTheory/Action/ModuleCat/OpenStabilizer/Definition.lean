module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Action.ModuleCat.Concrete

/-!
# Linear actions with open stabilizers

A discrete module carries a continuous action of a topological group exactly when every element
has open stabilizer.  Since `ModuleCat R` has no canonical forgetful functor to `TopCat`, the
open-stabilizer condition is the intrinsic owner for this category; `DiscreteContAction` from
Mathlib is not directly applicable.
-/

@[expose] public section

open CategoryTheory Limits
open scoped Topology

universe u v

namespace CategoryTheory.Action.ModuleCat

variable (R : Type u) [Ring R]
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The property that every element of an `R`-linear `G`-action has open stabilizer. -/
@[stacks 04JF "open-stabilizer property"]
def openStabilizer : ObjectProperty (Action (ModuleCat.{max u v} R) G) :=
  fun X ↦ ∀ x : X.V, IsOpen (MulAction.stabilizer G x : Set G)

/-- The category of discrete `R`-modules equipped with a continuous `G`-action, modeled by the
equivalent intrinsic open-stabilizer condition. -/
@[stacks 04JF "category of discrete continuous module actions"]
abbrev DiscreteModuleCat := (openStabilizer R G).FullSubcategory

namespace OpenStabilizer

/-- Membership in `openStabilizer` is the pointwise open-stabilizer condition. -/
theorem mem_iff (X : Action (ModuleCat.{max u v} R) G) :
    openStabilizer R G X ↔ ∀ x : X.V, IsOpen (MulAction.stabilizer G x : Set G) := Iff.rfl

/-- On a discrete topology, the open-stabilizer condition is equivalent to continuity of the
action.  The topology is an explicit view because `ModuleCat R` does not own one canonically. -/
theorem continuousSMul_iff (X : Action (ModuleCat.{max u v} R) G)
    [TopologicalSpace X.V] [DiscreteTopology X.V] :
    ContinuousSMul G X.V ↔ openStabilizer R G X :=
  continuousSMul_iff_stabilizer_isOpen

/-- Finitely many vectors in a discrete action of a compact group have a
common open normal stabilizer. Compactness is used only to take a normal
subgroup inside the clopen intersection of their stabilizers. -/
theorem exists_openNormalSubgroup_fixing [CompactSpace G]
    (X : DiscreteModuleCat R G) {ι : Type*} [Finite ι] (a : ι → X.obj.V) :
    ∃ U : OpenNormalSubgroup G,
      ∀ (g : G), g ∈ U → ∀ i, (X.obj.ρ g).hom (a i) = a i := by
  let H : Subgroup G := ⨅ i, MulAction.stabilizer G (a i)
  have hH : IsOpen (H : Set G) := by
    simp only [H, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i ↦ X.property (a i)
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (W := (H : Set G)) ⟨H.isClosed_of_isOpen hH, hH⟩ H.one_mem
  refine ⟨U, fun g hg i ↦ ?_⟩
  exact (iInf_le (fun i ↦ MulAction.stabilizer G (a i)) i) (hU hg)

section QuotientInduction
set_option backward.isDefEq.respectTransparency false

/-- The quotient free module on a coefficient module, inflated to G. -/
noncomputable def quotientInduced (U : OpenNormalSubgroup G) (M : ModuleCat.{max u v} R) :
    DiscreteModuleCat R G := by
  let φ := QuotientGroup.mk' U.toSubgroup
  let X : Action (ModuleCat.{max u v} R) G :=
    { V := ModuleCat.of R ((G ⧸ U.toSubgroup) →₀ M)
      ρ :=
        { toFun := fun g ↦ ModuleCat.ofHom (Finsupp.lmapDomain M R (fun q ↦ φ g * q))
          map_one' := by
            apply ModuleCat.hom_ext
            apply Finsupp.lhom_ext
            intro q m
            simp [Finsupp.lmapDomain_apply]
          map_mul' := by
            intro g h
            apply ModuleCat.hom_ext
            apply Finsupp.lhom_ext
            intro q m
            simp [Finsupp.lmapDomain_apply, mul_assoc] } }
  refine ⟨X, fun x ↦ ?_⟩
  apply Subgroup.isOpen_mono (H₁ := U.toSubgroup) _ U.isOpen
  intro g hg
  change (Finsupp.lmapDomain M R (fun q ↦ φ g * q)) x = x
  have hφ : φ g = 1 := (QuotientGroup.eq_one_iff g).2 hg
  simp only [hφ, one_mul]
  change Finsupp.mapDomain id x = x
  exact Finsupp.mapDomain_id

@[simp]
theorem quotientInduced_ρ_single (U : OpenNormalSubgroup G) (M : ModuleCat.{max u v} R)
    (g : G) (q : G ⧸ U.toSubgroup) (m : M) :
    ((quotientInduced R G U M).obj.ρ g).hom (Finsupp.single q m) =
      Finsupp.single (QuotientGroup.mk' U.toSubgroup g * q) m := by
  change Finsupp.mapDomain _ (Finsupp.single q m) = _
  exact Finsupp.mapDomain_single

/-- Coefficientwise maps on quotient-induced modules. -/
noncomputable def quotientInducedMap (U : OpenNormalSubgroup G) {M N : ModuleCat.{max u v} R}
    (f : M ⟶ N) : quotientInduced R G U M ⟶ quotientInduced R G U N :=
  ObjectProperty.homMk
    { hom := ModuleCat.ofHom (Finsupp.mapRange.linearMap f.hom)
      comm := fun g ↦ by
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext
        intro q m
        change (Finsupp.mapRange.linearMap f.hom)
          (((quotientInduced R G U M).obj.ρ g).hom (Finsupp.single q m)) =
            ((quotientInduced R G U N).obj.ρ g).hom
              ((Finsupp.mapRange.linearMap f.hom) (Finsupp.single q m))
        simp only [quotientInduced_ρ_single, Finsupp.mapRange.linearMap_apply,
          Finsupp.mapRange_single] }

/-- Quotient induction preserves injective maps, as required in Baer extension. -/
theorem quotientInducedMap_mono (U : OpenNormalSubgroup G) {M N : ModuleCat.{max u v} R}
    (f : M ⟶ N) (hf : Function.Injective f) : Mono (quotientInducedMap R G U f) := by
  apply ((openStabilizer R G).ι ⋙ Action.forget (ModuleCat R) G).mono_of_mono_map
  apply (ModuleCat.mono_iff_injective _).2
  exact Finsupp.mapRange_injective f.hom (map_zero f.hom) hf

/-- The induction map associated to a linear map with U-fixed image.
Its coefficients are quotient lifts of g ↦ ρ(g) ∘ f, so no coset
representatives are chosen. -/
noncomputable def quotientInducedLift (U : OpenNormalSubgroup G) (M : ModuleCat.{max u v} R)
    (J : DiscreteModuleCat R G) (f : M →ₗ[R] J.obj.V)
    (hf : ∀ g : G, g ∈ U → ∀ x, (J.obj.ρ g).hom (f x) = f x) :
    quotientInduced R G U M ⟶ J := by
  let c : (G ⧸ U.toSubgroup) → M →ₗ[R] J.obj.V :=
    _root_.Quotient.lift (fun g : G ↦ (J.obj.ρ g).hom.comp f) (by
      intro a b hab
      apply LinearMap.ext
      intro x
      have hx := hf (a⁻¹ * b) (QuotientGroup.leftRel_apply.mp hab) x
      have hm : (J.obj.ρ b).hom (f x) =
          (J.obj.ρ a).hom ((J.obj.ρ (a⁻¹ * b)).hom (f x)) := by
        simpa only [mul_inv_cancel_left, End.mul_def, ModuleCat.hom_comp,
          LinearMap.comp_apply] using
          congrArg (fun t ↦ t.hom (f x)) (J.obj.ρ.map_mul a (a⁻¹ * b))
      rw [hx] at hm
      exact hm.symm)
  refine ObjectProperty.homMk { hom := ModuleCat.ofHom (Finsupp.lsum ℕ c), comm := ?_ }
  intro g
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro q m
  induction q using Quotient.inductionOn with | h a =>
    change (Finsupp.lsum ℕ c)
        (((quotientInduced R G U M).obj.ρ g).hom (Finsupp.single _ m)) =
      (J.obj.ρ g).hom ((Finsupp.lsum ℕ c) (Finsupp.single _ m))
    rw [quotientInduced_ρ_single, Finsupp.lsum_single, Finsupp.lsum_single]
    change (J.obj.ρ (g * a)).hom (f m) = (J.obj.ρ g).hom ((J.obj.ρ a).hom (f m))
    simpa only [End.mul_def, ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun t ↦ t.hom (f m)) (J.obj.ρ.map_mul g a)

@[simp]
theorem quotientInducedLift_single (U : OpenNormalSubgroup G) (M : ModuleCat.{max u v} R)
    (J : DiscreteModuleCat R G) (f : M →ₗ[R] J.obj.V)
    (hf : ∀ g : G, g ∈ U → ∀ x, (J.obj.ρ g).hom (f x) = f x) (x : M) :
    (quotientInducedLift R G U M J f hf).hom.hom (Finsupp.single 1 x) = f x := by
  change (Finsupp.lsum ℕ _) (Finsupp.single (QuotientGroup.mk' U.toSubgroup 1) x) = _
  rw [Finsupp.lsum_single]
  change (J.obj.ρ 1).hom (f x) = f x
  simp

/-- Over a finite ring, the underlying module of an injective discrete action
of a compact group is injective. A Baer map has a common open normal stabilizer;
extend its finite-quotient induced map and evaluate at the identity coset. -/
theorem finite_ring_injective_underlying (S : Type (max u v)) [Ring S] [Finite S]
    (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (J : DiscreteModuleCat S G) [Injective J] : Injective J.obj.V := by
  refine Module.injective_object_of_injective_module S J.obj.V (inj := ?_)
  apply Module.Baer.injective
  intro I f
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_fixing S G J f
  let i : ModuleCat.of S I ⟶ ModuleCat.of S S := ModuleCat.ofHom I.subtype
  let j := quotientInducedMap S G U i
  letI : Mono j := quotientInducedMap_mono S G U i Subtype.val_injective
  let g := quotientInducedLift S G U (ModuleCat.of S I) J f hU
  obtain ⟨h, hh⟩ := Injective.factors g j
  refine ⟨h.hom.hom.hom.comp (Finsupp.lsingle 1), fun x hx ↦ ?_⟩
  change h.hom.hom.hom (Finsupp.single 1 x) = f ⟨x, hx⟩
  have he := congrArg
    (fun t : quotientInduced S G U (ModuleCat.of S I) ⟶ J ↦
      t.hom.hom (Finsupp.single 1 ⟨x, hx⟩)) hh
  change h.hom.hom.hom
      ((Finsupp.mapRange.linearMap I.subtype) (Finsupp.single 1 ⟨x, hx⟩)) =
    (quotientInducedLift S G U (ModuleCat.of S I) J f hU).hom.hom
      (Finsupp.single 1 ⟨x, hx⟩) at he
  rw [quotientInducedLift_single] at he
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single] at he
  exact he

end QuotientInduction

/-- The open-stabilizer property contains a zero object. -/
instance containsZero : (openStabilizer R G).ContainsZero where
  exists_zero := by
    let Z : Action (ModuleCat.{max u v} R) G :=
      Action.trivial G (ModuleCat.of R PUnit.{max u v + 1})
    letI : Subsingleton Z.V := inferInstanceAs (Subsingleton PUnit.{max u v + 1})
    refine ⟨Z, ?_, ?_⟩
    · show IsZero Z
      apply (IsZero.iff_id_eq_zero Z).2
      apply Action.hom_injective
      exact (ModuleCat.isZero_of_subsingleton Z.V).eq_of_src _ _
    · show openStabilizer R G Z
      intro x
      have h : (MulAction.stabilizer G x : Set G) = Set.univ :=
        Set.eq_univ_of_forall fun g ↦
          MulAction.mem_stabilizer_iff.2 (Subsingleton.elim _ _)
      rw [h]
      exact isOpen_univ

/-- The open-stabilizer property is stable under subobjects. -/
instance closedUnderSubobjects : (openStabilizer R G).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := by
    letI : Mono f.hom := inferInstanceAs (Mono ((Action.forget (ModuleCat R) G).map f))
    have hf := (ModuleCat.mono_iff_injective f.hom).1 inferInstance
    intro x
    have heq : (MulAction.stabilizer G x : Set G) =
        (MulAction.stabilizer G (f.hom x) : Set G) := by
      ext g
      change (X.ρ g).hom x = x ↔ (Y.ρ g).hom (f.hom x) = f.hom x
      have hc := ConcreteCategory.congr_hom (f.comm g) x
      exact ⟨fun h ↦ hc.symm.trans (congrArg f.hom h),
        fun h ↦ hf (hc.trans h)⟩
    rw [heq]
    exact hY (f.hom x)

/-- For a topological group, the open-stabilizer property is stable under quotient objects:
the stabilizer of a quotient element contains the open stabilizer of any lift. -/
instance closedUnderQuotients [IsTopologicalGroup G] :
    (openStabilizer R G).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    letI : Epi f.hom := inferInstanceAs (Epi ((Action.forget (ModuleCat R) G).map f))
    have hf := (ModuleCat.epi_iff_surjective f.hom).1 inferInstance
    intro y
    obtain ⟨x, rfl⟩ := hf y
    apply Subgroup.isOpen_mono (H₁ := MulAction.stabilizer G x) _ (hX x)
    intro g hg
    change (Y.ρ g).hom (f.hom x) = f.hom x
    exact (ConcreteCategory.congr_hom (f.comm g) x).symm.trans (congrArg f.hom hg)

/-- The open-stabilizer property is stable under finite products. -/
instance closedUnderFiniteProducts :
    (openStabilizer R G).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape := by
    intro J hJ
    refine ⟨?_⟩
    rintro X ⟨p⟩ x
    have heq : (MulAction.stabilizer G x : Set G) =
        ⋂ j : J, (MulAction.stabilizer G ((p.π.app ⟨j⟩).hom x) : Set G) := by
      ext g
      rw [Set.mem_iInter]
      constructor
      · intro hg j
        change ((p.diag.obj ⟨j⟩).ρ g).hom ((p.π.app ⟨j⟩).hom x) = _
        exact (ConcreteCategory.congr_hom ((p.π.app ⟨j⟩).comm g) x).symm.trans
          (congrArg (p.π.app ⟨j⟩).hom hg)
      · intro hg
        change (X.ρ g).hom x = x
        apply Concrete.isLimit_ext (p.diag ⋙ Action.forget (ModuleCat R) G)
          (isLimitOfPreserves (Action.forget (ModuleCat R) G) p.isLimit)
        intro j
        exact (ConcreteCategory.congr_hom ((p.π.app j).comm g) x).trans (hg j.as)
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ p.prop_diag_obj ⟨j⟩ ((p.π.app ⟨j⟩).hom x)

/-- The inclusion of discrete continuous module actions preserves monomorphisms. -/
instance inclusionPreservesMonomorphisms :
    (openStabilizer R G).ι.PreservesMonomorphisms :=
  (openStabilizer R G).preservesMonomorphisms_ι_of_isNormalEpiCategory

end OpenStabilizer

end CategoryTheory.Action.ModuleCat
