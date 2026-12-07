module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Complement
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyCatenary
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.Topology.Specialization.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite.Immersion

/-!
# Localization of cycle groups on algebraic spaces

Fixed-degree cycle maps associated to an open subspace and its reduced closed
complement, packaged as a short complex of abelian groups.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Function Set

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The group of degree-`k` cycles on an open subspace, relative to the
composite structure morphism and the dimension function `δ` on the base. -/
abbrev OpenSubspace.cycleGroup {S : Scheme.{u}} {B X : AlgebraicSpace S}
    (U : OpenSubspace X) (f : X ⟶ B) [LocallyOfFiniteType f]
    (δ : Points B → ℤ) (k : ℤ) :
    AddSubgroup (Function.locallyFinsupp (Points U.X) ℤ) :=
  @Hom.cycleGroup S B U.X (U.ι ≫ f)
    (locallyOfFiniteType_openSubspace_comp U f) δ k

/-- The group of degree-`k` cycles on a closed subspace, relative to the
composite structure morphism and the dimension function `δ` on the base. -/
abbrev ClosedSubspace.cycleGroup {S : Scheme.{u}} {B X : AlgebraicSpace S}
    (W : ClosedSubspace X) (f : X ⟶ B) [LocallyOfFiniteType f]
    (δ : Points B → ℤ) (k : ℤ) :
    AddSubgroup (Function.locallyFinsupp (Points W.X) ℤ) :=
  @Hom.cycleGroup S B W.X (W.ι ≫ f)
    (locallyOfFiniteType_closedSubspace_comp W f) δ k

namespace Hom.Localization

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
variable (f : X ⟶ B) [LocallyOfFiniteType f] (δ : Points B → ℤ) (U : OpenSubspace X) (k : ℤ)

/-- Coefficientwise restriction of a cycle along an open immersion has locally
finite support. -/
private theorem openPullback_locallyFiniteSupport (α : Hom.cycleGroup f δ k) :
    LocallyFiniteSupport fun u : Points U.X ↦
      (α : Function.locallyFinsupp (Points X) ℤ) (Points.map U.ι u) := by
  letI : IsOpenImmersion U.ι := U.isOpenImmersion
  letI : Mono U.ι := IsImmersion.mono
  intro u
  obtain ⟨t, ht, hfinite⟩ := α.val.locallyFiniteSupport (Points.map U.ι u)
  refine ⟨Points.map U.ι ⁻¹' t, (Points.continuous_map U.ι).continuousAt.preimage_mem_nhds ht, ?_⟩
  change (Points.map U.ι ⁻¹' (t ∩ α.val.support)).Finite
  exact Set.Finite.preimage (Points.map_injective_of_mono U.ι).injOn hfinite

/-- The underlying locally finite cycle obtained by restricting coefficients
along `U.ι`. -/
private def openPullbackCycle (α : Hom.cycleGroup f δ k) :
    Function.locallyFinsupp (Points U.X) ℤ where
  toFun := fun u ↦ (α : Function.locallyFinsupp (Points X) ℤ) (Points.map U.ι u)
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' := fun u _ ↦
    openPullback_locallyFiniteSupport f δ U k α u

/-- Coefficientwise restriction along `U.ι` preserves the relative degree `k`. -/
private theorem openPullback_mem (α : Hom.cycleGroup f δ k) :
    openPullbackCycle f δ U k α ∈ U.cycleGroup f δ k := by
  letI : IsOpenImmersion U.ι := U.isOpenImmersion
  intro u hu
  have hdegree := α.property (Points.map U.ι u) hu
  change δ (Points.map (U.ι ≫ f) u) + (residueFieldTrdegAt (U.ι ≫ f) u : ℤ) = k
  rw [residueFieldTrdegAt.comp_eq_of_locallyQuasiFinite U.ι f, Points.map_comp]
  exact hdegree

/-- The value of open restriction on a cycle of fixed relative degree. -/
private def openPullbackValue (α : Hom.cycleGroup f δ k) : U.cycleGroup f δ k :=
  ⟨openPullbackCycle f δ U k α, openPullback_mem f δ U k α⟩

/-- Open restriction sends the zero cycle to zero. -/
private theorem openPullbackValue_zero : openPullbackValue f δ U k 0 = 0 := by
  apply Subtype.ext
  ext u
  rfl

/-- Open restriction preserves addition of cycles. -/
private theorem openPullbackValue_add (α β : Hom.cycleGroup f δ k) :
    openPullbackValue f δ U k (α + β) =
      openPullbackValue f δ U k α + openPullbackValue f δ U k β := by
  apply Subtype.ext
  ext u
  rfl

/-- Restriction of `k`-cycles along the open immersion `U.ι`. -/
@[expose] def openPullback : Hom.cycleGroup f δ k →+ U.cycleGroup f δ k where
  toFun := fun α ↦
    ⟨{ toFun := fun u ↦
          (α : Function.locallyFinsupp (Points X) ℤ) (Points.map U.ι u)
       supportWithinDomain' := Set.subset_univ _
       supportLocallyFiniteWithinDomain' := by
         intro u _
         exact openPullback_locallyFiniteSupport f δ U k α u },
      by exact openPullback_mem f δ U k α⟩
  map_zero' := by exact openPullbackValue_zero f δ U k
  map_add' := by
    intro α β
    exact openPullbackValue_add f δ U k α β

/-- Open restriction evaluates by reading coefficients along `Points.map U.ι`. -/
theorem openPullback_apply (α : Hom.cycleGroup f δ k) (u : Points U.X) :
    (openPullback f δ U k α : Function.locallyFinsupp (Points U.X) ℤ) u =
      (α : Function.locallyFinsupp (Points X) ℤ) (Points.map U.ι u) := by
  rfl

/-- For a quasi-separated algebraic space locally of finite type over a
quasi-separated universally catenary base with dimension function `δ`,
restriction of degree-`k` cycles to an open subspace is surjective. -/
theorem openPullback_surjective {S : Scheme.{u}} {B X : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (U : OpenSubspace X) (k : ℤ) : Function.Surjective (openPullback f δ U k) := by
  classical
  letI : IsOpenImmersion U.ι := U.isOpenImmersion
  letI : Mono U.ι := IsImmersion.mono
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let e := Points.map U.ι
  have he : Topology.IsEmbedding e := IsImmersion.isEmbedding_points _
  intro α
  let a : Points X → ℤ := fun x ↦ ∑ᶠ y ∈ e ⁻¹' {x}, α.val y
  have ha : LocallyFiniteSupport a := by
    intro x
    obtain ⟨V, hxV, hV⟩ :=
      @TopologicalSpace.LocallyNoetherianSpace.exists_open (Points X)
        (instTopologicalSpacePoints X) inferInstance x
    letI : TopologicalSpace.NoetherianSpace V := hV
    have himage : e '' (e ⁻¹' (V : Set (Points X))) ⊆ (V : Set (Points X)) := by
      rintro z ⟨y, hy, rfl⟩
      exact hy
    have hcompact : IsCompact (e ⁻¹' (V : Set (Points X))) := by
      apply he.isCompact_iff.mpr
      have hsub : e '' (e ⁻¹' (V : Set (Points X))) ⊆
          Set.range (Subtype.val : V → Points X) := by
        intro z hz
        exact ⟨⟨z, himage hz⟩, rfl⟩
      have h := (TopologicalSpace.NoetherianSpace.isCompact
        ((Subtype.val : V → Points X) ⁻¹' (e '' (e ⁻¹' (V : Set (Points X)))))).image
          (f := (Subtype.val : V → Points X)) continuous_subtype_val
      rwa [Set.image_preimage_eq_of_subset hsub] at h
    have hfinite := α.val.locallyFiniteSupport.finite_inter_support_of_isCompact hcompact
    refine ⟨V, V.isOpen.mem_nhds hxV, (hfinite.image e).subset ?_⟩
    rintro z ⟨hzV, hz⟩
    obtain ⟨y, hy, hα⟩ := exists_ne_zero_of_finsum_mem_ne_zero hz
    have hy' : e y = z := hy
    refine ⟨y, ⟨?_, hα⟩, hy'⟩
    change e y ∈ V
    rw [hy']
    exact hzV
  let raw : Function.locallyFinsupp (Points X) ℤ :=
    { toFun := a
      supportWithinDomain' := Set.subset_univ _
      supportLocallyFiniteWithinDomain' := fun x _ ↦ ha x }
  have hmem : raw ∈ Hom.cycleGroup f δ k := by
    intro x hx
    obtain ⟨y, hy, hα⟩ := exists_ne_zero_of_finsum_mem_ne_zero hx
    have hy' : e y = x := hy
    have hdegree := α.property y hα
    change δ (Points.map (U.ι ≫ f) y) + (residueFieldTrdegAt (U.ι ≫ f) y : ℤ) = k at hdegree
    rw [residueFieldTrdegAt.comp_eq_of_locallyQuasiFinite U.ι f, Points.map_comp] at hdegree
    change δ (Points.map f x) + (residueFieldTrdegAt f x : ℤ) = k
    simpa only [← hy'] using hdegree
  refine ⟨⟨raw, hmem⟩, ?_⟩
  apply Subtype.ext
  ext u
  change (∑ᶠ y ∈ e ⁻¹' {e u}, α.val y) = α.val u
  have hfiber : e ⁻¹' {e u} = {u} := by
    ext y
    exact he.injective.eq_iff
  rw [hfiber, finsum_mem_singleton]

/-- Weight-1 closed-immersion pushforward of a cycle has locally finite support. -/
private theorem closedPushforward_locallyFiniteSupport
    (α : U.reducedComplement.cycleGroup f δ k) :
    LocallyFiniteSupport fun x : Points X ↦
      ∑ᶠ y ∈ Points.map U.reducedComplement.ι ⁻¹' {x},
        (α : Function.locallyFinsupp (Points U.reducedComplement.X) ℤ) y := by
  letI : IsClosedImmersion U.reducedComplement.ι := U.reducedComplement.isClosedImmersion
  let e := Points.map U.reducedComplement.ι
  have he : Topology.IsClosedEmbedding e :=
    ⟨IsImmersion.isEmbedding_points _, IsClosedImmersion.isClosed_range_points _⟩
  intro x
  by_cases hx : x ∈ Set.range e
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨t, ht, hfinite⟩ := α.val.locallyFiniteSupport y
    obtain ⟨v, hvt, hvopen, hyv⟩ := mem_nhds_iff.mp ht
    refine ⟨(e '' vᶜ)ᶜ, (he.isClosedMap _ hvopen.isClosed_compl).isOpen_compl.mem_nhds ?_, ?_⟩
    · rintro ⟨z, hz, hzy⟩
      exact hz (he.injective hzy ▸ hyv)
    · apply ((hfinite.subset (Set.inter_subset_inter_left _ hvt)).image e).subset
      rintro z ⟨hz, hsum⟩
      obtain ⟨w, hw, hα⟩ := exists_ne_zero_of_finsum_mem_ne_zero hsum
      have hw' : e w = z := hw
      refine ⟨w, ⟨?_, hα⟩, hw'⟩
      by_contra hwv
      exact hz ⟨w, hwv, hw'⟩
  · refine ⟨(Set.range e)ᶜ, he.isClosed_range.isOpen_compl.mem_nhds hx, ?_⟩
    apply Set.finite_empty.subset
    rintro z ⟨hz, hsum⟩
    obtain ⟨w, hw, _⟩ := exists_ne_zero_of_finsum_mem_ne_zero hsum
    exact (hz ⟨w, hw⟩).elim

/-- The underlying locally finite cycle obtained by weight-1 pushforward along
`U.reducedComplement.ι`. -/
private def closedPushforwardCycle (α : U.reducedComplement.cycleGroup f δ k) :
    Function.locallyFinsupp (Points X) ℤ where
  toFun := fun x ↦
    ∑ᶠ y ∈ Points.map U.reducedComplement.ι ⁻¹' {x},
      (α : Function.locallyFinsupp (Points U.reducedComplement.X) ℤ) y
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' := fun x _ ↦
    closedPushforward_locallyFiniteSupport f δ U k α x

/-- Weight-1 pushforward along `U.reducedComplement.ι` preserves the relative
degree `k`. -/
private theorem closedPushforward_mem (α : U.reducedComplement.cycleGroup f δ k) :
    closedPushforwardCycle f δ U k α ∈ Hom.cycleGroup f δ k := by
  letI : IsClosedImmersion U.reducedComplement.ι := U.reducedComplement.isClosedImmersion
  intro x hx
  obtain ⟨y, hy, hα⟩ := exists_ne_zero_of_finsum_mem_ne_zero hx
  have hy' : Points.map U.reducedComplement.ι y = x := hy
  have hdegree := α.property y hα
  change δ (Points.map (U.reducedComplement.ι ≫ f) y) +
    (residueFieldTrdegAt (U.reducedComplement.ι ≫ f) y : ℤ) = k at hdegree
  rw [residueFieldTrdegAt.comp_eq_of_locallyQuasiFinite U.reducedComplement.ι f,
    Points.map_comp, hy'] at hdegree
  exact hdegree

/-- The value of reduced-complement pushforward on a cycle of fixed relative
degree. -/
private def closedPushforwardValue (α : U.reducedComplement.cycleGroup f δ k) :
    Hom.cycleGroup f δ k :=
  ⟨closedPushforwardCycle f δ U k α, closedPushforward_mem f δ U k α⟩

/-- Reduced-complement pushforward sends the zero cycle to zero. -/
private theorem closedPushforwardValue_zero : closedPushforwardValue f δ U k 0 = 0 := by
  apply Subtype.ext
  ext x
  change (∑ᶠ y ∈ Points.map U.reducedComplement.ι ⁻¹' {x}, (0 : ℤ)) = 0
  simp

/-- Reduced-complement pushforward preserves addition of cycles. -/
private theorem closedPushforwardValue_add
    (α β : U.reducedComplement.cycleGroup f δ k) :
    closedPushforwardValue f δ U k (α + β) =
      closedPushforwardValue f δ U k α + closedPushforwardValue f δ U k β := by
  letI : IsClosedImmersion U.reducedComplement.ι := U.reducedComplement.isClosedImmersion
  letI : Mono U.reducedComplement.ι := IsImmersion.mono
  apply Subtype.ext
  ext x
  change (∑ᶠ y ∈ Points.map U.reducedComplement.ι ⁻¹' {x},
      ((α.val y) + (β.val y))) = _
  exact finsum_mem_add_distrib
    (Set.Finite.preimage (Points.map_injective_of_mono _).injOn (Set.finite_singleton x))

/-- Pushforward of `k`-cycles along the reduced-complement closed immersion. -/
def closedPushforward :
    U.reducedComplement.cycleGroup f δ k →+ Hom.cycleGroup f δ k where
  toFun := closedPushforwardValue f δ U k
  map_zero' := closedPushforwardValue_zero f δ U k
  map_add' := closedPushforwardValue_add f δ U k

/-- Reduced-complement pushforward evaluates by a weight-1 finsum on the fiber of
`Points.map U.reducedComplement.ι`. -/
theorem closedPushforward_apply (α : U.reducedComplement.cycleGroup f δ k)
    (x : Points X) :
    (closedPushforward f δ U k α : Function.locallyFinsupp (Points X) ℤ) x =
      ∑ᶠ y ∈ Points.map U.reducedComplement.ι ⁻¹' {x},
        (α : Function.locallyFinsupp (Points U.reducedComplement.X) ℤ) y := by
  rfl

/-- Pushforward from the reduced complement followed by restriction to the open
subspace is zero. -/
theorem closedPushforward_comp_openPullback :
    AddCommGrpCat.ofHom (closedPushforward f δ U k) ≫
      AddCommGrpCat.ofHom (openPullback f δ U k) = 0 := by
  ext α u
  change (∑ᶠ y ∈ Points.map U.reducedComplement.ι ⁻¹' {Points.map U.ι u}, α.val y) = 0
  have hempty : Points.map U.reducedComplement.ι ⁻¹' {Points.map U.ι u} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hclosed : Points.map U.ι u ∈ U.reducedComplement.pointsSet :=
      ⟨y, hy⟩
    rw [(U.reducedComplement_spec).1] at hclosed
    exact hclosed ⟨u, rfl⟩
  rw [hempty]
  simp

/-- The localization short complex of `k`-cycle groups associated to an open
subspace and its reduced closed complement. -/
@[expose] def complex : ShortComplex Ab.{u + 1} :=
  ShortComplex.mk (AddCommGrpCat.ofHom (closedPushforward f δ U k))
    (AddCommGrpCat.ofHom (openPullback f δ U k))
    (closedPushforward_comp_openPullback f δ U k)

/-- The first arrow of the localization complex is reduced-complement
pushforward. -/
theorem complex_f :
    (complex f δ U k).f = AddCommGrpCat.ofHom (closedPushforward f δ U k) := by
  rfl

/-- The second arrow of the localization complex is open restriction. -/
theorem complex_g :
    (complex f δ U k).g = AddCommGrpCat.ofHom (openPullback f δ U k) := by
  rfl

/-- For a quasi-separated algebraic space locally of finite type over a
quasi-separated universally catenary base with dimension function `δ`,
pushforward from the reduced closed complement and restriction to an open
subspace form an exact sequence of degree-`k` cycle groups, with surjective
restriction. -/
theorem exact {S : Scheme.{u}} {B X : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (U : OpenSubspace X) (k : ℤ) :
    (complex f δ U k).Exact ∧ Epi (complex f δ U k).g := by
  classical
  letI : IsClosedImmersion U.reducedComplement.ι := U.reducedComplement.isClosedImmersion
  letI : Mono U.reducedComplement.ι := IsImmersion.mono
  let e := Points.map U.reducedComplement.ι
  have hinj : Function.Injective e := Points.map_injective_of_mono _
  constructor
  · apply (ShortComplex.ab_exact_iff _).mpr
    intro α hα
    change openPullback f δ U k α = 0 at hα
    let raw : Function.locallyFinsupp (Points U.reducedComplement.X) ℤ :=
      { toFun := fun y ↦ α.val (e y)
        supportWithinDomain' := Set.subset_univ _
        supportLocallyFiniteWithinDomain' := by
          intro y _
          obtain ⟨t, ht, hfinite⟩ := α.val.locallyFiniteSupport (e y)
          refine ⟨e ⁻¹' t, (Points.continuous_map _).continuousAt.preimage_mem_nhds ht, ?_⟩
          change (e ⁻¹' (t ∩ α.val.support)).Finite
          exact Set.Finite.preimage hinj.injOn hfinite }
    have hmem : raw ∈ U.reducedComplement.cycleGroup f δ k := by
      intro y hy
      have hdegree := α.property (e y) hy
      change δ (Points.map (U.reducedComplement.ι ≫ f) y) +
        (residueFieldTrdegAt (U.reducedComplement.ι ≫ f) y : ℤ) = k
      rw [residueFieldTrdegAt.comp_eq_of_locallyQuasiFinite U.reducedComplement.ι f,
        Points.map_comp]
      exact hdegree
    refine ⟨⟨raw, hmem⟩, ?_⟩
    apply Subtype.ext
    ext x
    change (∑ᶠ y ∈ e ⁻¹' {x}, α.val (e y)) = α.val x
    by_cases hx : x ∈ U.reducedComplement.pointsSet
    · obtain ⟨y, rfl⟩ := hx
      have hfiber : e ⁻¹' {e y} = {y} := by
        ext z
        exact hinj.eq_iff
      rw [hfiber, finsum_mem_singleton]
    · have hxU : x ∈ U.pointsSet := by
        rw [(U.reducedComplement_spec).1] at hx
        exact Classical.not_not.mp hx
      obtain ⟨u, rfl⟩ := hxU
      have hz : α.val (Points.map U.ι u) = 0 :=
        congrArg (fun β : U.cycleGroup f δ k ↦ β.val u) hα
      have hfiber : e ⁻¹' {Points.map U.ι u} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hx ⟨y, hy⟩
      rw [hfiber]
      simpa using hz.symm
  · apply (AddCommGrpCat.epi_iff_surjective _).mpr
    exact openPullback_surjective f δ U k

end Hom.Localization

end AlgebraicGeometry.AlgebraicSpace
