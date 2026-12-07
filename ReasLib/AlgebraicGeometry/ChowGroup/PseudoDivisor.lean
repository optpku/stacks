module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.WeilDivisor
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin
public import ReasLib.AlgebraicGeometry.ChowGroup.Supported
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.GenericPoint
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Pseudo
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection.GenericGerm
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Intersection of pseudo-divisors with supported Chow classes

This file defines pseudo-divisor intersection first on cycles and then on Chow classes carrying
an explicit closed support. It also compares the construction for a global section with the
zero-scheme Gysin homomorphism.
-/

@[expose] public section

open CategoryTheory Function Opposite Set Topology
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PseudoDivisor

/-- The germ of the complement section of `D` at a point outside its support. -/
noncomputable def complementGerm {X : Scheme.{u}} (D : PseudoDivisor X)
    (x : X) (hx : x ∉ D.support) : RingedSpace.stalkModuleCat D.lineBundle x :=
  ((Scheme.Modules.restrictStalkNatIso (Scheme.Opens.ι D.support.compl)
      (⟨x, hx⟩ : D.support.compl)).hom.app D.lineBundle)
    (TopCat.Presheaf.Γgerm
      (Scheme.Modules.restrict D.lineBundle (Scheme.Opens.ι D.support.compl)).val.presheaf
      (⟨x, hx⟩ : D.support.compl) (D.section_.1 (op ⊤)))

/-- The complement germ transported to the image of the generic point of the reduced point
closure. -/
noncomputable def complementGermAtPointClosureGeneric {X : Scheme.{u}}
    (D : PseudoDivisor X) (x : X) (hx : x ∉ D.support) :
    RingedSpace.stalkModuleCat D.lineBundle
      ((Scheme.PointClosure.ι x).base (genericPoint (Scheme.PointClosure.scheme x))) :=
  (Scheme.PointClosure.ι_map_genericPoint x).symm ▸ complementGerm D x hx

/-- Pull the complement germ to the generic stalk of the reduced closure of `x`. -/
noncomputable def pointClosureGenericGerm {X : Scheme.{u}} (D : PseudoDivisor X)
    (x : X) (hx : x ∉ D.support) :
    RingedSpace.stalkModuleCat
      ((Scheme.Modules.pullback (Scheme.PointClosure.ι x)).obj D.lineBundle)
      (genericPoint (Scheme.PointClosure.scheme x)) :=
  @RingedSpace.Hom.pullbackStalkUnitHom
    (Scheme.PointClosure.scheme x).toRingedSpace X.toRingedSpace
    (Scheme.PointClosure.ι x).toLRSHom.toShHom D.lineBundle
    (genericPoint (Scheme.PointClosure.scheme x))
    (complementGermAtPointClosureGeneric D x hx)

/-- The meromorphic section on the reduced closure of `x` induced by the complement section
of `D`. -/
noncomputable def pointClosureMeromorphicSection {X : Scheme.{u}} (D : PseudoDivisor X)
    (x : X) (hx : x ∉ D.support) :
    (Scheme.PointClosure.scheme x).toLocallyRingedSpace.meromorphicSections
      ((Scheme.Modules.pullback (Scheme.PointClosure.ι x)).obj D.lineBundle) :=
  @Scheme.Modules.meromorphicSectionOfGenericGerm
    (Scheme.PointClosure.scheme x) inferInstance
    ((Scheme.Modules.pullback (Scheme.PointClosure.ι x)).obj D.lineBundle)
    (Scheme.Modules.Invertible.pullback (Scheme.PointClosure.ι x) D.invertible)
    (pointClosureGenericGerm D x hx)

/-- The generic germ of the induced meromorphic section is the canonical meromorphic-stalk
image of the germ pulled back from `D.section_` on the complement of `D.support`. -/
theorem pointClosureMeromorphicSection_genericGerm {X : Scheme.{u}}
    (D : PseudoDivisor X) (x : X) (hx : x ∉ D.support) :
    SheafOfModules.sectionGermOfCommRing (pointClosureMeromorphicSection D x hx)
        (genericPoint (Scheme.PointClosure.scheme x)) =
      (Scheme.PointClosure.scheme x).toLocallyRingedSpace.meromorphicSectionStalkMap
        ((Scheme.Modules.pullback (Scheme.PointClosure.ι x)).obj D.lineBundle)
        (genericPoint (Scheme.PointClosure.scheme x))
        (pointClosureGenericGerm D x hx) := by
  exact @Scheme.Modules.meromorphicSectionOfGenericGerm_spec
    (Scheme.PointClosure.scheme x) inferInstance
    ((Scheme.Modules.pullback (Scheme.PointClosure.ι x)).obj D.lineBundle)
    (Scheme.Modules.Invertible.pullback (Scheme.PointClosure.ι x) D.invertible)
    (pointClosureGenericGerm D x hx)

/-- The meromorphic section induced on a point closure from a nowhere-vanishing complement
section is nonzero. -/
theorem pointClosureMeromorphicSection_ne_zero {X : Scheme.{u}} (D : PseudoDivisor X)
    (x : X) (hx : x ∉ D.support) :
    pointClosureMeromorphicSection D x hx ≠ 0 := sorry

/-- The divisor of the induced meromorphic section on a point closure has degree one less than
the point. -/
theorem pointClosureDivisorCycle_mem {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (k : ℤ) (x : X) (hx : x ∉ D.support)
    (hdim : p.relativeDimensionFunction δ x = k + 1) :
    @Scheme.nonzeroMeromorphicSectionDivisorCycle (Scheme.PointClosure.scheme x)
        (@Scheme.PointClosure.scheme_isLocallyNoetherian X
          (LocallyOfFiniteType.isLocallyNoetherian p) x) inferInstance
        ((Scheme.Modules.pullback (Scheme.PointClosure.ι x)).obj D.lineBundle)
        (Scheme.Modules.Invertible.pullback (Scheme.PointClosure.ι x) D.invertible)
        (pointClosureMeromorphicSection D x hx)
        (pointClosureMeromorphicSection_ne_zero D x hx) ∈
      AlgebraicCycle.dimensionSubgroup
        ((Scheme.PointClosure.ι x ≫ p).relativeDimensionFunction δ) k := by
  letI := Scheme.Modules.Invertible.pullback (Scheme.PointClosure.ι x) D.invertible
  exact Scheme.Modules.MeromorphicSection.relativeDivisorCycle_mem
    (Scheme.PointClosure.ι x ≫ p) δ
    ((Scheme.Modules.pullback (Scheme.PointClosure.ι x)).obj D.lineBundle)
    (pointClosureMeromorphicSection D x hx) (pointClosureMeromorphicSection_ne_zero D x hx)
    k ((Scheme.Modules.pointClosure_genericPoint_relativeDimensionFunction p δ x).trans hdim)

/-- The degree-`k` divisor cycle on the reduced closure of a point outside the support of
`D`. -/
noncomputable def pointClosureDivisorCycle {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (k : ℤ) (x : X) (hx : x ∉ D.support)
    (hdim : p.relativeDimensionFunction δ x = k + 1) :
    CycleGroup (Scheme.PointClosure.scheme x)
      ((Scheme.PointClosure.ι x ≫ p).relativeDimensionFunction δ) k :=
  ⟨@Scheme.nonzeroMeromorphicSectionDivisorCycle (Scheme.PointClosure.scheme x)
      (@Scheme.PointClosure.scheme_isLocallyNoetherian X
        (LocallyOfFiniteType.isLocallyNoetherian p) x) inferInstance
      ((Scheme.Modules.pullback (Scheme.PointClosure.ι x)).obj D.lineBundle)
      (Scheme.Modules.Invertible.pullback (Scheme.PointClosure.ι x) D.invertible)
      (pointClosureMeromorphicSection D x hx)
      (pointClosureMeromorphicSection_ne_zero D x hx),
    pointClosureDivisorCycle_mem p δ D k x hx hdim⟩

/-- The cycle contributed by a degree-`k + 1` point: first-Chern intersection on the support
of `D`, and the divisor of the complement section off that support. -/
noncomputable def intersectionGeneratorCycle {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (k : ℤ) (x : X) (hx : p.relativeDimensionFunction δ x = k + 1) :
    CycleGroup X (p.relativeDimensionFunction δ) k :=
  @dite _ (x ∈ D.support) (Classical.propDecidable _)
    (fun _ ↦
      @Scheme.Modules.firstChernGeneratorCycle X
        (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance D.lineBundle D.invertible k x hx)
    (fun hmem ↦
      CycleGroup.mapHom (Scheme.PointClosure.ι x)
        ((Scheme.PointClosure.ι x ≫ p).relativeDimensionFunction δ)
        (p.relativeDimensionFunction δ) k
        (pointClosureDivisorCycle p δ D k x hmem hx))

/-- A pseudo-divisor generator is supported on the closure of its source point. -/
theorem intersectionGeneratorCycle_support {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (k : ℤ) (x : X) (hx : p.relativeDimensionFunction δ x = k + 1) :
    (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k
      (intersectionGeneratorCycle p δ D k x hx)).support ⊆ closure ({x} : Set X) := by
  classical
  intro z hz
  unfold intersectionGeneratorCycle at hz
  split_ifs at hz with hm
  · exact @Scheme.Modules.firstChernGeneratorCycle_support X
      (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance D.lineBundle D.invertible k x hx z hz
  · change AlgebraicCycle.map (Scheme.PointClosure.ι x)
      ((Scheme.PointClosure.ι x ≫ p).relativeDimensionFunction δ)
      (p.relativeDimensionFunction δ)
      (CycleGroup.toAlgebraicCycle
        ((Scheme.PointClosure.ι x ≫ p).relativeDimensionFunction δ) k
        (pointClosureDivisorCycle p δ D k x hm hx)) z ≠ 0 at hz
    simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply] at hz
    obtain ⟨w, hw, _⟩ := exists_ne_zero_of_finsum_mem_ne_zero hz
    rw [← Scheme.PointClosure.range_ι x]
    exact ⟨w, hw⟩

/-- The coefficient-weighted pseudo-divisor generator cycles of a supported cycle form a
locally finite family. -/
theorem intersectionGeneratorTermsLocallyFinite {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (T : TopologicalSpace.Closeds X) (k : ℤ) (α : CycleGroup.onClosed p δ T (k + 1)) :
    LocallyFinite fun x : X ↦
      (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k
        (if hx : p.relativeDimensionFunction δ x = k + 1 then
          (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) (k + 1)
            (CycleGroup.onClosedPushforward p δ T (k + 1) α) x) •
              intersectionGeneratorCycle p δ D k x hx
        else 0)).support := by
  classical
  let a := CycleGroup.onClosedPushforward p δ T (k + 1) α
  intro y
  obtain ⟨U, hU, hfinite⟩ := a.1.locallyFiniteSupport y
  obtain ⟨V, hVU, hV, hyV⟩ := mem_nhds_iff.mp hU
  refine ⟨V, hV.mem_nhds hyV, hfinite.subset ?_⟩
  rintro x ⟨z, hz, hzV⟩
  change CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k
    (if hx : p.relativeDimensionFunction δ x = k + 1 then
      (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) (k + 1) a x) •
        intersectionGeneratorCycle p δ D k x hx else 0) z ≠ 0 at hz
  by_cases hx : p.relativeDimensionFunction δ x = k + 1
  · simp only [dif_pos hx] at hz
    have ha : a.1 x ≠ 0 := by
      intro he
      apply hz
      change a.1 x •
        (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k
          (intersectionGeneratorCycle p δ D k x hx)) z = 0
      rw [he, zero_smul]
    have hzgen : z ∈
        (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k
          (intersectionGeneratorCycle p δ D k x hx)).support := by
      intro he
      apply hz
      change a.1 x •
        (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k
          (intersectionGeneratorCycle p δ D k x hx)) z = 0
      rw [he, smul_zero]
    have hzcl := intersectionGeneratorCycle_support p δ D k x hx hzgen
    obtain ⟨w, hwV, hwx⟩ := (mem_closure_iff.mp hzcl) V hV hzV
    have hw : w = x := hwx
    exact ⟨hVU (hw ▸ hwV), ha⟩
  · simp [hx] at hz

/-- The explicit ambient cycle obtained by extending pseudo-divisor intersection from
degree-`k + 1` point generators. -/
noncomputable def ambientIntersectionCycle {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (T : TopologicalSpace.Closeds X) (k : ℤ)
    (α : CycleGroup.onClosed p δ T (k + 1)) : CycleGroup X (p.relativeDimensionFunction δ) k :=
  CycleGroup.locallyFiniteSum (p.relativeDimensionFunction δ) k
    (fun x : X ↦
      if hx : p.relativeDimensionFunction δ x = k + 1 then
        (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) (k + 1)
          (CycleGroup.onClosedPushforward p δ T (k + 1) α) x) •
            intersectionGeneratorCycle p δ D k x hx
      else 0)
    (intersectionGeneratorTermsLocallyFinite p δ D T k α)

/-- The ambient pseudo-divisor intersection cycle is supported on `D.support ∩ T`. -/
theorem ambientIntersectionCycle_support {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (T : TopologicalSpace.Closeds X) (k : ℤ) (α : CycleGroup.onClosed p δ T (k + 1)) :
    (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k
      (ambientIntersectionCycle p δ D T k α)).support ⊆ (D.support ⊓ T : Set X) := sorry

/-- The ambient pseudo-divisor intersection cycle sends zero to zero. -/
theorem ambientIntersectionCycle_zero {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (T : TopologicalSpace.Closeds X) (k : ℤ) :
    ambientIntersectionCycle p δ D T k 0 = 0 := by
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro y
  change (∑ᶠ x, CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k
    (if hx : p.relativeDimensionFunction δ x = k + 1 then
      (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) (k + 1)
        (CycleGroup.onClosedPushforward p δ T (k + 1) 0) x) •
          intersectionGeneratorCycle p δ D k x hx else 0) y) = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro x
  split_ifs <;> simp

/-- The ambient pseudo-divisor intersection cycle preserves addition. -/
theorem ambientIntersectionCycle_add {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (T : TopologicalSpace.Closeds X) (k : ℤ)
    (α β : CycleGroup.onClosed p δ T (k + 1)) :
    ambientIntersectionCycle p δ D T k (α + β) =
      ambientIntersectionCycle p δ D T k α + ambientIntersectionCycle p δ D T k β := by
  classical
  let c (γ : CycleGroup.onClosed p δ T (k + 1)) (x : X) :=
    if hx : p.relativeDimensionFunction δ x = k + 1 then
      (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) (k + 1)
        (CycleGroup.onClosedPushforward p δ T (k + 1) γ) x) •
          intersectionGeneratorCycle p δ D k x hx else 0
  have hc (x : X) : c (α + β) x = c α x + c β x := by
    dsimp [c]
    split_ifs <;> simp [map_add, add_smul]
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro y
  have hfinite (γ : CycleGroup.onClosed p δ T (k + 1)) :
      Function.HasFiniteSupport (fun x ↦
        CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k (c γ x) y) :=
    (intersectionGeneratorTermsLocallyFinite p δ D T k γ).point_finite y
  change (∑ᶠ x, CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k
      (c (α + β) x) y) =
    (∑ᶠ x, CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k (c α x) y) +
    (∑ᶠ x, CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k (c β x) y)
  simp only [hc, map_add, Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
  exact finsum_add_distrib (hfinite α) (hfinite β)

/-- The additive ambient cycle map underlying pseudo-divisor intersection. -/
noncomputable def ambientIntersectionCycleHom {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (T : TopologicalSpace.Closeds X) (k : ℤ) :
    CycleGroup.onClosed p δ T (k + 1) →+ CycleGroup X (p.relativeDimensionFunction δ) k where
  toFun := ambientIntersectionCycle p δ D T k
  map_zero' := ambientIntersectionCycle_zero p δ D T k
  map_add' := ambientIntersectionCycle_add p δ D T k

/-- The concrete pseudo-divisor intersection map on cycles, with target on
`D.support ∩ T`. -/
noncomputable def intersectionCycle {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (T : TopologicalSpace.Closeds X) (k : ℤ) :
    CycleGroup.onClosed p δ T (k + 1) →+
      CycleGroup.onClosed p δ (D.support ⊓ T) k :=
  (CycleGroup.restrictToClosedHom p δ (D.support ⊓ T) k).comp
    (ambientIntersectionCycleHom p δ D T k)

/-- Every point in the support of the cycle `D · α` maps into `D.support ∩ T`. -/
theorem intersectionCycle_support {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (T : TopologicalSpace.Closeds X) (k : ℤ) (α : CycleGroup.onClosed p δ T (k + 1)) :
    Set.MapsTo (Scheme.IdealSheafData.vanishingIdeal (D.support ⊓ T)).subschemeι
      (CycleGroup.toAlgebraicCycle
        (((Scheme.IdealSheafData.vanishingIdeal (D.support ⊓ T)).subschemeι ≫ p).relativeDimensionFunction δ)
        k (intersectionCycle p δ D T k α)).support
      (D.support ⊓ T : Set X) := by
  intro z _
  have h := Set.mem_range_self (f :=
    (Scheme.IdealSheafData.vanishingIdeal (D.support ⊓ T)).subschemeι) z
  rw [Scheme.IdealSheafData.range_vanishingIdeal_subschemeι] at h
  exact h

/-- Pseudo-divisor intersection sends rational boundaries to rational boundaries. -/
theorem intersectionCycle_mem_boundaries {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (T : TopologicalSpace.Closeds X) (k : ℤ) :
    @RationalEquivalence.boundaries
        (Scheme.IdealSheafData.vanishingIdeal T).subscheme
        (@Scheme.IdealSheafData.subschemeIsLocallyNoetherian X
          (LocallyOfFiniteType.isLocallyNoetherian p)
          (Scheme.IdealSheafData.vanishingIdeal T))
        (((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p).relativeDimensionFunction δ)
        inferInstance (k + 1) ≤
      (@RationalEquivalence.boundaries
        (Scheme.IdealSheafData.vanishingIdeal (D.support ⊓ T)).subscheme
        (@Scheme.IdealSheafData.subschemeIsLocallyNoetherian X
          (LocallyOfFiniteType.isLocallyNoetherian p)
          (Scheme.IdealSheafData.vanishingIdeal (D.support ⊓ T)))
        (((Scheme.IdealSheafData.vanishingIdeal (D.support ⊓ T)).subschemeι ≫ p).relativeDimensionFunction δ)
        inferInstance k).comap
        (intersectionCycle p δ D T k) := sorry

/-- Intersection with `D` lowers Chow degree by one and is supported on
`D.support ∩ T`. -/
noncomputable def intersection {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (T : TopologicalSpace.Closeds X) (k : ℤ) :
    ChowGroup.onClosed p δ T (k + 1) →+ ChowGroup.onClosed p δ (D.support ⊓ T) k :=
  QuotientAddGroup.map
    (@RationalEquivalence.boundaries
      (Scheme.IdealSheafData.vanishingIdeal T).subscheme
      (@Scheme.IdealSheafData.subschemeIsLocallyNoetherian X
        (LocallyOfFiniteType.isLocallyNoetherian p)
        (Scheme.IdealSheafData.vanishingIdeal T))
      (((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p).relativeDimensionFunction δ)
      inferInstance (k + 1))
    (@RationalEquivalence.boundaries
      (Scheme.IdealSheafData.vanishingIdeal (D.support ⊓ T)).subscheme
      (@Scheme.IdealSheafData.subschemeIsLocallyNoetherian X
        (LocallyOfFiniteType.isLocallyNoetherian p)
        (Scheme.IdealSheafData.vanishingIdeal (D.support ⊓ T)))
      (((Scheme.IdealSheafData.vanishingIdeal (D.support ⊓ T)).subschemeι ≫ p).relativeDimensionFunction δ)
      inferInstance k)
    (intersectionCycle p δ D T k) (intersectionCycle_mem_boundaries p δ D T k)

/-- Pseudo-divisor intersection on a Chow class is represented by the explicit cycle-level
intersection. -/
theorem intersection_chowClass {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X)
    (T : TopologicalSpace.Closeds X) (k : ℤ) (α : CycleGroup.onClosed p δ T (k + 1)) :
    intersection p δ D T k
        (@chowClass (Scheme.IdealSheafData.vanishingIdeal T).subscheme
          (@Scheme.IdealSheafData.subschemeIsLocallyNoetherian X
            (LocallyOfFiniteType.isLocallyNoetherian p)
            (Scheme.IdealSheafData.vanishingIdeal T))
          (((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p).relativeDimensionFunction δ)
          inferInstance (k + 1) α) =
      @chowClass (Scheme.IdealSheafData.vanishingIdeal (D.support ⊓ T)).subscheme
        (@Scheme.IdealSheafData.subschemeIsLocallyNoetherian X
          (LocallyOfFiniteType.isLocallyNoetherian p)
          (Scheme.IdealSheafData.vanishingIdeal (D.support ⊓ T)))
        (((Scheme.IdealSheafData.vanishingIdeal (D.support ⊓ T)).subschemeι ≫ p).relativeDimensionFunction δ)
        inferInstance k
        (intersectionCycle p δ D T k α) := by
  rfl

/-- Intersect an ambient Chow class presented with explicit closed support by a pseudo-divisor.
The resulting supported class has support `D.support ∩ α.support`. -/
noncomputable def intersectionSupported {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X) (k : ℤ)
    (α : ChowGroup.Supported p δ (k + 1)) : ChowGroup.Supported p δ k :=
  ChowGroup.Supported.ofClosed p δ (D.support ⊓ α.support) k
    (intersection p δ D α.support k α.class_)

/-- Supported pseudo-divisor intersection records the expected intersected support and the
supported Chow class produced by `intersection`. -/
theorem intersectionSupported_spec {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X) (k : ℤ)
    (α : ChowGroup.Supported p δ (k + 1)) :
    (intersectionSupported p δ D k α).support = D.support ⊓ α.support ∧
      (intersectionSupported p δ D k α).class_ =
        intersection p δ D α.support k α.class_ := by
  exact ⟨rfl, rfl⟩

/-- Proper pushforward identifies the ambient view of supported pseudo-divisor intersection
with the pushforward of its support-refined Chow class. -/
theorem intersectionSupported_toAmbient {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (D : PseudoDivisor X) (k : ℤ)
    (α : ChowGroup.Supported p δ (k + 1)) :
    (intersectionSupported p δ D k α).toAmbient =
      ChowGroup.onClosedPushforward p δ (D.support ⊓ α.support) k
        (intersection p δ D α.support k α.class_) := by
  rfl

/-- For the pseudo-divisor of a global section, supported intersection agrees after ambient
pushforward with the Gysin construction for that section. -/
theorem ofGlobalSection_intersection_pushforward {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (lineBundle : X.Modules)
    [Scheme.Modules.Invertible lineBundle] (section_ : lineBundle.sections)
    (T : TopologicalSpace.Closeds X) (k : ℤ)
    (α : CycleGroup.onClosed p δ T (k + 1)) :
    ChowGroup.onClosedPushforward p δ
        ((ofGlobalSection lineBundle section_).support ⊓ T) k
        (intersection p δ (ofGlobalSection lineBundle section_) T k
          (@chowClass (Scheme.IdealSheafData.vanishingIdeal T).subscheme
            (@Scheme.IdealSheafData.subschemeIsLocallyNoetherian X
              (LocallyOfFiniteType.isLocallyNoetherian p)
              (Scheme.IdealSheafData.vanishingIdeal T))
            (((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p).relativeDimensionFunction δ)
            inferInstance (k + 1) α)) =
      ChowGroup.map δ (Over.mk (Scheme.zeroSchemeι lineBundle section_ ≫ p)) (Over.mk p)
        (Over.homMk (Scheme.zeroSchemeι lineBundle section_)) k
        (Scheme.Modules.gysin p δ lineBundle section_ k
          (CycleGroup.onClosedPushforward p δ T (k + 1) α)) := sorry

end AlgebraicGeometry.Scheme.PseudoDivisor
