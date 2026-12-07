module

public import ReasLib.AlgebraicGeometry.ChowGroup.LocallyFiniteSum
public import ReasLib.AlgebraicGeometry.CycleGroup.Localization
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.MeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback

@[expose] public section

open CategoryTheory Function Set Topology
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace WeilDivisor

/-- The singleton cycles obtained from the coefficients of a divisor on a reduced point
closure form a locally finite family on the ambient scheme. -/
theorem pointClosureTermsLocallyFinite {X : Scheme.{u}} (x : X)
    (D : Div(Scheme.PointClosure.scheme x)) :
    LocallyFinite fun Z : PrimeDivisor (Scheme.PointClosure.scheme x) ↦
      (@Function.locallyFinsuppWithin.single X _ ℤ (Classical.decEq X) _
        ((Scheme.PointClosure.ι x).base Z.genericPoint) (D.coeff Z)).support := by
  classical
  let i := Scheme.PointClosure.ι x
  intro y
  by_cases hy : y ∈ Set.range i.base
  · obtain ⟨z, rfl⟩ := hy
    obtain ⟨U, hU, hfinite⟩ := D.locallyFinite_supportFamily z
    rw [i.isClosedEmbedding.isInducing.nhds_eq_comap] at hU
    obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
    refine ⟨V, hV, hfinite.subset ?_⟩
    rintro Z ⟨w, hw, hwV⟩
    change Function.locallyFinsuppWithin.single (i.base Z.genericPoint) (D.coeff Z) w ≠ 0 at hw
    have hcoeff : D.coeff Z ≠ 0 := by
      intro hzero
      apply hw
      simp only [Function.locallyFinsuppWithin.single_apply, hzero, ite_self]
    have hw_eq : w = i.base Z.genericPoint := by
      by_contra hne
      exact hw (by simp [Function.locallyFinsuppWithin.single_apply, hne])
    have hwV' : i.base Z.genericPoint ∈ V := by rwa [hw_eq] at hwV
    refine ⟨Z.genericPoint, ?_, hVU hwV'⟩
    simpa [WeilDivisor.supportFamily, hcoeff] using
      (Z.support.isIrreducible.isGenericPoint_genericPoint Z.support.isClosed).mem
  · refine ⟨(Set.range i.base)ᶜ,
      i.isClosedEmbedding.isClosed_range.isOpen_compl.mem_nhds hy, ?_⟩
    apply Set.finite_empty.subset
    rintro Z ⟨w, hw, hwV⟩
    change Function.locallyFinsuppWithin.single (i.base Z.genericPoint) (D.coeff Z) w ≠ 0 at hw
    have hw_eq : w = i.base Z.genericPoint := by
      by_contra hne
      exact hw (by simp [Function.locallyFinsuppWithin.single_apply, hne])
    exact hwV ⟨Z.genericPoint, hw_eq.symm⟩

open TopologicalSpace in
private theorem primeDivisor_immediate {Y : Scheme.{u}} [IsIntegral Y] (Z : PrimeDivisor Y) :
    IsImmediateSpecialization (genericPoint Y) Z.genericPoint := by
  let T : IrreducibleCloseds Y :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Y, isClosed_univ⟩
  have hz : IsGenericPoint Z.genericPoint (Z.support : Set Y) :=
    Z.support.isIrreducible.isGenericPoint_genericPoint Z.support.isClosed
  have hne : genericPoint Y ≠ Z.genericPoint := by
    intro he
    have hZT : Z.support = T := by
      apply IrreducibleCloseds.ext
      rw [← hz.def, ← he, genericPoint_closure]
      rfl
    have hmax : IsMax Z.support := by
      rw [hZT]
      exact fun _ _ ↦ Set.subset_univ _
    exact one_ne_zero (Z.coheight_eq_one.symm.trans (Order.coheight_eq_zero.mpr hmax))
  refine ⟨genericPoint_specializes _, hne, ?_⟩
  intro z hηz hzZ
  by_cases he : z = Z.genericPoint
  · exact Or.inr he
  · left
    let A : IrreducibleCloseds Y :=
      ⟨closure ({z} : Set Y), isIrreducible_singleton.closure, isClosed_closure⟩
    have hgz : IsGenericPoint z (A : Set Y) := isGenericPoint_closure
    have hZA : Z.support ≤ A := by
      change (Z.support : Set Y) ⊆ closure ({z} : Set Y)
      rw [← hz.def]
      exact hzZ.closure_subset
    have hZAne : Z.support ≠ A := by
      intro hs
      exact he (hgz.eq (hs ▸ hz))
    have hcA : Order.coheight A < 1 :=
      ((Order.coheight_eq_coe_iff (n := 1)).mp Z.coheight_eq_one).2.2 A
        (lt_of_le_of_ne hZA hZAne)
    have hc0 : Order.coheight A = 0 := by simpa using hcA
    have hmax : IsMax A := Order.coheight_eq_zero.mp hc0
    have hAT : A = T := le_antisymm (Set.subset_univ _) (hmax (Set.subset_univ _))
    have hzuniv : IsGenericPoint z (Set.univ : Set Y) := by
      have hAc : (A : Set Y) = Set.univ := congrArg (fun B : IrreducibleCloseds Y ↦ (B : Set Y)) hAT
      rw [hAc] at hgz
      exact hgz
    exact hzuniv.eq (genericPoint_spec Y)

/-- The pushed-forward cycle of a divisor on the reduced closure of a degree-`k + 1` point
is supported in degree `k`. -/
theorem pointClosureCycle_mem {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (k : ℤ) (x : X) (hx : d x = k + 1)
    (D : Div(Scheme.PointClosure.scheme x)) :
    AlgebraicCycle.locallyFiniteSum
      (fun Z : PrimeDivisor (Scheme.PointClosure.scheme x) ↦
        @Function.locallyFinsuppWithin.single X _ ℤ (Classical.decEq X) _
          ((Scheme.PointClosure.ι x).base Z.genericPoint) (D.coeff Z))
      (pointClosureTermsLocallyFinite x D) ∈
        AlgebraicCycle.dimensionSubgroup d k := by
  classical
  let Y := Scheme.PointClosure.scheme x
  let i := Scheme.PointClosure.ι x
  have hη : i.base (genericPoint Y) = x := by
    have hg := (genericPoint_spec Y).image i.continuous
    have hg' : IsGenericPoint (i.base (genericPoint Y)) (closure ({x} : Set X)) := by
      have hg' : IsGenericPoint (i.base (genericPoint Y)) (closure (Set.range i.base)) := by
        simpa only [Set.image_univ] using hg
      rw [show Set.range i.base = closure ({x} : Set X) from Scheme.PointClosure.range_ι x,
        closure_closure] at hg'
      exact hg'
    exact hg'.eq isGenericPoint_closure
  have hd : ∀ Z : PrimeDivisor Y, d (i.base Z.genericPoint) = k := by
    intro Z
    have h := primeDivisor_immediate Z
    have hi : IsImmediateSpecialization (i.base (genericPoint Y)) (i.base Z.genericPoint) := by
      refine ⟨h.specializes.map i.continuous,
        fun he ↦ h.ne (i.isClosedEmbedding.injective he), ?_⟩
      intro z hηz hzZ
      have hzrange : z ∈ Set.range i.base :=
        hηz.mem_closed i.isClosedEmbedding.isClosed_range (Set.mem_range_self _)
      obtain ⟨w, rfl⟩ := hzrange
      rcases h.eq_or_eq (i.isClosedEmbedding.isInducing.specializes_iff.mp hηz)
          (i.isClosedEmbedding.isInducing.specializes_iff.mp hzZ) with he | he
      · exact Or.inl (congrArg i.base he)
      · exact Or.inr (congrArg i.base he)
    have he := IsDimensionFunction.eq_add_one_of_immediateSpecialization (δ := d) hi
    rw [hη, hx] at he
    omega
  apply (AlgebraicCycle.mem_dimensionSubgroup d k _).mpr
  intro y hy
  by_contra hdy
  apply hy
  change (∑ᶠ Z : PrimeDivisor Y,
    Function.locallyFinsuppWithin.single (i.base Z.genericPoint) (D.coeff Z) y) = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro Z
  have hne : y ≠ i.base Z.genericPoint := by
    intro he
    apply hdy
    rw [he]
    exact hd Z
  simp [Function.locallyFinsuppWithin.single_apply, hne]

/-- The degree-`k` cycle on `X` obtained by pushing a divisor on the reduced closure of a
degree-`k + 1` point into `X`. -/
noncomputable def pointClosureCycle {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (k : ℤ) (x : X) (hx : d x = k + 1)
    (D : Div(Scheme.PointClosure.scheme x)) : CycleGroup X d k :=
  ⟨AlgebraicCycle.locallyFiniteSum
      (fun Z : PrimeDivisor (Scheme.PointClosure.scheme x) ↦
        @Function.locallyFinsuppWithin.single X _ ℤ (Classical.decEq X) _
          ((Scheme.PointClosure.ι x).base Z.genericPoint) (D.coeff Z))
      (pointClosureTermsLocallyFinite x D),
    pointClosureCycle_mem d k x hx D⟩

/-- The pushed-forward divisor cycle is supported on the closure of its source point. -/
theorem pointClosureCycle_support {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (k : ℤ) (x : X) (hx : d x = k + 1)
    (D : Div(Scheme.PointClosure.scheme x)) :
    (CycleGroup.toAlgebraicCycle d k (pointClosureCycle d k x hx D)).support ⊆
      (Scheme.PointClosure.closedSubset x : Set X) := by
  classical
  intro y hy
  by_contra h
  apply hy
  change (∑ᶠ Z : PrimeDivisor (Scheme.PointClosure.scheme x),
    (@Function.locallyFinsuppWithin.single X _ ℤ (Classical.decEq X) _
      ((Scheme.PointClosure.ι x).base Z.genericPoint) (D.coeff Z)) y) = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro Z
  have hne : y ≠ (Scheme.PointClosure.ι x).base Z.genericPoint := by
    intro he
    apply h
    change y ∈ closure ({x} : Set X)
    rw [he, ← Scheme.PointClosure.range_ι x]
    exact ⟨Z.genericPoint, rfl⟩
  simp [Function.locallyFinsuppWithin.single_apply, hne]

/-- A divisor cycle on the closure of a point outside an open restricts to zero. -/
theorem pointClosureCycle_openPullback_of_not_mem
    {S X : Scheme.{u}} [UniversallyCatenary S] (p : X ⟶ S)
    [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]
    (U : X.Opens) (k : ℤ) (x : X)
    (hx : p.relativeDimensionFunction δ x = k + 1)
    (D : Div(Scheme.PointClosure.scheme x)) (hxU : x ∉ U) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    letI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p)
    CycleGroup.Localization.openPullback p δ U k
      (pointClosureCycle (p.relativeDimensionFunction δ) k x hx D) = 0 := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p)
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro y
  change (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k
    (pointClosureCycle (p.relativeDimensionFunction δ) k x hx D)) (U.ι y) = 0
  by_contra hcoeff
  have hycl := pointClosureCycle_support (p.relativeDimensionFunction δ) k x hx D hcoeff
  change U.ι y ∈ closure ({x} : Set X) at hycl
  obtain ⟨z, hzU, hzx⟩ := (mem_closure_iff.mp hycl) U U.isOpen y.property
  have hz : z = x := hzx
  exact hxU (hz ▸ hzU)

/-- Pushing linearly equivalent divisors from a reduced point closure gives the same Chow
class on the ambient scheme. -/
theorem pointClosureCycle_chowClass_eq {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (k : ℤ) (x : X) (hx : d x = k + 1)
    (D E : Div(Scheme.PointClosure.scheme x))
    (hDE : weilDivisorClassGroupMk (Scheme.PointClosure.scheme x) D =
      weilDivisorClassGroupMk (Scheme.PointClosure.scheme x) E) :
    chowClass d k (pointClosureCycle d k x hx D) =
      chowClass d k (pointClosureCycle d k x hx E) := sorry

/-! The preceding comparison is the cycle-level form of independence of a meromorphic
section.  Keeping the section arguments explicit is useful to callers, since it prevents them
from having to manufacture a second Weil-divisor-class equality by hand. -/

/-- Point-closure cycles obtained from two nonzero meromorphic sections of the same invertible
module have the same Chow class.  The proof transports the prime-divisor coefficients through
the principal divisor supplied by `nonzeroMeromorphicSectionWeilDivisorClass_eq`; coefficients
outside the closure are zero by the definition of `pointClosureCycle`. -/
theorem pointClosureCycle_nonzeroMeromorphicSection_chowClass_eq
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (k : ℤ) (x : X)
    (hx : d x = k + 1)
    (L : (Scheme.PointClosure.scheme x).Modules)
    [Scheme.Modules.Invertible L]
    (s t : (Scheme.PointClosure.scheme x).toLocallyRingedSpace.meromorphicSections L)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    chowClass d k
        (pointClosureCycle d k x hx
          (Scheme.nonzeroMeromorphicSectionWeilDivisor (Scheme.PointClosure.scheme x) L s hs)) =
      chowClass d k
        (pointClosureCycle d k x hx
          (Scheme.nonzeroMeromorphicSectionWeilDivisor (Scheme.PointClosure.scheme x) L t ht)) := by
  apply pointClosureCycle_chowClass_eq d k x hx
  exact Scheme.nonzeroMeromorphicSectionWeilDivisorClass_eq
    (Scheme.PointClosure.scheme x) L s t hs ht

end WeilDivisor

namespace Scheme

/-- The concrete Weil divisor selected by the canonical regular meromorphic section of an
invertible module on an integral locally Noetherian scheme. -/
noncomputable def invertibleModuleWeilDivisor (X : Scheme.{u}) [IsLocallyNoetherian X]
    [IsIntegral X] (ℒ : X.Modules) [Modules.Invertible ℒ] : Div(X) :=
  nonzeroMeromorphicSectionWeilDivisor X ℒ
    (Modules.Invertible.regularMeromorphicSection ℒ)
    (Modules.Invertible.regularMeromorphicSection_ne_zero ℒ)

/-- The class of the concrete divisor selected for an invertible module is its canonical
invertible-module Weil divisor class. -/
theorem invertibleModuleWeilDivisor_class (X : Scheme.{u}) [IsLocallyNoetherian X]
    [IsIntegral X] (ℒ : X.Modules) [Modules.Invertible ℒ] :
    weilDivisorClassGroupMk X (invertibleModuleWeilDivisor X ℒ) =
      invertibleModuleWeilDivisorClass X ℒ := by
  rfl

namespace Modules

/-- The degree-`k` cycle contributed by a degree-`k + 1` point to intersection with the first
Chern class of an invertible module. -/
noncomputable def firstChernGeneratorCycle {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (ℒ : X.Modules) [Invertible ℒ]
    (k : ℤ) (x : X) (hx : d x = k + 1) : CycleGroup X d k :=
  WeilDivisor.pointClosureCycle d k x hx
    (Scheme.invertibleModuleWeilDivisor (Scheme.PointClosure.scheme x)
      ((pullback (Scheme.PointClosure.ι x)).obj ℒ))

/-- A first-Chern generator cycle is supported on the closure of its source point. -/
theorem firstChernGeneratorCycle_support {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (ℒ : X.Modules) [Invertible ℒ]
    (k : ℤ) (x : X) (hx : d x = k + 1) :
    (CycleGroup.toAlgebraicCycle d k
      (firstChernGeneratorCycle d ℒ k x hx)).support ⊆
        (Scheme.PointClosure.closedSubset x : Set X) := by
  exact WeilDivisor.pointClosureCycle_support d k x hx _

/-- The canonical first-Chern generator on a point closure is unchanged in Chow class when its
tautological divisor is represented by any other nonzero meromorphic section. -/
theorem firstChernGeneratorCycle_nonzeroMeromorphicSection_chowClass_eq
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (ℒ : X.Modules) [Invertible ℒ]
    (k : ℤ) (x : X) (hx : d x = k + 1)
    (s : (Scheme.PointClosure.scheme x).toLocallyRingedSpace.meromorphicSections
      ((pullback (Scheme.PointClosure.ι x)).obj ℒ))
    (hs : s ≠ 0) :
    chowClass d k (firstChernGeneratorCycle d ℒ k x hx) =
      chowClass d k
        (WeilDivisor.pointClosureCycle d k x hx
          (Scheme.nonzeroMeromorphicSectionWeilDivisor
            (Scheme.PointClosure.scheme x)
            ((pullback (Scheme.PointClosure.ι x)).obj ℒ) s hs)) := by
  unfold firstChernGeneratorCycle Scheme.invertibleModuleWeilDivisor
  exact WeilDivisor.pointClosureCycle_nonzeroMeromorphicSection_chowClass_eq
    d k x hx ((pullback (Scheme.PointClosure.ι x)).obj ℒ)
    (Modules.Invertible.regularMeromorphicSection
      ((pullback (Scheme.PointClosure.ι x)).obj ℒ)) s
    (Modules.Invertible.regularMeromorphicSection_ne_zero
      ((pullback (Scheme.PointClosure.ι x)).obj ℒ)) hs

/-- Restricting a first-Chern generator to an open containing its source point commutes
with taking its Chow class. The degree on the open is computed by the canonical inclusion.
The remaining proof must transport the point-closure open immersion, its prime-divisor
coefficients, and the principal-divisor rational equivalence. -/
theorem firstChernGeneratorCycle_openPullback_chowClass
    {S X : Scheme.{u}} [UniversallyCatenary S] (p : X ⟶ S)
    [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]
    (ℒ : X.Modules) [Invertible ℒ] (U : X.Opens) (k : ℤ) (x : X)
    (hx : p.relativeDimensionFunction δ x = k + 1) (hxU : x ∈ U) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    letI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p)
    chowClass ((U.ι ≫ p).relativeDimensionFunction δ) k
        (CycleGroup.Localization.openPullback p δ U k
          (firstChernGeneratorCycle (p.relativeDimensionFunction δ) ℒ k x hx)) =
      chowClass ((U.ι ≫ p).relativeDimensionFunction δ) k
        (firstChernGeneratorCycle ((U.ι ≫ p).relativeDimensionFunction δ)
          ((pullback U.ι).obj ℒ) k (⟨x, hxU⟩ : U.toScheme)
          ((CycleGroup.Localization.relativeDimensionFunction_openInclusion p δ U
            ⟨x, hxU⟩).symm.trans hx)) := by
  sorry

/-- Every nonzero meromorphic section on a point closure in the open represents the
open pullback of the ambient first-Chern generator. The ambient point is `U.ι x`. -/
theorem firstChernGeneratorCycle_openPullback_nonzeroMeromorphicSection_chowClass_eq_of_mem
    {S X : Scheme.{u}} [UniversallyCatenary S] (p : X ⟶ S)
    [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]
    (ℒ : X.Modules) [Invertible ℒ] (U : X.Opens) (k : ℤ) (x : U.toScheme)
    (hx : p.relativeDimensionFunction δ (U.ι x) = k + 1) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    letI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p)
    ∀ (s : (Scheme.PointClosure.scheme x).toLocallyRingedSpace.meromorphicSections
      ((pullback (Scheme.PointClosure.ι x)).obj ((pullback U.ι).obj ℒ))) (hs : s ≠ 0),
    chowClass ((U.ι ≫ p).relativeDimensionFunction δ) k
        (CycleGroup.Localization.openPullback p δ U k
          (firstChernGeneratorCycle (p.relativeDimensionFunction δ) ℒ k (U.ι x) hx)) =
      chowClass ((U.ι ≫ p).relativeDimensionFunction δ) k
        (WeilDivisor.pointClosureCycle ((U.ι ≫ p).relativeDimensionFunction δ) k x
          ((CycleGroup.Localization.relativeDimensionFunction_openInclusion p δ U x).symm.trans hx)
          (Scheme.nonzeroMeromorphicSectionWeilDivisor (Scheme.PointClosure.scheme x)
            ((pullback (Scheme.PointClosure.ι x)).obj ((pullback U.ι).obj ℒ)) s hs)) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p)
  dsimp only
  intro s hs
  exact (firstChernGeneratorCycle_openPullback_chowClass p δ ℒ U k (U.ι x) hx x.property).trans
    (firstChernGeneratorCycle_nonzeroMeromorphicSection_chowClass_eq
      ((U.ι ≫ p).relativeDimensionFunction δ) ((pullback U.ι).obj ℒ) k x _ s hs)

/-- A first-Chern generator based outside the open restricts to zero as a cycle. -/
theorem firstChernGeneratorCycle_openPullback_of_not_mem
    {S X : Scheme.{u}} [UniversallyCatenary S] (p : X ⟶ S)
    [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]
    (ℒ : X.Modules) [Invertible ℒ] (U : X.Opens) (k : ℤ) (x : X)
    (hx : p.relativeDimensionFunction δ x = k + 1) (hxU : x ∉ U) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    letI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p)
    CycleGroup.Localization.openPullback p δ U k
      (firstChernGeneratorCycle (p.relativeDimensionFunction δ) ℒ k x hx) = 0 := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p)
  exact WeilDivisor.pointClosureCycle_openPullback_of_not_mem p δ U k x hx _ hxU

/-- Compatibility wrapper allowing an independently named point of the open. -/
theorem firstChernGeneratorCycle_openPullback_nonzeroMeromorphicSection_chowClass_eq
    {S Y : Scheme.{u}} [UniversallyCatenary S] (p : Y ⟶ S)
    [LocallyOfFiniteType p] [IsLocallyNoetherian Y]
    (δ : S → ℤ) [IsDimensionFunction δ] (ℒ : Y.Modules) [Invertible ℒ]
    (V : Y.Opens) (k : ℤ) (x : Y) (hx : p.relativeDimensionFunction δ x = k + 1) :
    (∀ (hxV : x ∈ V) (xV : V.toScheme), V.ι xV = x →
      (hdeg : (V.ι ≫ p).relativeDimensionFunction δ xV = k + 1) →
      ∀ (s : (Scheme.PointClosure.scheme xV).toLocallyRingedSpace.meromorphicSections
        ((pullback (Scheme.PointClosure.ι xV)).obj ((pullback V.ι).obj ℒ))),
        ∀ hs : s ≠ 0,
      chowClass ((V.ι ≫ p).relativeDimensionFunction δ) k
          (WeilDivisor.pointClosureCycle
            ((V.ι ≫ p).relativeDimensionFunction δ) k xV hdeg
            (Scheme.nonzeroMeromorphicSectionWeilDivisor
              (Scheme.PointClosure.scheme xV)
              ((pullback (Scheme.PointClosure.ι xV)).obj ((pullback V.ι).obj ℒ)) s hs)) =
        chowClass ((V.ι ≫ p).relativeDimensionFunction δ) k
          (CycleGroup.Localization.openPullback p δ V k
            (firstChernGeneratorCycle (p.relativeDimensionFunction δ) ℒ k x hx))) ∧
    (x ∉ V →
      CycleGroup.Localization.openPullback p δ V k
        (firstChernGeneratorCycle (p.relativeDimensionFunction δ) ℒ k x hx) = 0) := by
  constructor
  · intro hxV xV hpoint hdeg s hs
    subst x
    exact (firstChernGeneratorCycle_openPullback_nonzeroMeromorphicSection_chowClass_eq_of_mem
      p δ ℒ V k xV hx s hs).symm
  · intro hxV
    exact firstChernGeneratorCycle_openPullback_of_not_mem p δ ℒ V k x hx hxV

/-- The first-Chern generator terms selected by a degree-`k + 1` cycle form a locally finite
family of degree-`k` cycles. -/
theorem firstChernGeneratorTermsLocallyFinite {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (ℒ : X.Modules) [Invertible ℒ]
    (k : ℤ) (α : CycleGroup X d (k + 1)) :
    LocallyFinite fun x : X ↦
      (CycleGroup.toAlgebraicCycle d k
        (if hx : d x = k + 1 then
          (CycleGroup.toAlgebraicCycle d (k + 1) α x) •
            firstChernGeneratorCycle d ℒ k x hx
        else 0)).support := by
  classical
  intro y
  obtain ⟨U, hU, hfinite⟩ := α.1.locallyFiniteSupport y
  obtain ⟨V, hVU, hV, hyV⟩ := mem_nhds_iff.mp hU
  refine ⟨V, hV.mem_nhds hyV, hfinite.subset ?_⟩
  rintro x ⟨z, hz, hzV⟩
  change CycleGroup.toAlgebraicCycle d k
    (if hx : d x = k + 1 then
      (CycleGroup.toAlgebraicCycle d (k + 1) α x) •
        firstChernGeneratorCycle d ℒ k x hx else 0) z ≠ 0 at hz
  by_cases hx : d x = k + 1
  · simp only [dif_pos hx] at hz
    have ha : α.1 x ≠ 0 := by
      intro he
      apply hz
      change α.1 x •
        (CycleGroup.toAlgebraicCycle d k (firstChernGeneratorCycle d ℒ k x hx)) z = 0
      rw [he, zero_smul]
    have hzgen : z ∈
        (CycleGroup.toAlgebraicCycle d k (firstChernGeneratorCycle d ℒ k x hx)).support := by
      intro he
      apply hz
      change α.1 x •
        (CycleGroup.toAlgebraicCycle d k (firstChernGeneratorCycle d ℒ k x hx)) z = 0
      rw [he, smul_zero]
    have hzcl : z ∈ closure ({x} : Set X) :=
      firstChernGeneratorCycle_support d ℒ k x hx hzgen
    obtain ⟨w, hwV, hwx⟩ := (mem_closure_iff.mp hzcl) V hV hzV
    have hw : w = x := hwx
    exact ⟨hVU (hw ▸ hwV), ha⟩
  · simp [hx] at hz

/-- The cycle representative obtained by extending first-Chern intersection from integral
point closures to an arbitrary degree-`k + 1` cycle. -/
noncomputable def firstChernCycle {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (ℒ : X.Modules) [Invertible ℒ]
    (k : ℤ) (α : CycleGroup X d (k + 1)) : CycleGroup X d k :=
  CycleGroup.locallyFiniteSum d k
    (fun x : X ↦
      if hx : d x = k + 1 then
        (CycleGroup.toAlgebraicCycle d (k + 1) α x) •
          firstChernGeneratorCycle d ℒ k x hx
      else 0)
    (firstChernGeneratorTermsLocallyFinite d ℒ k α)

/-- The Chow class of the first-Chern cycle representative vanishes on the zero cycle. -/
theorem firstChernCycleClass_zero {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (ℒ : X.Modules) [Invertible ℒ] (k : ℤ) :
    chowClass d k (firstChernCycle d ℒ k 0) = 0 := by
  have hz : firstChernCycle d ℒ k 0 = 0 := by
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro y
    change (∑ᶠ x : X, CycleGroup.toAlgebraicCycle d k
      (if hx : d x = k + 1 then
        (CycleGroup.toAlgebraicCycle d (k + 1) 0 x) •
          firstChernGeneratorCycle d ℒ k x hx else 0) y) = 0
    apply finsum_eq_zero_of_forall_eq_zero
    intro x
    split_ifs <;> simp
  rw [hz, map_zero]

/-- Taking the Chow class of the first-Chern cycle representative preserves addition. -/
theorem firstChernCycleClass_add {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (ℒ : X.Modules) [Invertible ℒ]
    (k : ℤ) (α β : CycleGroup X d (k + 1)) :
    chowClass d k (firstChernCycle d ℒ k (α + β)) =
      chowClass d k (firstChernCycle d ℒ k α) +
        chowClass d k (firstChernCycle d ℒ k β) := by
  have hadd : firstChernCycle d ℒ k (α + β) =
      firstChernCycle d ℒ k α + firstChernCycle d ℒ k β := by
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro y
    let term := fun (γ : CycleGroup X d (k + 1)) (x : X) ↦
      CycleGroup.toAlgebraicCycle d k
        (if hx : d x = k + 1 then
          (CycleGroup.toAlgebraicCycle d (k + 1) γ x) •
            firstChernGeneratorCycle d ℒ k x hx else 0) y
    change (∑ᶠ x, term (α + β) x) = (∑ᶠ x, term α x) + ∑ᶠ x, term β x
    have ht : ∀ x, term (α + β) x = term α x + term β x := by
      intro x
      dsimp [term]
      split_ifs <;> simp [add_smul]
    simp_rw [ht]
    exact finsum_add_distrib
      ((firstChernGeneratorTermsLocallyFinite d ℒ k α).point_finite y)
      ((firstChernGeneratorTermsLocallyFinite d ℒ k β).point_finite y)
  rw [hadd, map_add]

/-- Intersection with the first Chern class of an invertible module, as an additive map from
degree-`k + 1` cycles to degree-`k` Chow classes. -/
noncomputable def firstChernClassCapOfDimension {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (ℒ : X.Modules) [Invertible ℒ] (k : ℤ) :
    CycleGroup X d (k + 1) →+ ChowGroup X d k where
  toFun := fun α ↦ chowClass d k (firstChernCycle d ℒ k α)
  map_zero' := firstChernCycleClass_zero d ℒ k
  map_add' := firstChernCycleClass_add d ℒ k

/-- Intersection with the first Chern class, using the relative dimension function induced
from a universally catenary base. -/
noncomputable def firstChernClassCap {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (ℒ : X.Modules) [Invertible ℒ] (k : ℤ) :
    CycleGroup X (p.relativeDimensionFunction δ) (k + 1) →+
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance k :=
  @firstChernClassCapOfDimension X (LocallyOfFiniteType.isLocallyNoetherian p)
    (p.relativeDimensionFunction δ) inferInstance ℒ inferInstance k

/-- The relative first-Chern cap map is computed by the explicit locally finite cycle
construction before passage to the Chow quotient. -/
theorem firstChernClassCap_apply {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (ℒ : X.Modules) [Invertible ℒ]
    (k : ℤ) (α : CycleGroup X (p.relativeDimensionFunction δ) (k + 1)) :
    firstChernClassCap p δ ℒ k α =
      @chowClass X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance k
        (@firstChernCycle X (LocallyOfFiniteType.isLocallyNoetherian p)
          (p.relativeDimensionFunction δ) inferInstance ℒ inferInstance k α) := by
  rfl

/-- First-Chern intersection is additive with respect to tensor products of invertible
modules. -/
theorem firstChernClassCap_tensor {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (ℒ 𝒩 : X.Modules) [Invertible ℒ] [Invertible 𝒩]
    (α : CycleGroup X (p.relativeDimensionFunction δ) (k + 1)) :
    firstChernClassCap p δ ℒ k α + firstChernClassCap p δ 𝒩 k α =
      firstChernClassCap p δ (ℒ ⊗ 𝒩) k α := sorry

/-- First-Chern intersection with the tensor unit is zero. -/
theorem firstChernClassCap_tensorUnit {S X : Scheme.{u}} (p : X ⟶ S)
    [UniversallyCatenary S] [LocallyOfFiniteType p]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (α : CycleGroup X (p.relativeDimensionFunction δ) (k + 1)) :
    firstChernClassCap p δ (𝟙_ X.Modules) k α = 0 := sorry

end Modules

end Scheme

end AlgebraicGeometry
