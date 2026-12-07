module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Duality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Ext
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologicalDimension
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure
import Lean.Elab.Tactic.Omega
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Characterization
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.FlatRepresentative
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Flat
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.TorAmplitude
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DerivedExt

open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- A finite affine open cover, extracted from the standard affine basis by
compactness. Its cardinality is available before a coefficient sheaf is chosen. -/
theorem exists_finite_affineOpen_cover (X : Scheme.{u}) [CompactSpace X] :
    ∃ s : Finset X.affineOpens,
      (Set.univ : Set X) ⊆ ⋃ V ∈ s, (V.1 : Set X) := by
  classical
  apply isCompact_univ.elim_finite_subcover (fun V : X.affineOpens => (V.1 : Set X))
    (fun V => V.1.isOpen)
  intro x _
  have hx : x ∈ (⨆ V : X.affineOpens, V.1 : X.Opens) := by
    rw [iSup_affineOpens_eq_top]
    trivial
  obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact Set.mem_iUnion.mpr ⟨V, hV⟩

/-- The lower bound of supplied local strictly perfect models and a finite affine
cover give an explicit uniform high-Ext bound. Separation makes the finite
intersections affine. The coefficient sheaf may vary with the cutoff.
This statement asserts vanishing at a given integer, not existence of an integer. -/
theorem hom_shiftedSingle_subsingleton_of_strictlyPerfectLowerBound
    {X : Scheme.{u}} [Scheme.IsSeparated X]
    (K : CochainComplex X.Modules ℤ) (a : ℤ)
    (hK : ∀ x : X, ∃ V : X.Opens,
      x ∈ V ∧ RingedSpace.ModuleDerived.strictlyPerfectLowerBoundOn K V a)
    (s : Finset X.affineOpens)
    (hs : (Set.univ : Set X) ⊆ ⋃ V ∈ s, (V.1 : Set X))
    (F : X.Modules) [F.IsQuasicoherent] (n : ℤ) (hn : (s.card : ℤ) - a < n) :
    Subsingleton (DerivedCategory.Q.obj K ⟶
      ((DerivedCategory.singleFunctor X.Modules 0).obj F)⟦n⟧) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- A fixed Tor interval descends from neighborhoods through the canonical derived
restriction/stalk comparison. Open-immersion stalk maps are faithfully flat because
those specified ring maps are isomorphisms. -/
private theorem hasTorAmplitudeIn_of_localRestrictions
    {X : RingedSpace.{u}}
    [DerivedCategory.DerivedTensor.Right.Has (C := X.Modules)]
    [∀ U : TopologicalSpace.Opens X, DerivedCategory.DerivedTensor.Right.Has
      (C := RingedSpace.Modules (X.restrict U.isOpenEmbedding))]
    (E : RingedSpace.ModuleDerived X) (a b : ℤ)
    (h : ∀ x : X, ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ RingedSpace.HasTorAmplitudeIn
      ((RingedSpace.moduleRestrictionToOpenDerived X U).obj E) a b) :
    RingedSpace.HasTorAmplitudeIn E a b := by
  apply (RingedSpace.ModuleDerived.Stalk.hasTorAmplitudeIn_iff E a b).2
  intro x
  obtain ⟨U, hx, hU⟩ := h x
  let y : X.restrict U.isOpenEmbedding := ⟨x, hx⟩
  let p := X.ofRestrict U.isOpenEmbedding
  letI := RingedSpace.OpenSubspace.Restriction.derivedPullbackComparison_isIso X U
  let e := (asIso (RingedSpace.OpenSubspace.Restriction.derivedPullbackComparison X U)).app E
  have hlocal := (RingedSpace.ModuleDerived.Stalk.hasTorAmplitudeIn_iff
    (X := X.restrict U.isOpenEmbedding)
    ((RingedSpace.moduleRestrictionToOpenDerived X U).obj E) a b).1 hU y
  have hp : DerivedCategory.DerivedTensor.HasTorAmplitudeIn
      ((RingedSpace.ModuleDerived.Stalk.functor y).obj
        ((RingedSpace.modulePullbackDerived p).obj E)) a b :=
    DerivedCategory.DerivedTensor.HasTorAmplitudeIn.ofIso hlocal
      ((RingedSpace.ModuleDerived.Stalk.functor y).mapIso e)
  have hbase : DerivedCategory.HasTorAmplitudeIn ((X.restrict U.isOpenEmbedding).presheaf.stalk y)
      ((ModuleCat.derivedExtensionOfScalars (p.hom.stalkMap y).hom).obj
        (RingedSpace.ModuleDerived.Stalk.obj E x)) a b :=
    DerivedCategory.DerivedTensor.HasTorAmplitudeIn.ofIso hp
      ((RingedSpace.modulePullbackDerived.Stalk.iso p y).app E).symm
  exact DerivedCategory.HasTorAmplitudeIn.of_faithfullyFlat
    (p.hom.stalkMap y).hom
    (RingHom.FaithfullyFlat.of_bijective (ConcreteCategory.bijective_of_isIso (p.hom.stalkMap y)))
    (RingedSpace.ModuleDerived.Stalk.obj E x) a b hbase

/-- A supplied bounded finite locally free representative gives a Tor interval for
the fixed tensor, via the existing bounded-flat-representative criterion. -/
private theorem hasTorAmplitudeIn_of_finiteLocallyFreeModel {X : RingedSpace.{u}}
    (P : CochainComplex X.Modules ℤ)
    (hP : SheafOfModules.CochainComplex.IsBoundedFiniteLocallyFree P)
    (a b : ℤ) (ha : P.IsStrictlyGE a) (hb : P.IsStrictlyLE b)
    [DerivedCategory.DerivedTensor.Right.Has (C := X.Modules)] :
    RingedSpace.HasTorAmplitudeIn (DerivedCategory.Q.obj P) a b := by
  apply RingedSpace.ModuleDerived.HasFlatRepresentativeIn.hasTorAmplitudeIn
  refine ⟨P, Iso.refl _, ha, hb, ?_⟩
  intro i
  letI := hP.2 i
  letI : (P.X i).IsFlat := SheafOfModules.IsLocallyFree.isFlat (P.X i)
  exact SheafOfModules.IsFlat.ringedSite (P.X i)

/-- Quasi-compactness globalizes the local finite Tor-amplitude of the actual perfect
dual. No Noetherian hypothesis is needed. -/
theorem exists_actualPerfectDual_torAmplitude {X : Scheme.{u}} [CompactSpace X]
    {K : RingedSpace.ModuleDerived X.toRingedSpace}
    (hK : RingedSpace.ModuleDerived.IsPerfect K) :
    ∃ a b : ℤ, a ≤ b ∧ RingedSpace.HasTorAmplitudeIn
      (RingedSpace.ModuleDerived.actualPerfectDual K) a b := by
  classical
  let E := RingedSpace.ModuleDerived.actualPerfectDual K
  letI : ∀ U : TopologicalSpace.Opens X.toRingedSpace, DerivedCategory.DerivedTensor.Right.Has
      (C := RingedSpace.Modules (X.toRingedSpace.restrict U.isOpenEmbedding)) :=
    fun U => Scheme.Modules.hasDerivedTensorRight (X.restrict U.isOpenEmbedding)
  have hE : RingedSpace.ModuleDerived.IsPerfect E := hK.actualPerfectDual_isPerfect
  have hmodels := (RingedSpace.ModuleDerived.LocalModel.isPerfect_iff_finiteLocallyFree
    E (fun x => inferInstance)).1 hE
  obtain ⟨I, U, hcover, hmodels⟩ := hmodels
  obtain ⟨s, hs⟩ := hcover.exists_finite_of_compactSpace
  have hlocal : ∀ i : s, ∃ a b : ℤ, RingedSpace.HasTorAmplitudeIn
      ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (U i)).obj E) a b := by
    intro i
    obtain ⟨P, e, hP⟩ := hmodels i
    obtain ⟨a, ha⟩ := hP.1.1
    obtain ⟨b, hb⟩ := hP.1.2
    exact ⟨a, b, DerivedCategory.DerivedTensor.HasTorAmplitudeIn.ofIso
      (hasTorAmplitudeIn_of_finiteLocallyFreeModel P hP a b ha hb) e.symm⟩
  choose lower upper hTor using hlocal
  let lows := Finset.univ.image lower ∪ {0}
  let highs := Finset.univ.image upper ∪ {0}
  have hlows : lows.Nonempty := ⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  have hhighs : highs.Nonempty := ⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  refine ⟨lows.min' hlows, highs.max' hhighs, ?_, ?_⟩
  · exact le_trans (Finset.min'_le _ _ (Finset.mem_union_right _
      (Finset.mem_singleton_self 0)))
      (Finset.le_max' _ _ (Finset.mem_union_right _ (Finset.mem_singleton_self 0)))
  · apply hasTorAmplitudeIn_of_localRestrictions E
    intro x
    obtain ⟨i, hx⟩ := hs.exists_mem x
    refine ⟨U i, hx, DerivedCategory.DerivedTensor.HasTorAmplitudeIn.mono (hTor i) ?_ ?_⟩
    · exact Finset.min'_le _ _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    · exact Finset.le_max' _ _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))

/-- Tensoring a quasicoherent-cohomology complex with the actual perfect dual retains
quasicoherent cohomology. This concerns the canonical K-flat monoidal tensor. -/
theorem actualPerfectDual_tensor_cohomologyIn {X : Scheme.{u}}
    {K : RingedSpace.ModuleDerived X.toRingedSpace}
    (hK : RingedSpace.ModuleDerived.IsPerfect K)
    (L : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
    DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)
      (L.obj ⊗ RingedSpace.ModuleDerived.actualPerfectDual K) := by
  let D : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
    ⟨RingedSpace.ModuleDerived.actualPerfectDual K,
      ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty
        hK.actualPerfectDual_isPerfect.isPseudoCoherent⟩
  exact (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).prop_of_iso
      (tensorObjIsoTensor L D) (tensorObj L D).property

/-- For a perfect derived module on a quasi-compact quasi-separated scheme, there is a
finite interval of cohomology degrees whose vanishing detects vanishing of morphisms from
that module to any derived module with quasicoherent cohomology. -/
theorem exists_homologyWindow_of_isPerfect {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X]
    {K : RingedSpace.ModuleDerived X.toRingedSpace}
    (hK : RingedSpace.ModuleDerived.IsPerfect K) :
    ∃ a b : ℤ, a ≤ b ∧
      ∀ L : DerivedCategory.CohomologyIn
          (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace),
        (∀ i ∈ Set.Icc a b,
          IsZero ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules i).obj
            ((DerivedCategory.cohomologyIn
              (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι.obj L))) →
          Subsingleton
            (K ⟶ (DerivedCategory.cohomologyIn
              (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι.obj L) := by
  obtain ⟨a, b, hab, hTor⟩ := exists_actualPerfectDual_torAmplitude hK
  obtain ⟨N, hN⟩ := exists_globalH0_detection_bound (X := X)
  refine ⟨-b - (N : ℤ), -a, by omega, ?_⟩
  intro L hL
  let T : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
    ⟨L.obj ⊗ RingedSpace.ModuleDerived.actualPerfectDual K,
      actualPerfectDual_tensor_cohomologyIn hK L⟩
  have hT : IsZero (RingedSpace.moduleOpenHypercohomology
      X.toRingedSpace ⊤ T.obj 0) := by
    apply hN T
    rintro j ⟨hj₁, hj₂⟩
    apply RingedSpace.HasTorAmplitudeIn.tensor_homology_isZero_of_window hTor
    rintro q ⟨hq₁, hq₂⟩
    exact hL q ⟨by omega, by omega⟩
  letI := AddCommGrpCat.subsingleton_of_isZero hT
  let e := RingedSpace.ModuleDerived.IsPerfect.actualPerfectGlobalH0Equiv hK L.obj
  exact ⟨fun f g ↦ e.symm.injective (Subsingleton.elim _ _)⟩


/-- A single bound works for every quasicoherent coefficient sheaf. It is chosen
from the perfect object's homology window before the sheaf is supplied. -/
theorem exists_uniform_highShift_vanishing_of_isPerfect {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X]
    {K : RingedSpace.ModuleDerived X.toRingedSpace}
    (hK : RingedSpace.ModuleDerived.IsPerfect K) :
    ∃ n₀ : ℤ, ∀ (F : X.toRingedSpace.Modules), F.IsQuasicoherent →
      ∀ n : ℤ, n₀ ≤ n →
        Subsingleton (K ⟶ ((DerivedCategory.singleFunctor X.toRingedSpace.Modules 0).obj F)⟦n⟧) := by
  obtain ⟨a, b, hab, hWindow⟩ := exists_homologyWindow_of_isPerfect hK
  refine ⟨1 - a, ?_⟩
  intro F hF n hn
  letI := hF
  let S := (DerivedCategory.singleFunctor X.toRingedSpace.Modules 0).obj F
  have hS : DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) S := by
    intro i
    by_cases hi : i = 0
    · subst i
      exact (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace).prop_of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.toRingedSpace.Modules 0).app F).symm
        (show RingedSpace.quasiCoherentModuleProperty X.toRingedSpace F from hF)
    · apply (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace).prop_of_isZero
      rcases lt_or_gt_of_ne hi with hi | hi
      · exact DerivedCategory.isZero_of_isGE S 0 i hi
      · exact DerivedCategory.isZero_of_isLE S 0 i hi
  let L : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
    ⟨S⟦n⟧, (DerivedCategory.CohomologyIn.shift_iff _ S n).2 hS⟩
  apply hWindow L
  rintro i ⟨hai, hib⟩
  exact (DerivedCategory.isZero_of_isLE S 0 (n + i) (by omega)).of_iso
    (((DerivedCategory.homologyFunctor X.toRingedSpace.Modules 0).shiftIso n i (n + i) rfl).app S)

/-- Derived Ext from a perfect derived module on a quasi-compact quasi-separated scheme to a
bounded derived module with quasicoherent cohomology vanishes outside a finite interval. -/
theorem exists_extSupportInterval_of_isPerfect {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X]
    {K : RingedSpace.ModuleDerived X.toRingedSpace}
    (hK : RingedSpace.ModuleDerived.IsPerfect K)
    (L : DerivedCategory.Bounded.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
    ∃ c d : ℤ, c ≤ d ∧
      ∀ n : ℤ, n ∉ Set.Icc c d →
        Subsingleton (Ext⁽n⁾(K, DerivedCategory.Bounded.ι.obj L.obj)) := by
  obtain ⟨a, b, hab, hWindow⟩ := exists_homologyWindow_of_isPerfect hK
  let M := DerivedCategory.Bounded.ι.obj L.obj
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := (DerivedCategory.bounded_iff M).mp L.obj.property
  refine ⟨min (c - b) (d - a), max (c - b) (d - a), min_le_max, ?_⟩
  intro n hn
  have hn' : n < c - b ∨ d - a < n := by
    by_cases hnc : n < c - b
    · exact Or.inl hnc
    · right
      by_contra hdn
      apply hn
      exact ⟨le_trans (min_le_left _ _) (by omega),
        le_trans (by omega) (le_max_right _ _)⟩
  let Ln : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
    ⟨M⟦n⟧, (DerivedCategory.CohomologyIn.shift_iff _ M n).mpr L.property⟩
  apply hWindow Ln
  rintro i ⟨hai, hib⟩
  have hz : IsZero ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules
      (n + i)).obj M) := by
    rcases hn' with hnc | hdn
    · exact hc (n + i) (by omega)
    · exact hd (n + i) (by omega)
  exact hz.of_iso (((DerivedCategory.homologyFunctor X.toRingedSpace.Modules 0).shiftIso
    n i (n + i) rfl).app M)

end AlgebraicGeometry.Scheme.DerivedQCoh
