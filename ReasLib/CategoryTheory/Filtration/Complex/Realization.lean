module

public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Realizations of Filtered Spectral Sequences

This file owns the common concrete data of a bounded convergent cohomological spectral sequence
associated to a filtered complex. Derived-functor and double-complex applications add their page
and abutment identifications in their own modules.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A chosen bounded, convergent cohomological spectral sequence associated to a filtered
complex. The page formulas and abutment comparisons belong to specialized extensions. -/
@[stacks 012C "filtered spectral-sequence realization"]
structure Realization where
  /-- The filtered complex underlying the realization. -/
  filtered : FilteredComplex C
  /-- The cohomological spectral sequence associated to `filtered`. -/
  sequence : CohomologicalSpectralSequence C 0
  /-- Concrete association data between `filtered` and `sequence`. -/
  association : FilteredComplex.Association filtered sequence
  /-- The spectral sequence is bounded. -/
  bounded : sequence.IsBounded
  /-- The induced filtrations on the cohomology of `filtered` are finite. -/
  finite : FilteredComplex.Cohomology.Filtration.IsFinite filtered
  /-- The spectral sequence converges to the cohomology of `filtered`. -/
  converges : FilteredComplex.Cohomology.Convergence.Converges filtered sequence

/-- A chosen realization supplies the canonical existential association predicate. -/
@[stacks 012C "filtered spectral-sequence association"]
theorem Realization.isAssociated (S : Realization (C := C)) :
    FilteredComplex.IsAssociated S.filtered S.sequence := ⟨S.association⟩

namespace Realization

open FilteredComplex.Cohomology.Convergence

/-- Weak convergence proves that the intrinsic boundaries have the required least-upper-bound
property. Existential representatives are eliminated only in this proposition. -/
theorem intrinsicBoundary_isLUB (S : Realization (C := C)) (n p : ℤ) :
    IsLUB (Set.range fun r : ℕ ↦ Page.Representative.boundary S.filtered r n p)
      (Cohomology.Representative.boundary S.filtered n p) := by
  obtain ⟨R, hR⟩ := S.converges.abuts.isWeak
  rw [← hR.boundary_eq n p]
  exact (R.boundary n).boundary_isLUB p

/-- Weak convergence proves that the intrinsic cycles have the required greatest-lower-bound
property. No representative object is selected from convergence. -/
theorem intrinsicCycle_isGLB (S : Realization (C := C)) (n p : ℤ) :
    IsGLB (Set.range fun r : ℕ ↦ Page.Representative.cycle S.filtered r n p)
      (Cohomology.Representative.cycle S.filtered n p) := by
  obtain ⟨R, hR⟩ := S.converges.abuts.isWeak
  rw [hR.cycle_eq n p]
  exact (R.cycle n).cycle_isGLB p

set_option backward.isDefEq.respectTransparency false in
/-- The actual image and kernel representatives supply a fixed package for every realization.
Only the universal-property proofs use convergence; all subobject data are intrinsic to the
given filtered complex. -/
abbrev limitRepresentatives (S : Realization (C := C)) : LimitRepresentatives S.filtered where
  boundary n :=
    { boundary := (S.filtered.d (n - 1) n).imageRepresentative
      cycle := (S.filtered.d (n - 1) n).kernelRepresentative
      boundary_isLUB := S.intrinsicBoundary_isLUB n
      cycle_isGLB := by
        intro p
        have h := S.intrinsicCycle_isGLB (n - 1) p
        dsimp only [Page.Representative.cycle, Cohomology.Representative.cycle] at h
        rw [sub_add_cancel] at h
        exact h }
  cycle n :=
    { boundary := (S.filtered.d n (n + 1)).imageRepresentative
      cycle := (S.filtered.d n (n + 1)).kernelRepresentative
      boundary_isLUB := by
        intro p
        have h := S.intrinsicBoundary_isLUB (n + 1) p
        dsimp only [Page.Representative.boundary, Cohomology.Representative.boundary] at h
        rw [add_sub_cancel_right] at h
        exact h
      cycle_isGLB := S.intrinsicCycle_isGLB n }

/-- The intrinsic package satisfies weak convergence by its literal image and kernel formulas. -/
theorem limitRepresentatives_isWeak (S : Realization (C := C)) :
    IsWeakAlong S.filtered S.sequence S.limitRepresentatives :=
  ⟨⟨S.association⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Explicit limit stages of the positive pages of this realization. -/
abbrev LimitStages (S : Realization (C := C)) :=
  CategoryTheory.SpectralSequence.LimitStages
    (CohomologicalSpectralSequence.Page.One.ofZero S.sequence)

/-- The specified representative descent from actual graded cohomology to the infinity page. -/
def gradedToInfinityIso (S : Realization (C := C)) (L : S.LimitStages) (n p : ℤ) :
    (S.filtered.inducedCohomologyFiltration n).gradedPiece p ≅ L.infinityPage (p, n - p) :=
  StableQuotient.toInfinityPageIso S.association S.limitRepresentatives_isWeak L n p

@[reassoc]
theorem cyclesToGraded_gradedToInfinityIso (S : Realization (C := C))
    (L : S.LimitStages) (n p : ℤ) :
    StableQuotient.cyclesToGraded S.filtered n p ≫ (S.gradedToInfinityIso L n p).hom =
      StableQuotient.stageCyclesToStrict S.filtered n p ≫
        Subobject.ofLE _ _ (StableQuotient.strictCycles_le_limit S.limitRepresentatives n p) ≫
        StableQuotient.limitCycleClass S.association S.limitRepresentatives L n p ≫
        HomologyPageTower.LimitStages.InfinityPage.π (L (p, n - p)) :=
  StableQuotient.cyclesToGraded_toInfinityPageIso
    S.association S.limitRepresentatives_isWeak L n p

/-- The same descent to a specified stable finite page, using its actual representatives. -/
def gradedToStablePageIso (S : Realization (C := C)) (r : ℕ) (p q : ℤ)
    (hB : Cohomology.Representative.boundary S.filtered (p + q) p =
      Page.Representative.boundary S.filtered r (p + q) p)
    (hZ : Cohomology.Representative.cycle S.filtered (p + q) p =
      Page.Representative.cycle S.filtered r (p + q) p) :
    (S.filtered.inducedCohomologyFiltration (p + q)).gradedPiece p ≅
      (S.sequence.page r).X (p, q) :=
  StableQuotient.toPageIso S.association S.limitRepresentatives_isWeak r p q hB hZ

/-- The successor-page comparison uses the structure map of the given sequence, on the same
strict cycle representatives as the comparison with graded cohomology. -/
theorem gradedToStablePageIso_successor (S : Realization (C := C)) (r : ℕ) (p q : ℤ)
    (hB : Cohomology.Representative.boundary S.filtered (p + q) p =
      Page.Representative.boundary S.filtered (r + 1) (p + q) p)
    (hZ : Cohomology.Representative.cycle S.filtered (p + q) p =
      Page.Representative.cycle S.filtered (r + 1) (p + q) p) :
    StableQuotient.cyclesToGraded S.filtered (p + q) p ≫
        (S.gradedToStablePageIso (r + 1) p q hB hZ).hom =
      StableQuotient.stageCyclesToStrict S.filtered (p + q) p ≫
        Subobject.ofLE _ _ (StableQuotient.strictCycles_le_page S.filtered (r + 1) (p + q) p) ≫
        S.association.toPresentation.successorCycleToHomology r p q ≫
        (S.sequence.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, q)).hom :=
  StableQuotient.toPage_successor S.association S.limitRepresentatives_isWeak r p q hB hZ

/-- The finite-page to infinity-page comparison obtained from the same ambient quotient and
the same association. Its data use only explicit quotient isomorphisms. -/
def stableToInfinityIso (S : Realization (C := C)) (L : S.LimitStages) (r : ℕ) (p q : ℤ)
    (hB : Cohomology.Representative.boundary S.filtered (p + q) p =
      Page.Representative.boundary S.filtered r (p + q) p)
    (hZ : Cohomology.Representative.cycle S.filtered (p + q) p =
      Page.Representative.cycle S.filtered r (p + q) p) :
    (S.sequence.page r).X (p, q) ≅ L.infinityPage (p, (p + q) - p) :=
  S.association.toPresentation.entryIso r p q ≪≫
    (StableQuotient.pageQuotientIso S.limitRepresentatives r (p + q) p hB hZ).symm ≪≫
    StableQuotient.limitPageIso S.association S.limitRepresentatives L (p + q) p

/-- The stable-page and infinity-page comparisons factor the very same map from actual
filtered cohomology. -/
theorem gradedToStablePageIso_comp_stableToInfinityIso (S : Realization (C := C))
    (L : S.LimitStages) (r : ℕ) (p q : ℤ)
    (hB : Cohomology.Representative.boundary S.filtered (p + q) p =
      Page.Representative.boundary S.filtered r (p + q) p)
    (hZ : Cohomology.Representative.cycle S.filtered (p + q) p =
      Page.Representative.cycle S.filtered r (p + q) p) :
    (S.gradedToStablePageIso r p q hB hZ).hom ≫
        (S.stableToInfinityIso L r p q hB hZ).hom =
      (S.gradedToInfinityIso L (p + q) p).hom := by
  simp only [gradedToStablePageIso, stableToInfinityIso, gradedToInfinityIso,
    StableQuotient.toPageIso, StableQuotient.toInfinityPageIso,
    StableQuotient.toInfinityPageIsoOfEqualities, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The finite-page comparison is specified on all ambient cycle representatives, before
passing to their cohomology classes. -/
@[reassoc]
theorem toQuotient_stableToInfinityIso (S : Realization (C := C)) (L : S.LimitStages)
    (r : ℕ) (p q : ℤ)
    (hB : Cohomology.Representative.boundary S.filtered (p + q) p =
      Page.Representative.boundary S.filtered r (p + q) p)
    (hZ : Cohomology.Representative.cycle S.filtered (p + q) p =
      Page.Representative.cycle S.filtered r (p + q) p) :
    Page.Representative.toQuotient S.filtered r (p + q) p ≫
        (S.association.toPresentation.entryIso r p q).inv ≫
        (S.stableToInfinityIso L r p q hB hZ).hom =
      (Subobject.isoOfEq _ _ hZ).inv ≫
        StableQuotient.limitCycleClass S.association S.limitRepresentatives L (p + q) p ≫
        HomologyPageTower.LimitStages.InfinityPage.π (L (p, (p + q) - p)) := by
  have hπ : Page.Representative.toQuotient S.filtered r (p + q) p ≫
      (StableQuotient.pageQuotientIso S.limitRepresentatives r (p + q) p hB hZ).inv =
      (Subobject.isoOfEq _ _ hZ).inv ≫ StableQuotient.π S.limitRepresentatives (p + q) p := by
    apply (cancel_mono
      (StableQuotient.pageQuotientIso S.limitRepresentatives r (p + q) p hB hZ).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      StableQuotient.π_pageQuotientIso, Iso.inv_hom_id_assoc]
  simp only [stableToInfinityIso, Iso.trans_hom, Iso.symm_hom,
    Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hπ, Category.assoc, StableQuotient.π_limitPageIso]

/-- The specified successor-page structure map and the stable comparison give the same
eventual class of every strict cycle. -/
theorem successor_comp_stableToInfinityIso (S : Realization (C := C)) (L : S.LimitStages)
    (r : ℕ) (p q : ℤ)
    (hB : Cohomology.Representative.boundary S.filtered (p + q) p =
      Page.Representative.boundary S.filtered (r + 1) (p + q) p)
    (hZ : Cohomology.Representative.cycle S.filtered (p + q) p =
      Page.Representative.cycle S.filtered (r + 1) (p + q) p) :
    StableQuotient.stageCyclesToStrict S.filtered (p + q) p ≫
        Subobject.ofLE _ _ (StableQuotient.strictCycles_le_page S.filtered (r + 1) (p + q) p) ≫
        S.association.toPresentation.successorCycleToHomology r p q ≫
        (S.sequence.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, q)).hom ≫
        (S.stableToInfinityIso L (r + 1) p q hB hZ).hom =
      StableQuotient.cyclesToGraded S.filtered (p + q) p ≫
        (S.gradedToInfinityIso L (p + q) p).hom := by
  have h := congrArg (fun t ↦ t ≫ (S.stableToInfinityIso L (r + 1) p q hB hZ).hom)
    (S.gradedToStablePageIso_successor r p q hB hZ)
  simpa only [Category.assoc, gradedToStablePageIso_comp_stableToInfinityIso] using h.symm

/-- Finite term filtrations provide stable representative pages for the fixed comparisons.
This is only an existence theorem for indices; the comparisons never choose an index from it. -/
theorem exists_stablePage_of_finite (S : Realization (C := C))
    (hfinite : S.filtered.HasFiniteFiltrations) (n p : ℤ) :
    ∃ r : ℕ, ∀ s : ℕ, r ≤ s →
      Cohomology.Representative.boundary S.filtered n p =
          Page.Representative.boundary S.filtered s n p ∧
        Cohomology.Representative.cycle S.filtered n p =
          Page.Representative.cycle S.filtered s n p :=
  HasFiniteFiltrations.Convergence.exists_stablePage hfinite S.association S.limitRepresentatives n p

/-- Equality of ambient stable boundaries is detected on the sequence's actual first-page
cover. This identifies the given limit boundary, rather than a separately chosen quotient. -/
theorem limitBoundary_eq_of_stable (S : Realization (C := C)) (L : S.LimitStages)
    (r : ℕ+) (n p : ℤ)
    (hB : Cohomology.Representative.boundary S.filtered n p =
      Page.Representative.boundary S.filtered r n p) :
    L.boundary (p, n - p) =
      (CohomologicalSpectralSequence.Page.One.ofZero S.sequence).boundary (p, n - p) r := by
  apply Subobject.pullback_obj_injective_of_epi (S.association.firstPageCover n p)
  apply Subobject.map_obj_injective (Page.Representative.cycle S.filtered 1 n p).arrow
  exact (StableQuotient.limit_boundary_preimage S.association S.limitRepresentatives L n p).trans
    (hB.trans (S.association.firstPageCover_preimage_boundary n p r).symm)

/-- The same first-page cover detects equality of ambient stable cycles. -/
theorem limitCycle_eq_of_stable (S : Realization (C := C)) (L : S.LimitStages)
    (r : ℕ+) (n p : ℤ)
    (hZ : Cohomology.Representative.cycle S.filtered n p =
      Page.Representative.cycle S.filtered r n p) :
    L.cycle (p, n - p) =
      (CohomologicalSpectralSequence.Page.One.ofZero S.sequence).cycle (p, n - p) r := by
  apply Subobject.pullback_obj_injective_of_epi (S.association.firstPageCover n p)
  apply Subobject.map_obj_injective (Page.Representative.cycle S.filtered 1 n p).arrow
  exact (StableQuotient.limit_cycle_preimage S.association S.limitRepresentatives L n p).trans
    (hZ.trans (S.association.firstPageCover_preimage_cycle n p r).symm)

set_option backward.isDefEq.respectTransparency false in
/-- On all finite cycle representatives, the abstract recursive comparison is the same
first-page-class map as the comparison constructed from the filtered complex. -/
theorem cycleToPage_stablePageIso (S : Realization (C := C)) (L : S.LimitStages)
    (r : ℕ+) (n p : ℤ)
    (hB : Cohomology.Representative.boundary S.filtered n p =
      Page.Representative.boundary S.filtered r n p)
    (hZ : Cohomology.Representative.cycle S.filtered n p =
      Page.Representative.cycle S.filtered r n p) :
    S.association.toPresentation.cycleToPage r n p ≫
        (CategoryTheory.SpectralSequence.LimitStages.stablePageIso L (p, n - p) r
          (S.limitBoundary_eq_of_stable L r n p hB)
          (S.limitCycle_eq_of_stable L r n p hZ)).hom =
      (Subobject.isoOfEq _ _ hZ).inv ≫
        StableQuotient.limitCycleClass S.association S.limitRepresentatives L n p ≫
        HomologyPageTower.LimitStages.InfinityPage.π (L (p, n - p)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = Nat.succPNat m :=
    ⟨r.natPred, (PNat.succPNat_natPred r).symm⟩
  simp only [Nat.succPNat_coe, Nat.succ_eq_add_one] at hB hZ ⊢
  let a := S.association.cycleStageRestriction n p m
  have ha : a ≫ (CohomologicalSpectralSequence.Page.One.ofZero S.sequence).cycleToPage
      (p, n - p) (Nat.succPNat m) = S.association.toPresentation.cycleToPage (m + 1) n p := by
    simpa only [CategoryTheory.SpectralSequence.cycleToPage, HomologyPageTower.cycleToPage,
      Nat.natPred_succPNat, HomologyPageTower.pageIndex, eqToIso_refl, Iso.refl_hom,
      Category.comp_id] using S.association.cycleStageRestriction_toPage n p m
  rw [← ha, Category.assoc,
    CategoryTheory.SpectralSequence.LimitStages.cycleToPage_stablePageIso]
  suffices a ≫
      (Subobject.isoOfEq _ _ (S.limitCycle_eq_of_stable L (Nat.succPNat m) n p hZ).symm).hom =
      (Subobject.isoOfEq _ _ hZ).inv ≫
        StableQuotient.limitCycleClass S.association S.limitRepresentatives L n p by
    simpa only [Category.assoc] using congrArg
      (fun t ↦ t ≫ HomologyPageTower.LimitStages.InfinityPage.π (L (p, n - p))) this
  apply (cancel_mono (L.cycle (p, n - p)).arrow).1
  simp [a, Category.assoc, Subobject.isoOfEq, StableQuotient.limitCycleClass_arrow]
  simpa only [CategoryTheory.SpectralSequence.cycle, HomologyPageTower.cycle,
    Nat.natPred_succPNat] using S.association.cycleStageRestriction_arrow n p m

set_option backward.isDefEq.respectTransparency false in
/-- The Realization comparison is exactly the stable-page comparison built from the recursive
limit stages, with only the usual `(p,q)` to `(p,n-p)` index transport. -/
theorem stableToInfinityIso_eq_stablePageIso (S : Realization (C := C)) (L : S.LimitStages)
    (r : ℕ+) (p q : ℤ)
    (hB : Cohomology.Representative.boundary S.filtered (p + q) p =
      Page.Representative.boundary S.filtered r (p + q) p)
    (hZ : Cohomology.Representative.cycle S.filtered (p + q) p =
      Page.Representative.cycle S.filtered r (p + q) p) :
    (S.stableToInfinityIso L r p q hB hZ).hom =
      (eqToIso (congrArg (fun q' : ℤ ↦ (S.sequence.page r).X (p, q'))
        (add_sub_cancel_left p q)).symm).hom ≫
        (CategoryTheory.SpectralSequence.LimitStages.stablePageIso L (p, (p + q) - p) r
          (S.limitBoundary_eq_of_stable L r (p + q) p hB)
          (S.limitCycle_eq_of_stable L r (p + q) p hZ)).hom := by
  simp only [stableToInfinityIso, Page.Presentation.entryIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc]
  congr 1
  apply (cancel_epi (S.association.toPresentation.cycleToPage r (p + q) p)).1
  rw [S.cycleToPage_stablePageIso L r (p + q) p hB hZ]
  change (Page.Representative.toQuotient S.filtered r (p + q) p ≫
      (S.association.pageIso r (p + q) p).inv) ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hπ : Page.Representative.toQuotient S.filtered r (p + q) p ≫
      (StableQuotient.pageQuotientIso S.limitRepresentatives r (p + q) p hB hZ).inv =
      (Subobject.isoOfEq _ _ hZ).inv ≫ StableQuotient.π S.limitRepresentatives (p + q) p := by
    apply (cancel_mono
      (StableQuotient.pageQuotientIso S.limitRepresentatives r (p + q) p hB hZ).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      StableQuotient.π_pageQuotientIso, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hπ, Category.assoc, StableQuotient.π_limitPageIso]

/-- A morphism between chosen filtered spectral-sequence realizations. Specialized realization
maps extend this owner with their page and abutment naturality data. -/
@[stacks 012C "filtered spectral-sequence realization map"]
structure Map (S T : Realization (C := C)) where
  /-- The underlying morphism of filtered complexes. -/
  filteredMap : S.filtered ⟶ T.filtered
  /-- The induced morphism of cohomological spectral sequences. -/
  sequenceMap : S.sequence ⟶ T.sequence
  /-- The spectral-sequence morphism is compatible with the filtered-complex morphism. -/
  compatible : FilteredComplex.Association.IsCompatible
    S.association T.association filteredMap sequenceMap

namespace Map

/-- Two realization maps are equal when their filtered-complex and spectral-sequence components
agree; the inducedness condition is proposition-valued. -/
@[ext, stacks 012O "extensionality of induced filtered spectral-sequence maps"]
theorem ext {S T : Realization (C := C)} {f g : Realization.Map S T}
    (h_filtered : f.filteredMap = g.filteredMap)
    (h_sequence : f.sequenceMap = g.sequenceMap) : f = g := sorry

/-- An association-induced realization map is determined by its filtered-complex component.
Indeed, the associated spectral-sequence map is unique once that component is fixed. -/
@[stacks 012O "extensionality of induced filtered spectral-sequence maps"]
theorem ext_filteredMap {S T : Realization (C := C)} {f g : Realization.Map S T}
    (h_filtered : f.filteredMap = g.filteredMap) : f = g := sorry

/-- The identity morphism of a chosen filtered spectral-sequence realization. -/
@[stacks 012C "identity filtered spectral-sequence realization map"]
noncomputable def id (S : Realization (C := C)) : Map S S where
  filteredMap := 𝟙 S.filtered
  sequenceMap := 𝟙 S.sequence
  compatible := FilteredComplex.Association.IsCompatible.id S.association

/-- The filtered-complex component of the identity realization map is the identity. -/
@[simp, stacks 012C "identity filtered spectral-sequence realization map"]
theorem id_filteredMap (S : Realization (C := C)) :
    (id S).filteredMap = 𝟙 S.filtered := sorry

/-- The spectral-sequence component of the identity realization map is the identity. -/
@[simp, stacks 012C "identity filtered spectral-sequence realization map"]
theorem id_sequenceMap (S : Realization (C := C)) :
    (id S).sequenceMap = 𝟙 S.sequence := sorry

/-- The composite of two chosen filtered spectral-sequence realization maps. -/
@[stacks 012C "composition of filtered spectral-sequence realization maps"]
noncomputable def comp {S T U : Realization (C := C)}
    (f : Map S T) (g : Map T U) : Map S U where
  filteredMap := f.filteredMap ≫ g.filteredMap
  sequenceMap := f.sequenceMap ≫ g.sequenceMap
  compatible := FilteredComplex.Association.IsCompatible.comp
    S.association T.association U.association f.compatible g.compatible

/-- The filtered-complex component of a composite realization map is the composite map. -/
@[simp, stacks 012C "composition of filtered spectral-sequence realization maps"]
theorem comp_filteredMap {S T U : Realization (C := C)}
    (f : Map S T) (g : Map T U) :
    (comp f g).filteredMap = f.filteredMap ≫ g.filteredMap := sorry

/-- The spectral-sequence component of a composite realization map is the composite map. -/
@[simp, stacks 012C "composition of filtered spectral-sequence realization maps"]
theorem comp_sequenceMap {S T U : Realization (C := C)}
    (f : Map S T) (g : Map T U) :
    (comp f g).sequenceMap = f.sequenceMap ≫ g.sequenceMap := sorry

/-- A realization map supplies an explicitly compatible morphism between its underlying
associated spectral sequences. -/
@[stacks 012O "underlying morphism of associated spectral sequences"]
def toAssociationHom {S T : Realization (C := C)} (f : Map S T) :
    FilteredComplex.Association.Hom S.association T.association f.filteredMap where
  hom := f.sequenceMap
  compatible := f.compatible

/-- A realization map acts on the actual infinity pages through its given sequence map. -/
def infinityPageMap {S T : Realization (C := C)} (f : Map S T)
    (L : S.LimitStages) (M : T.LimitStages) (n p : ℤ) :
    L.infinityPage (p, n - p) ⟶ M.infinityPage (p, n - p) :=
  CategoryTheory.SpectralSequence.LimitStages.map
    (CategoryTheory.SpectralSequence.FromPage.map zero_le_one f.sequenceMap) L M (p, n - p)

/-- Naturality compares the fixed graded-cohomology comparison at both endpoints. -/
theorem gradedToInfinityIso_naturality {S T : Realization (C := C)} (f : Map S T)
    (L : S.LimitStages) (M : T.LimitStages) (n p : ℤ) :
    (S.gradedToInfinityIso L n p).hom ≫ f.infinityPageMap L M n p =
      StableQuotient.gradedMap f.filteredMap n p ≫ (T.gradedToInfinityIso M n p).hom :=
  StableQuotient.toInfinityPageIso_naturality f.toAssociationHom
    S.limitRepresentatives_isWeak T.limitRepresentatives_isWeak L M n p

/-- The same stable-page family is natural for compatible realization maps. -/
theorem gradedToStablePageIso_naturality {S T : Realization (C := C)} (f : Map S T)
    (r : ℕ) (p q : ℤ)
    (hBS : Cohomology.Representative.boundary S.filtered (p + q) p =
      Page.Representative.boundary S.filtered r (p + q) p)
    (hZS : Cohomology.Representative.cycle S.filtered (p + q) p =
      Page.Representative.cycle S.filtered r (p + q) p)
    (hBT : Cohomology.Representative.boundary T.filtered (p + q) p =
      Page.Representative.boundary T.filtered r (p + q) p)
    (hZT : Cohomology.Representative.cycle T.filtered (p + q) p =
      Page.Representative.cycle T.filtered r (p + q) p) :
    (S.gradedToStablePageIso r p q hBS hZS).hom ≫ (f.sequenceMap.hom r).f (p, q) =
      StableQuotient.gradedMap f.filteredMap (p + q) p ≫
        (T.gradedToStablePageIso r p q hBT hZT).hom :=
  StableQuotient.toPage_naturality f.toAssociationHom
    S.limitRepresentatives_isWeak T.limitRepresentatives_isWeak r p q hBS hZS hBT hZT

/-- Naturality of the same finite-page to infinity-page comparison, with no morphism-dependent
selection of isomorphisms. -/
theorem stableToInfinityIso_naturality {S T : Realization (C := C)} (f : Map S T)
    (L : S.LimitStages) (M : T.LimitStages) (r : ℕ) (p q : ℤ)
    (hBS : Cohomology.Representative.boundary S.filtered (p + q) p =
      Page.Representative.boundary S.filtered r (p + q) p)
    (hZS : Cohomology.Representative.cycle S.filtered (p + q) p =
      Page.Representative.cycle S.filtered r (p + q) p)
    (hBT : Cohomology.Representative.boundary T.filtered (p + q) p =
      Page.Representative.boundary T.filtered r (p + q) p)
    (hZT : Cohomology.Representative.cycle T.filtered (p + q) p =
      Page.Representative.cycle T.filtered r (p + q) p) :
    (S.stableToInfinityIso L r p q hBS hZS).hom ≫ f.infinityPageMap L M (p + q) p =
      (f.sequenceMap.hom r).f (p, q) ≫ (T.stableToInfinityIso M r p q hBT hZT).hom := by
  apply (cancel_epi (S.gradedToStablePageIso r p q hBS hZS).hom).1
  rw [← Category.assoc, gradedToStablePageIso_comp_stableToInfinityIso,
    gradedToInfinityIso_naturality]
  rw [← Category.assoc,
    gradedToStablePageIso_naturality f r p q hBS hZS hBT hZT, Category.assoc,
    gradedToStablePageIso_comp_stableToInfinityIso]

/-- The association morphism attached to a realization map has the same spectral-sequence
component as the original map. -/
@[simp, stacks 012O "spectral-sequence component of an association morphism"]
theorem toAssociationHom_hom {S T : Realization (C := C)} (f : Map S T) :
    f.toAssociationHom.hom = f.sequenceMap := sorry

/-- The association morphism attached to the identity realization map is the canonical
association identity. -/
@[simp, stacks 012O "identity computation for an association morphism"]
theorem toAssociationHom_id (S : Realization (C := C)) :
    (id S).toAssociationHom = FilteredComplex.Association.Hom.id S.association := sorry

/-- The association morphism attached to a composite realization map is the composite of the
associated morphisms. -/
@[simp, stacks 012O "composition computation for an association morphism"]
theorem toAssociationHom_comp {S T U : Realization (C := C)}
    (f : Map S T) (g : Map T U) :
    (comp f g).toAssociationHom =
      FilteredComplex.Association.Hom.comp f.toAssociationHom g.toAssociationHom := sorry

/-- The first-page comparison carried by a generic realization is natural for a realization
map. This facade keeps downstream code at the realization layer. -/
@[reassoc, stacks 012O "naturality of a filtered realization first-page map"]
theorem pageOne_naturality {S T : Realization (C := C)} (f : Map S T) (p q : ℤ) :
    (f.sequenceMap.hom 1).f (p, q) ≫ (T.association.pageOneIso p q).hom =
      (S.association.pageOneIso p q).hom ≫
        HomologicalComplex.homologyMap
          (FilteredComplex.gradedPieceMap f.filteredMap p) (p + q) := sorry

/-- The inverse first-page comparison of a generic realization map is natural with respect to
the induced map on graded-piece homology. -/
@[reassoc, stacks 012O "inverse naturality of a filtered realization first-page map"]
theorem pageOne_inv_naturality {S T : Realization (C := C)}
    (f : Map S T) (p q : ℤ) :
    HomologicalComplex.homologyMap
          (FilteredComplex.gradedPieceMap f.filteredMap p) (p + q) ≫
        (T.association.pageOneIso p q).inv =
      (S.association.pageOneIso p q).inv ≫
        (f.sequenceMap.hom 1).f (p, q) := sorry

/-- Conjugating the graded-piece homology map by the chosen first-page comparisons recovers the
page component of a generic realization map. -/
@[reassoc, stacks 012O "computation of a filtered realization first-page map"]
theorem pageOne_naturality_inv {S T : Realization (C := C)}
    (f : Map S T) (p q : ℤ) :
    (S.association.pageOneIso p q).hom ≫
        HomologicalComplex.homologyMap
          (FilteredComplex.gradedPieceMap f.filteredMap p) (p + q) ≫
        (T.association.pageOneIso p q).inv =
      (f.sequenceMap.hom 1).f (p, q) := sorry

/-- Conjugating the page component by the inverse first-page comparisons recovers the map on
graded-piece homology. -/
@[reassoc, stacks 012O "target-map computation of a filtered realization first-page map"]
theorem pageOne_target_map {S T : Realization (C := C)}
    (f : Map S T) (p q : ℤ) :
    (S.association.pageOneIso p q).inv ≫
        (f.sequenceMap.hom 1).f (p, q) ≫
      (T.association.pageOneIso p q).hom =
      HomologicalComplex.homologyMap
        (FilteredComplex.gradedPieceMap f.filteredMap p) (p + q) := sorry

end Map

/-- Chosen filtered spectral-sequence realizations and association-preserving maps form a
category.  This lets applications use the ordinary categorical interface while retaining the
filtered-complex and spectral-sequence components of every morphism. -/
@[stacks 012C "category of filtered spectral-sequence realizations"]
noncomputable instance : Category (Realization (C := C)) where
  Hom S T := Map S T
  id S := Map.id S
  comp f g := Map.comp f g
  assoc := sorry
  id_comp := sorry
  comp_id := sorry

/-- The functor forgetting a filtered spectral-sequence realization to its filtered complex. -/
@[stacks 012C "forgetful functor from filtered spectral-sequence realizations"]
noncomputable def forgetFiltered : Realization (C := C) ⥤ FilteredComplex C where
  obj S := S.filtered
  map f := f.filteredMap
  map_id := sorry
  map_comp := sorry

/-- The functor forgetting a filtered spectral-sequence realization to its spectral sequence. -/
@[stacks 012C "forgetful functor from filtered spectral-sequence realizations"]
noncomputable def forgetSequence :
    Realization (C := C) ⥤ CohomologicalSpectralSequence C 0 where
  obj S := S.sequence
  map f := f.sequenceMap
  map_id := sorry
  map_comp := sorry

/-- The filtered-complex object underlying a realization is the value of `forgetFiltered`. -/
@[simp, stacks 012C "forgetful functor from filtered spectral-sequence realizations"]
theorem forgetFiltered_obj (S : Realization (C := C)) :
    (forgetFiltered (C := C)).obj S = S.filtered := sorry

/-- The image under `forgetFiltered` of a realization map is its filtered-complex component. -/
@[simp, stacks 012C "forgetful functor from filtered spectral-sequence realizations"]
theorem forgetFiltered_map {S T : Realization (C := C)} (f : S ⟶ T) :
    (forgetFiltered (C := C)).map f = f.filteredMap := sorry

/-- Forgetting a chosen realization to its filtered complex is faithful: association-induced
spectral-sequence maps are determined by their filtered-complex component. -/
@[stacks 012C "faithful forgetful functor from filtered spectral-sequence realizations"]
instance forgetFiltered_faithful : (forgetFiltered (C := C)).Faithful := sorry

/-- Equality of realization maps can be checked after forgetting to filtered complexes. -/
@[stacks 012C "equality criterion via the filtered-complex forgetful functor"]
theorem forgetFiltered_map_eq_iff {S T : Realization (C := C)} (f g : S ⟶ T) :
    (forgetFiltered (C := C)).map f = (forgetFiltered (C := C)).map g ↔ f = g := sorry

/-- An isomorphism of underlying filtered complexes induces an isomorphism of realizations. -/
@[stacks 012C "isomorphism reflection for the filtered-complex forgetful functor"]
theorem isIso_of_forgetFiltered_map_isIso {S T : Realization (C := C)} (f : S ⟶ T)
    [IsIso ((forgetFiltered (C := C)).map f)] : IsIso f := sorry

/-- The spectral-sequence object underlying a realization is the value of `forgetSequence`. -/
@[simp, stacks 012C "forgetful functor from filtered spectral-sequence realizations"]
theorem forgetSequence_obj (S : Realization (C := C)) :
    (forgetSequence (C := C)).obj S = S.sequence := sorry

/-- The image under `forgetSequence` of a realization map is its spectral-sequence component. -/
@[simp, stacks 012C "forgetful functor from filtered spectral-sequence realizations"]
theorem forgetSequence_map {S T : Realization (C := C)} (f : S ⟶ T) :
    (forgetSequence (C := C)).map f = f.sequenceMap := sorry

end Realization

end CategoryTheory.FilteredComplex.SpectralSequence
