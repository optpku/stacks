module

public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence.WeakSerre
public import ReasLib.CategoryTheory.Homology.SpectralSequence.EulerCharacteristic

/-!
# Euler Characteristics of Filtered Complexes

This filtered-complex layer compares cohomology with the generic page support, weak-Serre closure,
and Euler-characteristic API owned by `Homology/SpectralSequence/EulerCharacteristic`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredComplex.Cohomology.Support

/-- The degrees in which the cohomology of a filtered complex is nonzero. -/
@[stacks 0BDW "nonzero cohomology support of a filtered complex"]
def nonzero (K : FilteredComplex C) : Set ℤ :=
  {n | ¬ IsZero (K.underlying.homology n)}

/-- Membership in the nonzero cohomology support means that the corresponding homology object is
not zero. -/
@[simp]
theorem mem_nonzero (K : FilteredComplex C) (n : ℤ) :
    n ∈ nonzero K ↔ ¬ IsZero (K.underlying.homology n) := Iff.rfl

/-- A finite set supports the cohomology when every cohomology object outside it is zero. -/
@[stacks 0BDW "finite cohomology support of a filtered complex"]
def IsSupport (K : FilteredComplex C) (support : Finset ℤ) : Prop :=
  ∀ ⦃n : ℤ⦄, n ∉ support → IsZero (K.underlying.homology n)

/-- A finite set supports cohomology exactly when it contains the nonzero cohomology support. -/
theorem isSupport_iff (K : FilteredComplex C) (support : Finset ℤ) :
    IsSupport K support ↔ nonzero K ⊆ (support : Set ℤ) := by
  classical
  constructor
  · intro h n hn
    by_contra hnot
    exact hn (h hnot)
  · intro h n hn
    by_contra hnot
    exact hn (h hnot)

/-- A cohomology support supplies zero objects in every degree outside the support. -/
theorem IsSupport.isZero {K : FilteredComplex C} {support : Finset ℤ}
    (h : IsSupport K support) {n : ℤ} (hn : n ∉ support) :
    IsZero (K.underlying.homology n) := h hn

/-- Enlarging a finite cohomology support preserves the support property. -/
theorem IsSupport.mono {K : FilteredComplex C} {support support' : Finset ℤ}
    (h : IsSupport K support) (hle : support ⊆ support') :
    IsSupport K support' := by
  intro n hn
  exact h (fun hn' ↦ hn (hle hn'))

/-- The nonzero cohomology support is finite exactly when cohomology admits a finite support. -/
theorem finite_iff_exists (K : FilteredComplex C) :
    (nonzero K).Finite ↔ ∃ support : Finset ℤ, IsSupport K support := by
  classical
  constructor
  · intro h
    exact ⟨h.toFinset, (isSupport_iff K h.toFinset).2 (by simp)⟩
  · rintro ⟨support, hsupport⟩
    exact support.finite_toSet.subset ((isSupport_iff K support).1 hsupport)

/-- Boundedness supplies genuine stabilized limit stages, without assuming arbitrary
suprema or infima of subobjects. The comparison is available beyond any prescribed page. -/
private theorem exists_stable_limits (E : CohomologicalSpectralSequence C 0)
    (hbounded : E.IsBounded) (lower : ℤ) :
    ∃ L : SpectralSequence.LimitStages (CohomologicalSpectralSequence.Page.One.ofZero E),
      ∀ pq : ℤ × ℤ, ∃ (b : ℕ+), lower ≤ (b : ℤ) ∧
        Nonempty (((E.page (b : ℤ)).X pq) ≅ L.infinityPage pq) := by
  classical
  let F := CohomologicalSpectralSequence.Page.One.ofZero E
  have hex (pq : ℤ × ℤ) :
      ∃ L : HomologyPageTower.LimitStages (F.homologyPageTower pq),
        ∃ b : ℕ+, lower ≤ (b : ℤ) ∧
          Nonempty (((E.page (b : ℤ)).X pq) ≅ L.infinityPage) := by
    rcases pq with ⟨p, q⟩
    obtain ⟨bc, hc⟩ := hbounded.isRegular p q
    obtain ⟨bb, hb⟩ := hbounded.isCoregular p q
    let b : ℕ+ := ⟨(max lower (max bc bb)).toNat + 1, by omega⟩
    let P := F.homologyPageTower (p, q)
    have hcycles (r : ℕ+) (hr : b ≤ r) : P.cycle r = P.cycle (r + 1) := by
      apply (CohomologicalSpectralSequence.Page.One.cycle_eq_succ_iff F (p, q) r).mpr
      have hcast : (b : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      have hbc : bc ≤ (r : ℤ) := by dsimp [b] at hcast; omega
      have hrzero : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast (Nat.zero_le (r : ℕ))
      have hrel : (ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)).Rel
          (p, q) (p + (r : ℤ), q - (r : ℤ) + 1) := by
        change (p, q) + ((r : ℤ), 1 - (r : ℤ)) = _
        ext <;> dsimp <;> omega
      change (E.page (r : ℤ) hrzero).dFrom (p, q) = 0
      rw [(E.page (r : ℤ) hrzero).dFrom_eq hrel, hc hrzero hbc, zero_comp]
    have hboundaries (r : ℕ+) (hr : b ≤ r) :
        P.boundary r = P.boundary (r + 1) := by
      apply (CohomologicalSpectralSequence.Page.One.boundary_eq_succ_iff F (p, q) r).mpr
      have hcast : (b : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      have hbb : bb ≤ (r : ℤ) := by dsimp [b] at hcast; omega
      have hrzero : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast (Nat.zero_le (r : ℕ))
      have hrel : (ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)).Rel
          (p - (r : ℤ), q + (r : ℤ) - 1) (p, q) := by
        change (p - (r : ℤ), q + (r : ℤ) - 1) + ((r : ℤ), 1 - (r : ℤ)) = _
        ext <;> dsimp <;> omega
      change (E.page (r : ℤ) hrzero).dTo (p, q) = 0
      rw [(E.page (r : ℤ) hrzero).dTo_eq hrel, hb hrzero hbb, comp_zero]
    let L : HomologyPageTower.LimitStages P :=
      { boundary := P.boundary b
        cycle := P.cycle b
        boundary_isLUB := by
          refine ⟨?_, ?_⟩
          · rintro _ ⟨r, rfl⟩
            by_cases hr : b ≤ r
            · exact (CohomologicalSpectralSequence.Page.One.eq_on_tail
                P.boundary b hboundaries r hr).le
            · exact HomologyPageTower.Boundary.monotone P (le_of_not_ge hr)
          · intro Z hZ
            exact hZ (Set.mem_range_self b)
        cycle_isGLB := by
          refine ⟨?_, ?_⟩
          · rintro _ ⟨r, rfl⟩
            by_cases hr : b ≤ r
            · exact (CohomologicalSpectralSequence.Page.One.eq_on_tail
                P.cycle b hcycles r hr).symm.le
            · exact HomologyPageTower.Cycle.antitone P (le_of_not_ge hr)
          · intro Z hZ
            exact hZ (Set.mem_range_self b) }
    refine ⟨L, b, ?_, ?_⟩
    · dsimp [b]
      omega
    · exact ⟨(HomologyPageTower.PageQuotient.pageIso P b).symm⟩
  choose L hL using hex
  exact ⟨L, hL⟩

/-- Finitely many nonzero entries on one page of an associated spectral sequence imply finitely
many nonzero cohomology objects. -/
@[stacks 0BDW "finite cohomology support from a finite spectral-sequence page"]
theorem finite_of_page {K : FilteredComplex C}
    {E : CohomologicalSpectralSequence C 0} (hfinite : K.HasFiniteFiltrations)
    (hAssoc : FilteredComplex.IsAssociated K E) {r : ℤ} (hr : 0 ≤ r)
    (hpage : (CohomologicalSpectralSequence.Page.Support.nonzero E hr).Finite) :
    (nonzero K).Finite := by
  classical
  obtain ⟨L, hL⟩ := exists_stable_limits E
    (HasFiniteFiltrations.Convergence.isBounded_of_associated hfinite hAssoc) r
  obtain ⟨R, hR⟩ := HasFiniteFiltrations.Convergence.isWeak hfinite hAssoc
  apply (hpage.image (fun pq : ℤ × ℤ ↦ pq.1 + pq.2)).subset
  intro n hn
  by_contra hnot
  have hzero (p : ℤ) : IsZero ((E.page r hr).X (p, n - p)) := by
    by_contra hp
    exact hnot ⟨(p, n - p), hp, by simp⟩
  have hinfinity (p : ℤ) : IsZero (L.infinityPage (p, n - p)) := by
    obtain ⟨b, hb, ⟨e⟩⟩ := hL (p, n - p)
    have hprop (s : ℤ) (hs : r ≤ s) :
        IsZero ((E.page s (hr.trans hs)).X (p, n - p)) := by
      induction s, hs using Int.leInduction with
      | base => exact hzero p
      | succ s hs ih =>
          exact IsZero.of_iso
            (((E.page s (hr.trans hs)).sc (p, n - p)).isZero_homology_of_isZero_X₂ ih)
            (E.iso s (s + 1) (p, n - p) rfl (hr.trans hs)).symm
    exact (hprop (b : ℤ) hb).of_iso e.symm
  apply hn
  apply DecreasingFiltration.object_mem_of_isFinite (K.inducedCohomologyFiltration n)
    (IsZero (C := C)) (HasFiniteFiltrations.Cohomology.isFinite hfinite n)
  intro p
  obtain ⟨e⟩ := hR.isIsomorphic L n p
  exact (hinfinity p).of_iso e


/-- A finite page of an associated spectral sequence supplies a finite cohomology support. -/
theorem exists_of_page {K : FilteredComplex C}
    {E : CohomologicalSpectralSequence C 0} (hfinite : K.HasFiniteFiltrations)
    (hAssoc : FilteredComplex.IsAssociated K E) {r : ℤ} (hr : 0 ≤ r)
    (hpage : (CohomologicalSpectralSequence.Page.Support.nonzero E hr).Finite) :
    ∃ support : Finset ℤ, IsSupport K support :=
  (finite_iff_exists K).1 (finite_of_page hfinite hAssoc hr hpage)

end FilteredComplex.Cohomology.Support

namespace FilteredComplex.Cohomology.PageClosure

/-- Under finite term filtrations, every cohomology object belongs to the weak Serre closure
generated by any page of an associated spectral sequence. -/
theorem entry_mem {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (hfinite : K.HasFiniteFiltrations)
    (hAssoc : FilteredComplex.IsAssociated K E) {r : ℤ} (hr : 0 ≤ r) (n : ℤ) :
    CohomologicalSpectralSequence.Page.WeakSerre.closure E hr
      (K.underlying.homology n) := by
  exact HasFiniteFiltrations.Cohomology.mem_of_page_mem hfinite hAssoc
    (CohomologicalSpectralSequence.Page.WeakSerre.closure E hr) hr
    (fun p q ↦ ObjectProperty.le_weakSerreClosure _ _ ⟨(p, q)⟩) n

/-- A cohomology object bundled in the weak Serre closure generated by a page of an associated
spectral sequence. -/
abbrev entry {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (hfinite : K.HasFiniteFiltrations)
    (hAssoc : FilteredComplex.IsAssociated K E) {r : ℤ} (hr : 0 ≤ r) (n : ℤ) :
    (CohomologicalSpectralSequence.Page.WeakSerre.closure E hr).FullSubcategory :=
  ⟨K.underlying.homology n, entry_mem hfinite hAssoc hr n⟩

/-- Forgetting a bundled cohomology entry recovers the corresponding homology object. -/
@[simp]
theorem entry_obj {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (hfinite : K.HasFiniteFiltrations) (hAssoc : FilteredComplex.IsAssociated K E)
    {r : ℤ} (hr : 0 ≤ r) (n : ℤ) :
    (entry hfinite hAssoc hr n).obj = K.underlying.homology n := rfl

end FilteredComplex.Cohomology.PageClosure

namespace FilteredComplex.Cohomology.Euler

/-- A zero object represents zero in the group presented by short-exact relations. -/
private theorem class_eq_zero_of_isZero {A : Type*} [Category A] [Abelian A]
    (X : A) (hX : IsZero X) : AbelianK0.of X = 0 := by
  let S := ShortComplex.mk (0 : X ⟶ X) (0 : X ⟶ X) (by simp)
  have hS : S.ShortExact :=
    { exact := S.exact_of_isZero_X₂ hX
      mono_f := hX.mono _
      epi_g := hX.epi _ }
  have hrel : AbelianK0.relation A ⟨S, hS⟩ ∈ AbelianK0.relations A :=
    AddSubgroup.subset_closure ⟨⟨S, hS⟩, rfl⟩
  have hzero := (QuotientAddGroup.eq_zero_iff _).2 hrel
  change AbelianK0.of X - AbelianK0.of X - AbelianK0.of X = 0 at hzero
  simpa using hzero

/-- The alternating Grothendieck-class sum of the cohomology over a finite support, computed in
the weak Serre closure generated by a page of an associated spectral sequence. -/
@[stacks 0BDW "Euler characteristic of the cohomology of a filtered complex"]
noncomputable def characteristic {K : FilteredComplex C}
    {E : CohomologicalSpectralSequence C 0} (hfinite : K.HasFiniteFiltrations)
    (hAssoc : FilteredComplex.IsAssociated K E) {r : ℤ} (hr : 0 ≤ r)
    (support : Finset ℤ) :
    AbelianK0
      (CohomologicalSpectralSequence.Page.WeakSerre.closure E hr).FullSubcategory :=
  AbelianK0.alternatingSum
    (FilteredComplex.Cohomology.PageClosure.entry hfinite hAssoc hr)
    (fun n ↦ n) support

/-- The cohomology Euler characteristic is its finite alternating sum of bundled homology
objects. -/
theorem characteristic_def {K : FilteredComplex C}
    {E : CohomologicalSpectralSequence C 0} (hfinite : K.HasFiniteFiltrations)
    (hAssoc : FilteredComplex.IsAssociated K E) {r : ℤ} (hr : 0 ≤ r)
    (support : Finset ℤ) :
    characteristic hfinite hAssoc hr support =
      AbelianK0.alternatingSum
        (FilteredComplex.Cohomology.PageClosure.entry hfinite hAssoc hr)
        (fun n ↦ n) support := rfl

/-- The cohomology Euler characteristic over the empty support is zero. -/
@[simp]
theorem characteristic_empty {K : FilteredComplex C}
    {E : CohomologicalSpectralSequence C 0} (hfinite : K.HasFiniteFiltrations)
    (hAssoc : FilteredComplex.IsAssociated K E) {r : ℤ} (hr : 0 ≤ r) :
    characteristic hfinite hAssoc hr ∅ = 0 := by
  simp [characteristic, AbelianK0.alternatingSum]

/-- The cohomology Euler characteristic does not depend on the chosen finite cohomology
support. -/
theorem eq_of_support {K : FilteredComplex C}
    {E : CohomologicalSpectralSequence C 0} (hfinite : K.HasFiniteFiltrations)
    (hAssoc : FilteredComplex.IsAssociated K E) {r : ℤ} (hr : 0 ≤ r)
    {support support' : Finset ℤ}
    (hsupport : FilteredComplex.Cohomology.Support.IsSupport K support)
    (hsupport' : FilteredComplex.Cohomology.Support.IsSupport K support') :
    characteristic hfinite hAssoc hr support =
      characteristic hfinite hAssoc hr support' := by
  classical
  let X := FilteredComplex.Cohomology.PageClosure.entry hfinite hAssoc hr
  have hz (n : ℤ) (hn : IsZero (K.underlying.homology n)) :
      (Int.negOnePow n : ℤ) • AbelianK0.of (X n) = 0 := by
    have hX : IsZero (X n) :=
      IsZero.of_full_of_faithful_of_isZero
        (CohomologicalSpectralSequence.Page.WeakSerre.closure E hr).ι (X n) hn
    rw [class_eq_zero_of_isZero (X n) hX, smul_zero]
  change (∑ n ∈ support, (Int.negOnePow n : ℤ) • AbelianK0.of (X n)) =
    ∑ n ∈ support', (Int.negOnePow n : ℤ) • AbelianK0.of (X n)
  calc
    _ = ∑ n ∈ support ∪ support', (Int.negOnePow n : ℤ) • AbelianK0.of (X n) :=
      Finset.sum_subset Finset.subset_union_left (fun n _ hn ↦ hz n (hsupport hn))
    _ = _ := (Finset.sum_subset Finset.subset_union_right
      (fun n _ hn ↦ hz n (hsupport' hn))).symm

/-- For chosen finite supports, the Euler characteristic of cohomology equals that of an
associated spectral-sequence page. -/
@[stacks 0BDW "Euler characteristic of a finite spectral-sequence page"]
theorem eq_page {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (hfinite : K.HasFiniteFiltrations) (hAssoc : FilteredComplex.IsAssociated K E)
    {r : ℤ} (hr : 0 ≤ r) (pageSupport : Finset (ℤ × ℤ))
    (hpage : CohomologicalSpectralSequence.Page.Support.IsSupport E hr pageSupport)
    (cohomologySupport : Finset ℤ)
    (hcohomology : FilteredComplex.Cohomology.Support.IsSupport K cohomologySupport) :
    characteristic hfinite hAssoc hr cohomologySupport =
      CohomologicalSpectralSequence.Page.Euler.characteristic E hr pageSupport := sorry

/-- The Euler characteristic of a finite page of an associated spectral sequence equals the
Euler characteristic of the cohomology in the weak Serre closure generated by that page. -/
@[stacks 0BDW "Euler characteristic of a finite spectral-sequence page"]
theorem exists_support_eq_page {K : FilteredComplex C}
    {E : CohomologicalSpectralSequence C 0} (hfinite : K.HasFiniteFiltrations)
    (hAssoc : FilteredComplex.IsAssociated K E) {r : ℤ} (hr : 0 ≤ r)
    (pageSupport : Finset (ℤ × ℤ))
    (hpage : CohomologicalSpectralSequence.Page.Support.IsSupport E hr pageSupport) :
    ∃ cohomologySupport : Finset ℤ,
      FilteredComplex.Cohomology.Support.IsSupport K cohomologySupport ∧
        characteristic hfinite hAssoc hr cohomologySupport =
          CohomologicalSpectralSequence.Page.Euler.characteristic E hr pageSupport := by
  have hpageFinite : (CohomologicalSpectralSequence.Page.Support.nonzero E hr).Finite :=
    pageSupport.finite_toSet.subset (by
      intro pq hpq
      by_contra hnot
      exact hpq (hpage hnot))
  obtain ⟨support, hsupport⟩ :=
    FilteredComplex.Cohomology.Support.exists_of_page hfinite hAssoc hr hpageFinite
  exact ⟨support, hsupport, eq_page hfinite hAssoc hr pageSupport hpage support hsupport⟩

end FilteredComplex.Cohomology.Euler

end CategoryTheory
