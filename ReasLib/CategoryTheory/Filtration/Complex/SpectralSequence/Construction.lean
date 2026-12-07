module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Association
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.AssociationMorphism
public import ReasLib.CategoryTheory.Filtration.Complex.StageTower
public import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# The spectral sequence of a filtered cochain complex

The increasing diagram of stages indexed by negated integers gives a mapping-cone
spectral object. Its cohomology produces the spectral sequence starting at the first page. The explicit
subquotients also give a sequence starting at page zero, with canonical representative-class
transitions and concrete association data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.ExplicitSpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The increasing integer diagram whose value at `i` is the filtration stage `F^(-i)`. -/
def stageDiagram (K : FilteredComplex C) : ℤ ⥤ CochainComplex C ℤ :=
  ( { obj := fun i ↦ op (-i)
      map := fun f ↦ (homOfLE (neg_le_neg f.le)).op
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ } : ℤ ⥤ ℤᵒᵖ) ⋙
    StageTower.diagram K

/-- The spectral object of cohomology groups of cones of filtration-stage inclusions. -/
def spectralObject (K : FilteredComplex C) : Abelian.SpectralObject C ℤ :=
  let T := (HomotopyCategory.spectralObjectMappingCone C).precomp (stageDiagram K)
  let H := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  { H := fun n ↦ T.ω₁ ⋙ HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n
    δ' := fun n₀ n₁ h ↦
      { app := fun D ↦ H.homologySequenceδ (T.ω₂.obj D) n₀ n₁ h
        naturality := fun D D' φ ↦
          H.homologySequenceδ_naturality _ _ (T.ω₂.map φ) n₀ n₁ h }
    exact₁' := fun n₀ n₁ h D ↦
      (H.homologySequence_exact₁ _ (T.ω₂_obj_distinguished D) n₀ n₁ h).exact_toComposableArrows
    exact₂' := fun n D ↦
      (H.homologySequence_exact₂ _ (T.ω₂_obj_distinguished D) n).exact_toComposableArrows
    exact₃' := fun n₀ n₁ h D ↦
      (H.homologySequence_exact₃ _ (T.ω₂_obj_distinguished D) n₀ n₁ h).exact_toComposableArrows }

/-- The integer index recipe for the first-page cohomological spectral sequence,
with total degree `p + q` and differential degree `(r, 1 - r)`. -/
def pageOneData :
    Abelian.SpectralObject.SpectralSequenceDataCore ℤ
      (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 where
  deg pq := pq.1 + pq.2
  i₀ r pq hr := -pq.1 - r
  i₁ pq := -pq.1 - 1
  i₂ pq := -pq.1
  i₃ r pq hr := -pq.1 + r - 1
  le₀₁ r pq hr := by lia
  le₁₂ pq := by lia
  le₂₃ r pq hr := by lia
  hc := by rintro r pq _ rfl hr; dsimp; lia
  hc₀₂ := by rintro r pq _ rfl hr; dsimp; lia
  hc₁₃ := by rintro r pq _ rfl hr; dsimp; lia
  antitone_i₀ r r' pq hr hrr' := by lia
  monotone_i₃ r r' pq hr hrr' := by lia
  i₀_prev := by rintro r r' pq _ rfl hrr' hr; dsimp; lia +mbtc
  i₃_next := by rintro r r' pq _ rfl hrr' hr; dsimp; lia +mbtc

/-- Integer page shapes have both predecessors and successors, so there are no
boundary conditions for constructing their spectral sequence. -/
instance hasSpectralSequence (K : FilteredComplex C) :
    (spectralObject K).HasSpectralSequence pageOneData where
  isZero_H_obj_mk₁_i₀_le r r' pq hpq n hn hrr' hr := by
    exact False.elim (hpq _ rfl)
  isZero_H_obj_mk₁_i₃_le r r' pq hpq n hn hrr' hr := by
    exact False.elim (hpq (pq - (r, 1 - r)) (by simp))

/-- The cohomological spectral sequence of a filtered cochain complex, starting at E1. -/
def sequence (K : FilteredComplex C) : CohomologicalSpectralSequence C 1 :=
  (spectralObject K).spectralSequence pageOneData

/-- The first page in bidegree `(p,q)` is isomorphic to degree `p+q` cohomology
of the `p`th graded-piece complex. -/
theorem pageOne_isomorphic (K : FilteredComplex C) (p q : ℤ) :
    IsIsomorphic (((sequence K).page 1 le_rfl).X (p, q))
      ((K.gradedPiece p).homology (p + q)) := sorry

/-! ## The explicit spectral sequence starting at page zero -/

/-- Equality of the target quotient for a differential of bidegree `(r, 1-r)`. -/
theorem quotient_target_eq (K : FilteredComplex C) (r : ℤ) (hr : 0 ≤ r)
    (i j : ℤ × ℤ) (h : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel i j) :
    Page.Representative.quotient K r.toNat (i.1 + i.2 + 1) (i.1 + r.toNat) =
      Page.Representative.quotient K r.toNat (j.1 + j.2) j.1 := by
  have h' : i + (r, 1 - r) = j := h
  have hp := congrArg _root_.Prod.fst h'
  have hq := congrArg _root_.Prod.snd h'
  dsimp at hp hq
  congr 1 <;> omega

/-- The page differential is induced by the raw filtered-complex differential on strict
cycles, and is zero away from the page shape. -/
def pageDifferential (K : FilteredComplex C) (r : ℤ) (hr : 0 ≤ r) (i j : ℤ × ℤ) :
    Page.Representative.quotient K r.toNat (i.1 + i.2) i.1 ⟶
      Page.Representative.quotient K r.toNat (j.1 + j.2) j.1 :=
  if h : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel i j then
    Page.Representative.differential K r.toNat (i.1 + i.2) i.1 ≫
      eqToHom (quotient_target_eq K r hr i j h)
  else 0

/-- The page-shape target equality with a natural page index, before degree transport. -/
theorem quotient_target_eq_nat (K : FilteredComplex C) (r : ℕ) (i j : ℤ × ℤ)
    (h : (ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)).Rel i j) :
    Page.Representative.quotient K r (i.1 + i.2 + 1) (i.1 + r) =
      Page.Representative.quotient K r (j.1 + j.2) j.1 := by
  simpa only [Int.toNat_natCast] using quotient_target_eq K r (by omega) i j h

/-- Normalize a natural page index before computing a nonzero-shaped differential. -/
theorem pageDifferential_nat (K : FilteredComplex C) (r : ℕ) (i j : ℤ × ℤ)
    (h : (ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)).Rel i j) :
    pageDifferential K r (by omega) i j =
      Page.Representative.differential K r (i.1 + i.2) i.1 ≫
        eqToHom (quotient_target_eq_nat K r i j h) := by
  rw [pageDifferential, dif_pos h]
  simp only [Int.toNat_natCast]

/-- Two successive quotient differentials vanish, as follows from `K.d ≫ K.d = 0`. -/
theorem pageDifferential_comp (K : FilteredComplex C) (r : ℤ) (hr : 0 ≤ r)
    (i j k : ℤ × ℤ) :
    pageDifferential K r hr i j ≫ pageDifferential K r hr j k = 0 := by
  classical
  unfold pageDifferential
  split_ifs with hij hjk hjk
  · have hij' : i + (r, 1 - r) = j := hij
    have hp := congrArg _root_.Prod.fst hij'
    have hq := congrArg _root_.Prod.snd hij'
    dsimp at hp hq
    have hn : i.1 + i.2 + 1 = j.1 + j.2 := by omega
    have hpr : i.1 + (r.toNat : ℤ) = j.1 := by omega
    rw [Category.assoc, Page.Representative.differential_reindex_assoc K r.toNat
      (i.1 + i.2 + 1) (i.1 + r.toNat) (j.1 + j.2) j.1 hn hpr,
      ← Category.assoc, Page.Representative.differential_comp, zero_comp]
  all_goals simp

/-- Every finite page is the actual explicit `Zᵣ/(Bᵣ ∩ Zᵣ)` subquotient complex. -/
def quotientPage (K : FilteredComplex C) (r : ℤ) (hr : 0 ≤ r) :
    HomologicalComplex C (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) where
  X i := Page.Representative.quotient K r.toNat (i.1 + i.2) i.1
  d := pageDifferential K r hr
  shape i j h := dif_neg h
  d_comp_d' i j k _ _ := pageDifferential_comp K r hr i j k

/-- The successor-cycle inclusion follows directly from the decreasing filtration. -/
theorem successorCycle_le_cycle (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Page.Representative.strictCycle K (r + 1) n p ≤
      Page.Representative.cycle K r n p := by
  apply le_trans (b := Page.Representative.strictCycle K r n p)
  · apply inf_le_inf_left
    apply (Subobject.pullback (K.d n (n + 1)).hom).monotone
    exact (K.X (n + 1)).filtration.stage_mono (by omega)
  · exact _root_.le_sup_left

/-- A strict successor cycle gives a class on the current quotient page. -/
def successorToPage (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    (Page.Representative.strictCycle K (r + 1) (p + q) p : C) ⟶
      (quotientPage K r (by omega)).X (p, q) :=
  Subobject.ofLE _ _ (successorCycle_le_cycle K r (p + q) p) ≫
    Page.Representative.toQuotient K r (p + q) p ≫
    eqToHom (by simp only [quotientPage, Int.toNat_natCast])

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
/-- Successor representatives are cycles for the actual quotient-page differential. -/
theorem successorToPage_comp_d (K : FilteredComplex C) (r : ℕ) (p q : ℤ) (j : ℤ × ℤ) :
    successorToPage K r p q ≫ (quotientPage K r (by omega)).d (p, q) j = 0 := by
  classical
  dsimp only [successorToPage, quotientPage]
  simp only [Int.toNat_natCast, eqToHom_refl, Category.comp_id]
  by_cases h : (ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)).Rel (p, q) j
  · rw [pageDifferential_nat K r (p, q) j h]
    have hz := Page.Representative.successor_comp_differential K r (p + q) p
      (successorCycle_le_cycle K r (p + q) p)
    simpa only [successorToPage, quotientPage, Int.toNat_natCast, eqToHom_refl,
      Category.comp_id, Category.assoc, zero_comp] using
      congrArg (fun t ↦ t ≫ eqToHom (quotient_target_eq_nat K r (p, q) j h)) hz
  · rw [pageDifferential, dif_neg h, comp_zero]

/-- The homology class of a strict successor cycle on the current quotient page. -/
def successorToHomology (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    (Page.Representative.strictCycle K (r + 1) (p + q) p : C) ⟶
      (quotientPage K r (by omega)).homology (p, q) :=
  (quotientPage K r (by omega)).liftCycles (successorToPage K r p q) _ rfl
      (successorToPage_comp_d K r p q _) ≫
    (quotientPage K r (by omega)).homologyπ (p, q)

set_option backward.isDefEq.respectTransparency false in
/-- Strict successor representatives cover the current page homology. The proof lifts along
genuine epimorphisms and adjusts a strict cycle by a filtration-negligible representative. -/
theorem successorToHomology_epi (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    Epi (successorToHomology K r p q) := by
  let E := quotientPage K r (by omega)
  letI := Page.Representative.strictToQuotient_epi K r (p + q) p
  apply (CategoryTheory.epi_iff_surjective_up_to_refinements _).mpr
  intro T y
  obtain ⟨A, π, hπ, z, hz⟩ := CategoryTheory.surjective_up_to_refinements_of_epi
    (E.homologyπ (p, q)) y
  letI := hπ
  obtain ⟨B, σ, hσ, x, hx⟩ := CategoryTheory.surjective_up_to_refinements_of_epi
    (Page.Representative.strictToQuotient K r (p + q) p) (z ≫ E.iCycles (p, q))
  letI := hσ
  let j : ℤ × ℤ := (p + r, q + 1 - r)
  have hj : (ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)).Rel (p, q) j := by
    change (p, q) + ((r : ℤ), 1 - (r : ℤ)) = j
    ext <;> dsimp [j] <;> omega
  have hxd : x ≫ Page.Representative.strictD K r (p + q) p = 0 := by
    rw [← Page.Representative.strictToQuotient_differential, ← Category.assoc]
    apply (cancel_mono (eqToHom (quotient_target_eq_nat K r (p, q) j hj))).1
    rw [zero_comp, Category.assoc, ← pageDifferential_nat K r (p, q) j hj, ← hx]
    change (σ ≫ z ≫ E.iCycles (p, q)) ≫ E.d (p, q) j = 0
    simp only [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
  obtain ⟨B', τ, hτ, w, hw⟩ := Page.Representative.successor_refinement K r (p + q) p
    (successorCycle_le_cycle K r (p + q) p) x hxd
  letI := hτ
  have hw' : (τ ≫ σ) ≫ z ≫ E.iCycles (p, q) = w ≫ successorToPage K r p q := by
    simp only [Category.assoc]
    rw [hx]
    simpa only [successorToPage, quotientPage, Int.toNat_natCast, eqToHom_refl,
      Category.comp_id, Category.assoc] using hw
  have hc : (τ ≫ σ) ≫ z = w ≫
      E.liftCycles (successorToPage K r p q) _ rfl (successorToPage_comp_d K r p q _) := by
    apply (cancel_mono (E.iCycles (p, q))).1
    simpa only [Category.assoc, HomologicalComplex.liftCycles_i] using hw'
  refine ⟨B', (τ ≫ σ) ≫ π, inferInstance, w, ?_⟩
  rw [Category.assoc, hz, ← Category.assoc, hc]
  simp only [successorToHomology, E, Category.assoc]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A successor representative that is zero in current-page homology is zero in the
successor quotient. Incoming representatives account for the new boundary relations. -/
theorem kernel_successorToHomology_comp_strictToQuotient
    (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    kernel.ι (successorToHomology K r p q) ≫
      Page.Representative.strictToQuotient K (r + 1) (p + q) p = 0 := by
  let E := quotientPage K r (by omega)
  let c := ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)
  let k := kernel.ι (successorToHomology K r p q)
  let L := E.liftCycles (successorToPage K r p q) _ rfl (successorToPage_comp_d K r p q _)
  have hz : (k ≫ L) ≫ (E.sc (p, q)).homologyπ = 0 := by
    rw [Category.assoc]
    exact kernel.condition (successorToHomology K r p q)
  obtain ⟨A, π, hπ, a, ha⟩ :=
    ((E.sc (p, q)).comp_homologyπ_eq_zero_iff_up_to_refinements (k ≫ L)).mp hz
  letI := hπ
  let i : ℤ × ℤ := (p - r, q + r - 1)
  have hi : c.Rel i (p, q) := by
    change (p - (r : ℤ), q + (r : ℤ) - 1) + ((r : ℤ), 1 - (r : ℤ)) = (p, q)
    ext <;> dsimp <;> omega
  have hprev : c.prev (p, q) = i := c.prev_eq' hi
  let a' := a ≫ (E.XIsoOfEq hprev).hom
  have ha' : π ≫ k ≫ successorToPage K r p q = a' ≫ E.d i (p, q) := by
    have ht := congrArg (fun t ↦ t ≫ E.iCycles (p, q)) ha
    have hd : a' ≫ E.d i (p, q) = a ≫ E.d (c.prev (p, q)) (p, q) := by
      simp only [a', Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d]
    rw [hd]
    have hto : (E.sc (p, q)).toCycles ≫ E.iCycles (p, q) =
        E.d (c.prev (p, q)) (p, q) := (E.sc (p, q)).toCycles_i
    simpa only [Category.assoc, L, HomologicalComplex.liftCycles_i, hto] using ht
  letI := Page.Representative.strictToQuotient_epi K r (i.1 + i.2) i.1
  obtain ⟨B, σ, hσ, b, hb⟩ := CategoryTheory.surjective_up_to_refinements_of_epi
    (Page.Representative.strictToQuotient K r (i.1 + i.2) i.1) a'
  letI := hσ
  have hn : i.1 + i.2 + 1 = p + q := by dsimp [i]; omega
  have hp : i.1 + (r : ℤ) = p := by dsimp [i]; omega
  let f := (Page.Representative.strictCycle K r (i.1 + i.2 + 1) (i.1 + r)).factorThru
    ((Page.Representative.strictCycle K r (i.1 + i.2) i.1).arrow ≫
      (K.d (i.1 + i.2) (i.1 + i.2 + 1)).hom)
    (Page.Representative.d_factors K r (i.1 + i.2) i.1) ≫
      Subobject.ofLE _ (Page.Representative.cycle K r (i.1 + i.2 + 1) (i.1 + r))
        _root_.le_sup_left
  let t := (b ≫ f) ≫ eqToHom (by rw [hn, hp] :
    (Page.Representative.cycle K r (i.1 + i.2 + 1) (i.1 + r) : C) =
      (Page.Representative.cycle K r (p + q) p : C))
  have htB : (Page.Representative.boundary K (r + 1) (p + q) p).Factors
      (t ≫ (Page.Representative.cycle K r (p + q) p).arrow) := by
    apply Page.Representative.cycle_reindex_boundary_factors K r (r + 1)
      (i.1 + i.2 + 1) (i.1 + r) (p + q) p hn hp (b ≫ f)
    simpa only [f, Category.assoc, Subobject.ofLE_arrow, Subobject.factorThru_arrow] using
      Subobject.factors_of_factors_right b
        (Page.Representative.strict_d_factors_successor_boundary K r (i.1 + i.2) i.1)
  have htQ : t ≫ Page.Representative.toQuotient K r (p + q) p =
      (σ ≫ π) ≫ k ≫ successorToPage K r p q := by
    dsimp only [t]
    rw [Category.assoc, Page.Representative.cycle_reindex_toQuotient K r
      (i.1 + i.2 + 1) (i.1 + r) (p + q) p hn hp]
    have hbQ : b ≫ Page.Representative.strictD K r (i.1 + i.2) i.1 ≫
        eqToHom (quotient_target_eq_nat K r i (p, q) hi) =
        σ ≫ a' ≫ E.d i (p, q) := by
      rw [← Category.assoc σ a', hb]
      change _ = (b ≫ Page.Representative.strictToQuotient K r (i.1 + i.2) i.1) ≫
        pageDifferential K r (by omega) i (p, q)
      rw [pageDifferential_nat K r i (p, q) hi]
      simp only [Category.assoc, Page.Representative.strictToQuotient_differential_assoc]
    have hfQ : f ≫ Page.Representative.toQuotient K r (i.1 + i.2 + 1) (i.1 + r) =
        Page.Representative.strictD K r (i.1 + i.2) i.1 := by
      simp only [f, Page.Representative.strictD, Page.Representative.strictToQuotient,
        DecreasingFilteredObject.Hom.Page.strictCycleToQuotient, Category.assoc]
    rw [Category.assoc b f, ← Category.assoc f, hfQ, hbQ, ← ha']
    simp only [Category.assoc]
  let z := (σ ≫ π ≫ k) ≫ Subobject.ofLE _ _ (successorCycle_le_cycle K r (p + q) p) - t
  have hzQ : z ≫ Page.Representative.toQuotient K r (p + q) p = 0 := by
    dsimp only [z]
    rw [Preadditive.sub_comp, htQ]
    simp only [successorToPage, quotientPage, Int.toNat_natCast, eqToHom_refl,
      Category.comp_id, Category.assoc, sub_self]
  have hzB := Subobject.factors_of_le _ (Page.Representative.boundary_le_successor K r (p + q) p)
    (Page.Representative.comp_toQuotient_factors_boundary K r (p + q) p z hzQ)
  have hkB : (Page.Representative.boundary K (r + 1) (p + q) p).Factors
      ((σ ≫ π ≫ k) ≫ (Page.Representative.strictCycle K (r + 1) (p + q) p).arrow) := by
    have hs := Page.Representative.factors_add _ hzB htB
    simpa only [z, Preadditive.sub_comp, Category.assoc, Subobject.ofLE_arrow,
      sub_add_cancel] using hs
  apply (cancel_epi (σ ≫ π)).1
  rw [comp_zero]
  simpa only [Category.assoc] using
    Page.Representative.comp_strictToQuotient_eq_zero K (r + 1) (p + q) p (σ ≫ π ≫ k) hkB

set_option backward.isDefEq.respectTransparency false in
/-- The successor homology class kills precisely the relations needed for descent. -/
theorem kernel_strictToQuotient_comp_successorToHomology
    (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    kernel.ι (Page.Representative.strictToQuotient K (r + 1) (p + q) p) ≫
      successorToHomology K r p q = 0 := by
  let E := quotientPage K r (by omega)
  let k := kernel.ι (Page.Representative.strictToQuotient K (r + 1) (p + q) p)
  let i : ℤ × ℤ := (p - r, q + r - 1)
  have hi : (ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)).Rel i (p, q) := by
    change (p - (r : ℤ), q + (r : ℤ) - 1) + ((r : ℤ), 1 - (r : ℤ)) = (p, q)
    ext <;> dsimp <;> omega
  have hn : i.1 + i.2 + 1 = p + q := by dsimp [i]; omega
  have hp : i.1 + (r : ℤ) = p := by dsimp [i]; omega
  let f₀ := k ≫ Subobject.ofLE _ _ (successorCycle_le_cycle K r (p + q) p)
  let f := f₀ ≫ eqToHom (by rw [hn, hp] :
    (Page.Representative.cycle K r (p + q) p : C) =
      (Page.Representative.cycle K r (i.1 + i.2 + 1) (i.1 + r) : C))
  have hf : (Page.Representative.boundary K (r + 1) (i.1 + i.2 + 1) (i.1 + r)).Factors
      (f ≫ (Page.Representative.cycle K r (i.1 + i.2 + 1) (i.1 + r)).arrow) := by
    apply Page.Representative.cycle_reindex_boundary_factors K r (r + 1)
      (p + q) p (i.1 + i.2 + 1) (i.1 + r) hn.symm hp.symm f₀
    simpa only [f₀, Category.assoc, Subobject.ofLE_arrow] using
      Page.Representative.kernel_strictToQuotient_factors_boundary K (r + 1) (p + q) p
  obtain ⟨A, π, hπ, a, ha⟩ := Page.Representative.successor_boundary_refinement
    K r (i.1 + i.2) i.1 f hf
  letI := hπ
  have hfQ : f ≫ Page.Representative.toQuotient K r (i.1 + i.2 + 1) (i.1 + r) ≫
      eqToHom (quotient_target_eq_nat K r i (p, q) hi) = k ≫ successorToPage K r p q := by
    dsimp only [f, successorToPage, quotientPage]
    simp only [Int.toNat_natCast, eqToHom_refl, Category.comp_id]
    rw [Category.assoc, Page.Representative.cycle_reindex_toQuotient_assoc K r
      (p + q) p (i.1 + i.2 + 1) (i.1 + r) hn.symm hp.symm]
    simp only [f₀, eqToHom_refl, Category.comp_id, Category.assoc, eqToHom_trans]
  let aQ : A ⟶ E.X i := a ≫ Page.Representative.strictToQuotient K r (i.1 + i.2) i.1
  have haQ : (π ≫ k) ≫ successorToPage K r p q = aQ ≫ E.d i (p, q) := by
    have ht := congrArg (fun s ↦ s ≫ eqToHom (quotient_target_eq_nat K r i (p, q) hi)) ha
    simp only [Category.assoc, hfQ] at ht
    rw [Category.assoc, ht]
    change _ = (a ≫ Page.Representative.strictToQuotient K r (i.1 + i.2) i.1) ≫
      pageDifferential K r (by omega) i (p, q)
    rw [pageDifferential_nat K r i (p, q) hi]
    simp only [Category.assoc, Page.Representative.strictToQuotient_differential_assoc]
  let L := E.liftCycles (successorToPage K r p q) _ rfl (successorToPage_comp_d K r p q _)
  have hc : (π ≫ k) ≫ L = aQ ≫ E.toCycles i (p, q) := by
    apply (cancel_mono (E.iCycles (p, q))).1
    simpa only [Category.assoc, L, HomologicalComplex.liftCycles_i,
      HomologicalComplex.toCycles_i] using haQ
  apply (cancel_epi π).1
  rw [comp_zero]
  change π ≫ k ≫ (L ≫ E.homologyπ (p, q)) = 0
  rw [← Category.assoc, ← Category.assoc, hc, Category.assoc,
    HomologicalComplex.toCycles_comp_homologyπ, comp_zero]

/-- The specified canonical comparison from the next explicit quotient to the current
page homology, defined by sending a strict successor representative to its homology class. -/
def successorComparison (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    Page.Representative.quotient K (r + 1) (p + q) p ⟶
      (quotientPage K r (by omega)).homology (p, q) :=
  letI := Page.Representative.strictToQuotient_epi K (r + 1) (p + q) p
  Page.Representative.descEpi (Page.Representative.strictToQuotient K (r + 1) (p + q) p)
    (successorToHomology K r p q)
    (kernel_strictToQuotient_comp_successorToHomology K r p q)

/-- The successor comparison sends each strict representative to its specified homology
class. This computation follows directly from descent along the quotient cover. -/
@[reassoc]
theorem strictToQuotient_successorComparison (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    Page.Representative.strictToQuotient K (r + 1) (p + q) p ≫
        successorComparison K r p q =
      successorToHomology K r p q := by
  letI := Page.Representative.strictToQuotient_epi K (r + 1) (p + q) p
  exact Page.Representative.comp_descEpi _ _ _

/-- Descend the next-page class along the genuine strict-cycle cover of page homology.
This specifies the inverse on representatives without using an invertibility certificate. -/
def successorComparisonInverse (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    (quotientPage K r (by omega)).homology (p, q) ⟶
      Page.Representative.quotient K (r + 1) (p + q) p :=
  letI := successorToHomology_epi K r p q
  Page.Representative.descEpi (successorToHomology K r p q)
    (Page.Representative.strictToQuotient K (r + 1) (p + q) p)
    (kernel_successorToHomology_comp_strictToQuotient K r p q)

/-- The inverse takes the homology class of a strict successor cycle to its next-page class. -/
@[reassoc]
theorem successorToHomology_comp_successorComparisonInverse
    (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    successorToHomology K r p q ≫ successorComparisonInverse K r p q =
      Page.Representative.strictToQuotient K (r + 1) (p + q) p := by
  letI := successorToHomology_epi K r p q
  exact Page.Representative.comp_descEpi _ _ _

/-- The representative comparison followed by the explicit inverse fixes the next page. -/
theorem successorComparison_comp_inverse (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    successorComparison K r p q ≫ successorComparisonInverse K r p q = 𝟙 _ := by
  letI := Page.Representative.strictToQuotient_epi K (r + 1) (p + q) p
  apply (cancel_epi (Page.Representative.strictToQuotient K (r + 1) (p + q) p)).1
  rw [← Category.assoc, strictToQuotient_successorComparison,
    successorToHomology_comp_successorComparisonInverse, Category.comp_id]

/-- The explicit inverse followed by the representative comparison fixes page homology. -/
theorem successorComparisonInverse_comp (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    successorComparisonInverse K r p q ≫ successorComparison K r p q = 𝟙 _ := by
  letI := successorToHomology_epi K r p q
  apply (cancel_epi (successorToHomology K r p q)).1
  rw [← Category.assoc, successorToHomology_comp_successorComparisonInverse,
    strictToQuotient_successorComparison, Category.comp_id]

/-- The specified representative-class comparison is invertible by its explicit inverse. -/
theorem successorComparison_isIso (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    IsIso (successorComparison K r p q) :=
  ⟨⟨successorComparisonInverse K r p q, successorComparison_comp_inverse K r p q,
    successorComparisonInverse_comp K r p q⟩⟩

/-- The canonical transition from page homology to the next explicit quotient. -/
def successorIso (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    (quotientPage K r (by omega)).homology (p, q) ≅
      Page.Representative.quotient K (r + 1) (p + q) p :=
  { hom := successorComparisonInverse K r p q
    inv := successorComparison K r p q
    hom_inv_id := successorComparisonInverse_comp K r p q
    inv_hom_id := successorComparison_comp_inverse K r p q }

/-- The cohomological spectral sequence starting at E₀, with actual subquotient pages and
canonical representative-class transitions. The E₁-starting `sequence` above is retained. -/
def sequenceFromZero (K : FilteredComplex C) : CohomologicalSpectralSequence C 0 where
  page r hr := quotientPage K r hr
  iso r r' pq hrr' hr := by
    cases r with
    | ofNat n =>
      have hn : r'.toNat = n + 1 := by
        rw [← hrr']
        change (Int.ofNat (n + 1)).toNat = n + 1
        rfl
      exact successorIso K n pq.1 pq.2 ≪≫
        eqToIso (congrArg
          (fun t : ℕ ↦ Page.Representative.quotient K t (pq.1 + pq.2) pq.1) hn.symm)
    | negSucc n => omega

/-- The page presentation consists solely of index reidentifications of the same quotients. -/
def quotientPageIso (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    ((sequenceFromZero K).page r).X (p, n - p) ≅
      Page.Representative.quotient K r n p :=
  eqToIso (by dsimp [sequenceFromZero, quotientPage]; congr 1 <;> omega)

/-- The all-page presentation represents the raw differential on strict cycles. -/
theorem quotientPageIso_isRepresentation (K : FilteredComplex C) :
    Page.IsRepresentation K (sequenceFromZero K) (quotientPageIso K) := by
  intro r n p
  have h : (ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)).Rel
      (p, n - p) (p + r, n + 1 - (p + r)) := by
    change (p, n - p) + ((r : ℤ), 1 - (r : ℤ)) = _
    ext <;> dsimp <;> omega
  have hd : Page.Differential.transport K (sequenceFromZero K) (quotientPageIso K) r n p =
      Page.Representative.differential K r n p := by
    dsimp [Page.Differential.transport, quotientPageIso, sequenceFromZero, quotientPage]
    rw [pageDifferential, dif_pos h]
    simp only [Int.toNat_natCast, Category.assoc]
    rw [Page.Representative.differential_reindex_assoc K r n p (p + (n - p)) p
      (by omega) rfl]
    simp
  rw [hd]
  exact Page.Representative.differential_isRepresented K r n p

/-- The concrete all-page presentation of the E₀-starting construction. -/
def presentationFromZero (K : FilteredComplex C) : Page.Presentation K (sequenceFromZero K) where
  pageIso := quotientPageIso K
  isRepresentation := quotientPageIso_isRepresentation K

/-- At page zero filtration preservation makes the cycle representative the full stage. -/
theorem zeroCycle_eq_stage (K : FilteredComplex C) (n p : ℤ) :
    Page.Representative.cycle K 0 n p = (K.X n).filtration.stage p := by
  have h : (K.X n).filtration.stage p ≤
      (Subobject.pullback (K.d n (n + 1)).hom).obj ((K.X (n + 1)).filtration.stage p) :=
    Subobject.le_of_factors (pullback_factors _ _ _ ((K.d n (n + 1)).preserves p))
  change ((K.X n).filtration.stage p ⊓
    (Subobject.pullback (K.d n (n + 1)).hom).obj ((K.X (n + 1)).filtration.stage (p + ↑(0 : ℕ)))) ⊔
      (K.X n).filtration.stage (p + 1) = _
  simp only [Nat.cast_zero, add_zero, inf_eq_left.mpr h,
    sup_eq_left.mpr ((K.X n).filtration.stage_mono (by omega : p ≤ p + 1))]

/-- At page zero the boundary representative is precisely the next filtration stage. -/
theorem zeroBoundary_eq_stage (K : FilteredComplex C) (n p : ℤ) :
    Page.Representative.boundary K 0 n p = (K.X n).filtration.stage (p + 1) := by
  have hi : imageSubobject (((K.X (n - 1)).filtration.stage (p + 1)).arrow ≫
      (K.d (n - 1) n).hom) ≤ (K.X n).filtration.stage (p + 1) :=
    imageSubobject_le _ ((K.d (n - 1) n).stageMap (p + 1))
      (DecreasingFilteredObject.Hom.stageMap_arrow _ _)
  change ((K.X n).filtration.stage p ⊓
    imageSubobject (((K.X (n - 1)).filtration.stage (p - ↑(0 : ℕ) + 1)).arrow ≫
      (K.d (n - 1) n).hom)) ⊔ (K.X n).filtration.stage (p + 1) = _
  rw [show p - ((0 : ℕ) : ℤ) + 1 = p + 1 by omega]
  exact sup_eq_right.mpr (_root_.inf_le_right.trans hi)

/-- Replacing a subobject by an equal one transports its inclusion cokernel. -/
theorem cokernelOfLE_congr {X : C} (A B D : Subobject X)
    (hA : A ≤ D) (hB : B ≤ D) (hAB : A = B) :
    cokernel (Subobject.ofLE A D hA) = cokernel (Subobject.ofLE B D hB) := by
  subst B
  rfl

/-- The zeroth quotient is the same canonical cokernel as the graded piece. -/
theorem zeroQuotient_eq_cokernel (K : FilteredComplex C) (n p : ℤ) :
    Page.Representative.quotient K 0 n p = cokernel ((K.X n).filtration.succInclusion p) := by
  change Subobject.intersectionQuotient
    (Page.Representative.boundary K 0 n p) (Page.Representative.cycle K 0 n p) = _
  rw [zeroBoundary_eq_stage, zeroCycle_eq_stage]
  unfold Subobject.intersectionQuotient
  exact cokernelOfLE_congr _ _ _ _ _
    (inf_eq_left.mpr ((K.X n).filtration.stage_mono (by omega : p ≤ p + 1)))

/-- Cokernel projections respect equality of their source subobjects. -/
theorem cokernelOfLE_congr_π {X : C} (A B D : Subobject X)
    (hA : A ≤ D) (hB : B ≤ D) (hAB : A = B) :
    cokernel.π (Subobject.ofLE A D hA) ≫
        eqToHom (cokernelOfLE_congr A B D hA hB hAB) =
      cokernel.π (Subobject.ofLE B D hB) := by
  subst B
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The projection of an intersection quotient agrees with the inclusion cokernel
when its numerator and denominator are identified. -/
theorem intersectionQuotient_projection_of_eq {X : C} (B Z T S : Subobject X)
    (hB : B = T) (hZ : Z = S) (hTS : T ≤ S)
    (hQ : Subobject.intersectionQuotient B Z = cokernel (Subobject.ofLE T S hTS)) :
    Subobject.ofLE S Z (by rw [hZ]) ≫ Subobject.IntersectionQuotient.π B Z ≫
        eqToHom hQ = cokernel.π (Subobject.ofLE T S hTS) := by
  subst T
  subst Z
  simpa only [Subobject.ofLE_refl, Category.id_comp] using
    cokernelOfLE_congr_π (B ⊓ S) B S _root_.inf_le_right hTS (inf_eq_left.mpr hTS)

set_option backward.isDefEq.respectTransparency false in
/-- Projection compatibility also holds after restricting the numerator. -/
theorem intersectionQuotient_projection_ofLE {X : C} (B Z T S V : Subobject X)
    (hB : B = T) (hZ : Z = S) (hTS : T ≤ S) (hVZ : V ≤ Z) (hVS : V ≤ S)
    (hQ : Subobject.intersectionQuotient B Z = cokernel (Subobject.ofLE T S hTS)) :
    Subobject.ofLE V Z hVZ ≫ Subobject.IntersectionQuotient.π B Z ≫
        eqToHom hQ = Subobject.ofLE V S hVS ≫ cokernel.π (Subobject.ofLE T S hTS) := by
  subst T
  subst Z
  rw [cokernelOfLE_congr_π (B ⊓ S) B S _root_.inf_le_right hTS
    (inf_eq_left.mpr hTS)]

set_option backward.isDefEq.respectTransparency false in
/-- The strict zero-page projection is the ordinary graded projection restricted
from the filtration stage. -/
theorem strictToQuotient_zero_comp (K : FilteredComplex C) (n p : ℤ) :
    Page.Representative.strictToQuotient K 0 n p ≫
        eqToHom (zeroQuotient_eq_cokernel K n p) =
      Subobject.ofLE (Page.Representative.strictCycle K 0 n p)
        ((K.X n).filtration.stage p) _root_.inf_le_left ≫
        cokernel.π ((K.X n).filtration.succInclusion p) := by
  exact (Category.assoc _ _ _).trans
    (intersectionQuotient_projection_ofLE _ _ _ _ (Page.Representative.strictCycle K 0 n p)
      (zeroBoundary_eq_stage K n p) (zeroCycle_eq_stage K n p)
      ((K.X n).filtration.stage_mono (by omega : p ≤ p + 1))
      _root_.le_sup_left _root_.inf_le_left (zeroQuotient_eq_cokernel K n p))

set_option backward.isDefEq.respectTransparency false in
/-- A strict differential representative commutes with the graded projection,
including transport of its target filtration index. -/
theorem strictMap_zero_comp_projection (K : FilteredComplex C) (n p t : ℤ)
    (ht : t = p)
    (hf : (Page.Representative.strictCycle K 0 (n + 1) t).Factors
      ((Page.Representative.strictCycle K 0 n p).arrow ≫ (K.d n (n + 1)).hom)) :
    (Page.Representative.strictCycle K 0 (n + 1) t).factorThru _ hf ≫
        Page.Representative.strictToQuotient K 0 (n + 1) t ≫
        eqToHom (by subst t; exact zeroQuotient_eq_cokernel K (n + 1) p) =
      Subobject.ofLE (Page.Representative.strictCycle K 0 n p)
        ((K.X n).filtration.stage p) _root_.inf_le_left ≫
        (K.d n (n + 1)).stageMap p ≫
        cokernel.π ((K.X (n + 1)).filtration.succInclusion p) := by
  subst t
  let f := (Page.Representative.strictCycle K 0 (n + 1) p).factorThru
    ((Page.Representative.strictCycle K 0 n p).arrow ≫ (K.d n (n + 1)).hom) hf
  have hmap : f ≫ Subobject.ofLE (Page.Representative.strictCycle K 0 (n + 1) p)
      ((K.X (n + 1)).filtration.stage p) _root_.inf_le_left =
      Subobject.ofLE (Page.Representative.strictCycle K 0 n p)
        ((K.X n).filtration.stage p) _root_.inf_le_left ≫
        (K.d n (n + 1)).stageMap p := by
    apply (cancel_mono ((K.X (n + 1)).filtration.stage p).arrow).1
    dsimp only [f]
    simp only [Category.assoc, Subobject.ofLE_arrow, Subobject.factorThru_arrow,
      DecreasingFilteredObject.Hom.stageMap_arrow]
    rw [← Category.assoc, Subobject.ofLE_arrow]
  change f ≫ Page.Representative.strictToQuotient K 0 (n + 1) p ≫ _ = _
  rw [strictToQuotient_zero_comp, ← Category.assoc f, hmap, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The strict zero-page differential becomes the restriction of the graded
projection of the original differential. -/
theorem strictD_zero_comp (K : FilteredComplex C) (n p : ℤ) :
    Page.Representative.strictD K 0 n p ≫
        eqToHom (by simpa only [Nat.cast_zero, add_zero] using
          zeroQuotient_eq_cokernel K (n + 1) p) =
      Subobject.ofLE (Page.Representative.strictCycle K 0 n p)
        ((K.X n).filtration.stage p) _root_.inf_le_left ≫
        (K.d n (n + 1)).stageMap p ≫
        cokernel.π ((K.X (n + 1)).filtration.succInclusion p) := by
  exact (Category.assoc _ _ _).trans
    (strictMap_zero_comp_projection K n p (p + ((0 : ℕ) : ℤ)) (by omega)
      (Page.Representative.d_factors K 0 n p))

set_option backward.isDefEq.respectTransparency false in
/-- On quotient projections, the zero-page differential is exactly the graded
differential. -/
theorem zeroDifferential_comm (K : FilteredComplex C) (n p : ℤ) :
    eqToHom (zeroQuotient_eq_cokernel K n p) ≫ (K.gradedPiece p).d n (n + 1) =
      Page.Representative.differential K 0 n p ≫
        eqToHom (by
          change Page.Representative.quotient K 0 (n + 1) (p + (0 : ℕ)) =
            cokernel ((K.X (n + 1)).filtration.succInclusion p)
          simpa only [Nat.cast_zero, add_zero] using
            zeroQuotient_eq_cokernel K (n + 1) p) := by
  letI := Page.Representative.strictToQuotient_epi K 0 n p
  apply (cancel_epi (Page.Representative.strictToQuotient K 0 n p)).1
  rw [← Category.assoc, strictToQuotient_zero_comp, Category.assoc]
  change _ ≫ (cokernel.π _ ≫ (K.d n (n + 1)).gradedPieceMap p) = _
  rw [DecreasingFilteredObject.Hom.gradedPieceMap, cokernel.π_desc,
    ← Category.assoc (Page.Representative.strictToQuotient K 0 n p),
    Page.Representative.strictToQuotient_differential, strictD_zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The zero-page differential comparison respects its target total degree. -/
theorem zeroDifferential_comm_reindex (K : FilteredComplex C) (n p n' : ℤ)
    (hn : n + 1 = n') :
    eqToHom (zeroQuotient_eq_cokernel K n p) ≫ (K.gradedPiece p).d n n' =
      Page.Representative.differential K 0 n p ≫
        eqToHom (by
          subst n'
          change Page.Representative.quotient K 0 (n + 1) (p + (0 : ℕ)) =
            cokernel ((K.X (n + 1)).filtration.succInclusion p)
          simpa only [Nat.cast_zero, add_zero] using
            zeroQuotient_eq_cokernel K (n + 1) p) := by
  subst n'
  exact zeroDifferential_comm K n p

set_option backward.isDefEq.respectTransparency false in
/-- The canonical graded comparison is the inverse equality transport between the
same two cokernels. -/
theorem gradedPieceToQuotient_eq (K : FilteredComplex C) (n p : ℤ) :
    Page.Zero.gradedPieceToQuotient K n p =
      eqToHom (zeroQuotient_eq_cokernel K n p).symm := by
  apply (cancel_epi (cokernel.π ((K.X n).filtration.succInclusion p))).1
  rw [Page.Zero.gradedPieceToQuotient, cokernel.π_desc]
  apply (cancel_mono (eqToHom (zeroQuotient_eq_cokernel K n p))).1
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact intersectionQuotient_projection_of_eq _ _ _ _
    (zeroBoundary_eq_stage K n p) (zeroCycle_eq_stage K n p)
    ((K.X n).filtration.stage_mono (by omega : p ≤ p + 1))
    (zeroQuotient_eq_cokernel K n p)

set_option backward.isDefEq.respectTransparency false in
/-- The specified canonical graded-piece-to-quotient morphism is invertible. -/
theorem gradedPieceToQuotient_isIso (K : FilteredComplex C) (n p : ℤ) :
    IsIso (Page.Zero.gradedPieceToQuotient K n p) := by
  rw [gradedPieceToQuotient_eq]
  infer_instance

/-- The zeroth quotient and graded piece are the same cokernel after identifying their
cycle and boundary subobjects. Both maps are explicit equality transports; no inverse is
selected using an invertibility certificate. -/
def quotientZeroIso (K : FilteredComplex C) (p q : ℤ) :
    ((sequenceFromZero K).page 0).X (p, q) ≅ (K.gradedPiece p).X (p + q) :=
  eqToIso (zeroQuotient_eq_cokernel K (p + q) p)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical zeroth comparisons commute with the graded-piece differential. -/
theorem quotientZeroIso_comm (K : FilteredComplex C) (p i j : ℤ)
    (h : (ComplexShape.up ℤ).Rel i j) :
    ((CohomologicalSpectralSequence.PageZeroColumn.xIso (sequenceFromZero K) p i) ≪≫
        quotientZeroIso K p i).hom ≫ (GradedPiece.Column.complex K p).d i j =
      ((sequenceFromZero K).pageZeroColumn p).d i j ≫
        ((CohomologicalSpectralSequence.PageZeroColumn.xIso (sequenceFromZero K) p j) ≪≫
          quotientZeroIso K p j).hom := by
  have hij : i + 1 = j := h
  subst j
  change ((CohomologicalSpectralSequence.PageZeroColumn.xIso (sequenceFromZero K) p i).hom ≫
    (quotientZeroIso K p i).hom) ≫ (K.gradedPiece p).d (p + i) (p + (i + 1)) =
    ((sequenceFromZero K).pageZeroColumn p).d i (i + 1) ≫
      (CohomologicalSpectralSequence.PageZeroColumn.xIso (sequenceFromZero K) p (i + 1)).hom ≫
      (quotientZeroIso K p (i + 1)).hom
  rw [← Category.assoc,
    ← CohomologicalSpectralSequence.PageZeroColumn.xIso_hom_d]
  simp only [Category.assoc]
  congr 1
  dsimp only [quotientZeroIso, eqToIso.hom, sequenceFromZero, quotientPage]
  have hp : (ComplexShape.up' (⟨(0 : ℤ), 1 - (0 : ℤ)⟩ : ℤ × ℤ)).Rel
      (p, i) (p, i + 1) := by
    change (p, i) + (0, 1 - 0) = (p, i + 1)
    ext <;> simp
  erw [pageDifferential_nat K 0 (p, i) (p, i + 1) hp]
  simpa only [Category.assoc, eqToHom_trans] using
    zeroDifferential_comm_reindex K (p + i) p (p + (i + 1)) (by omega)

/-- The actual page-zero column comparison obtained from the canonical quotient map. -/
def columnIsoFromZero (K : FilteredComplex C) (p : ℤ) :
    (sequenceFromZero K).pageZeroColumn p ≅ GradedPiece.Column.complex K p :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ CohomologicalSpectralSequence.PageZeroColumn.xIso (sequenceFromZero K) p q ≪≫
      quotientZeroIso K p q)
    (quotientZeroIso_comm K p)

/-- The zeroth-page graded-piece comparison of the concrete construction. -/
def comparisonFromZero (K : FilteredComplex C) : Page.Zero.Comparison K (sequenceFromZero K) where
  columnIso := columnIsoFromZero K

set_option backward.isDefEq.respectTransparency false in
/-- The canonical column comparison has exactly the required initial representative action. -/
theorem columnIsoFromZero_coherence (K : FilteredComplex C) (p q : ℤ) :
    (columnIsoFromZero K p).inv.f q ≫
        (CohomologicalSpectralSequence.PageZeroColumn.xIso (sequenceFromZero K) p q).hom ≫
        ((presentationFromZero K).entryIso 0 p q).hom =
      Page.Zero.gradedPieceToQuotient K (p + q) p := by
  rw [gradedPieceToQuotient_eq]
  change ((quotientZeroIso K p q).inv ≫
    (CohomologicalSpectralSequence.PageZeroColumn.xIso (sequenceFromZero K) p q).inv) ≫
    (CohomologicalSpectralSequence.PageZeroColumn.xIso (sequenceFromZero K) p q).hom ≫
    ((presentationFromZero K).entryIso 0 p q).hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have he : ((presentationFromZero K).entryIso 0 p q).hom =
      𝟙 (Page.Representative.quotient K 0 (p + q) p) := by
    dsimp only [presentationFromZero, Page.Presentation.entryIso, quotientPageIso,
      Iso.trans_hom, eqToIso.hom]
    erw [Iso.trans_hom, eqToIso.hom, eqToIso.hom, eqToHom_trans]
    rfl
  rw [he]
  change eqToHom (zeroQuotient_eq_cokernel K (p + q) p).symm ≫ 𝟙 _ =
    eqToHom (zeroQuotient_eq_cokernel K (p + q) p).symm
  rw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The bidegree presentation of the explicit sequence is the identity of its quotient. -/
@[simp]
theorem entryIsoFromZero_eq_refl (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    (presentationFromZero K).entryIso r p q = Iso.refl _ := by
  ext
  dsimp only [presentationFromZero, Page.Presentation.entryIso, quotientPageIso,
    Iso.trans_hom, eqToIso.hom]
  erw [Iso.trans_hom, eqToIso.hom, eqToIso.hom, eqToHom_trans]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The induced E₁ comparison sends a first-page cycle to its graded cohomology class. -/
theorem quotientPageIso_one_coherence (K : FilteredComplex C) (p q : ℤ) :
    ((presentationFromZero K).entryIso 1 p q).hom ≫
        Page.One.quotientToHomology K (p + q) p =
      (Page.One.iso (comparisonFromZero K) p q).hom := by
  let E := sequenceFromZero K
  let G := GradedPiece.Column.complex K p
  let S := Page.Representative.strictCycle K 1 (p + q) p
  let u := Subobject.ofLE S (Page.Representative.cycle K 1 (p + q) p) _root_.le_sup_left
  let z := (E.page 0).liftCycles (successorToPage K 0 p q) _ rfl
    (successorToPage_comp_d K 0 p q _)
  let e := (E.page 0).restrictionCyclesIso
    (CohomologicalSpectralSequence.PageZeroColumn.embedding p) q (q + 1)
    (CochainComplex.next ℤ q)
    (CohomologicalSpectralSequence.PageZeroColumn.embedding_f p q)
    (CohomologicalSpectralSequence.PageZeroColumn.embedding_f p (q + 1))
    (CohomologicalSpectralSequence.PageZeroColumn.page_next p q)
  let w := (z ≫ e.inv) ≫ HomologicalComplex.cyclesMap (columnIsoFromZero K p).hom q
  have hw : w ≫ G.iCycles q = u ≫ Page.One.cycleToGradedPiece K (p + q) p := by
    dsimp only [w, G, e]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
    change z ≫ ((E.page 0).restrictionCyclesIso
      (CohomologicalSpectralSequence.PageZeroColumn.embedding p) q (q + 1)
      (CochainComplex.next ℤ q)
      (CohomologicalSpectralSequence.PageZeroColumn.embedding_f p q)
      (CohomologicalSpectralSequence.PageZeroColumn.embedding_f p (q + 1))
      (CohomologicalSpectralSequence.PageZeroColumn.page_next p q)).inv ≫
      ((E.page 0).restriction
        (CohomologicalSpectralSequence.PageZeroColumn.embedding p)).iCycles q ≫
      (columnIsoFromZero K p).hom.f q = _
    erw [HomologicalComplex.restrictionCyclesIso_inv_iCycles_assoc]
    change z ≫ (E.page 0).iCycles (p, q) ≫
      (CohomologicalSpectralSequence.PageZeroColumn.xIso E p q).inv ≫
      (columnIsoFromZero K p).hom.f q = _
    change z ≫ (E.page 0).iCycles (p, q) ≫
      (CohomologicalSpectralSequence.PageZeroColumn.xIso E p q).inv ≫
      ((CohomologicalSpectralSequence.PageZeroColumn.xIso E p q).hom ≫
        (quotientZeroIso K p q).hom) = _
    simp only [Iso.inv_hom_id_assoc]
    erw [← Category.assoc, HomologicalComplex.liftCycles_i]
    simp only [successorToPage, quotientPage, Int.toNat_natCast, eqToHom_refl,
      Category.comp_id, quotientZeroIso, eqToIso.hom]
    change (Subobject.ofLE S (Page.Representative.cycle K 0 (p + q) p) _ ≫
      Page.Representative.toQuotient K 0 (p + q) p) ≫
      eqToHom (zeroQuotient_eq_cokernel K (p + q) p) = _
    rw [Category.assoc, intersectionQuotient_projection_ofLE _ _ _ _ S
      (zeroBoundary_eq_stage K (p + q) p) (zeroCycle_eq_stage K (p + q) p)
      ((K.X (p + q)).filtration.stage_mono (by omega : p ≤ p + 1))
      (successorCycle_le_cycle K 0 (p + q) p) _root_.inf_le_left
      (zeroQuotient_eq_cokernel K (p + q) p)]
    dsimp only [u, Page.One.cycleToGradedPiece]
    rw [← Category.assoc, Subobject.ofLE_comp_ofLE] <;> rfl
  have hi : ((sequenceFromZero K).iso 0 1 (p, q)).inv =
      successorComparison K 0 p q := by
    change (𝟙 (Page.Representative.quotient K 1 (p + q) p)) ≫
      successorComparison K 0 p q = _
    rw [Category.id_comp]
  letI := Page.Representative.strictToQuotient_epi K 1 (p + q) p
  rw [entryIsoFromZero_eq_refl, Iso.refl_hom]
  change (𝟙 (Page.Representative.quotient K 1 (p + q) p)) ≫
    Page.One.quotientToHomology K (p + q) p = _
  rw [Category.id_comp]
  apply (cancel_epi (Page.Representative.strictToQuotient K 1 (p + q) p)).1
  have hleft : Page.Representative.strictToQuotient K 1 (p + q) p ≫
      Page.One.quotientToHomology K (p + q) p =
      u ≫ Page.One.cycleToHomology K (p + q) p := by
    change (u ≫ Page.Representative.toQuotient K 1 (p + q) p) ≫ _ = _
    change (u ≫ cokernel.π _) ≫ cokernel.desc _ _ _ = _
    rw [Category.assoc, cokernel.π_desc]
  rw [hleft]
  change u ≫ Page.One.cycleToHomology K (p + q) p =
    Page.Representative.strictToQuotient K 1 (p + q) p ≫
      ((E.iso 0 1 (p, q)).inv ≫
        (CohomologicalSpectralSequence.PageZeroColumn.homologyIso E p q).inv ≫
        HomologicalComplex.homologyMap (columnIsoFromZero K p).hom q ≫
        (GradedPiece.Column.homologyIso K p q).hom)
  erw [hi, ← Category.assoc (Page.Representative.strictToQuotient K 1 (p + q) p),
    strictToQuotient_successorComparison]
  change u ≫ Page.One.cycleToHomology K (p + q) p =
    (z ≫ (E.page 0).homologyπ (p, q)) ≫
      (CohomologicalSpectralSequence.PageZeroColumn.homologyIso E p q).inv ≫
      HomologicalComplex.homologyMap (columnIsoFromZero K p).hom q ≫
      (GradedPiece.Column.homologyIso K p q).hom
  dsimp only [CohomologicalSpectralSequence.PageZeroColumn.homologyIso]
  simp only [Category.assoc]
  erw [HomologicalComplex.homologyπ_restrictionHomologyIso_inv_assoc,
    HomologicalComplex.homologyπ_naturality_assoc]
  simp only [← Category.assoc]
  change u ≫ Page.One.cycleToHomology K (p + q) p =
    (w ≫ G.homologyπ q) ≫ (GradedPiece.Column.homologyIso K p q).hom
  let a := G.homologyIsoSc' (q - 1) q (q + 1)
    (CochainComplex.prev ℤ q) (CochainComplex.next ℤ q)
  let b := (K.gradedPiece p).homologyIsoSc' (p + (q - 1)) (p + q) (p + (q + 1))
    (ComplexShape.prev_eq' _ (GradedPiece.Column.prev_rel p q))
    (ComplexShape.next_eq' _ (GradedPiece.Column.next_rel p q))
  change u ≫ Page.One.cycleToHomology K (p + q) p =
    (w ≫ G.homologyπ q) ≫
      (a.hom ≫ ShortComplex.homologyMap (GradedPiece.Column.scIso K p q).hom ≫ b.inv)
  dsimp only [a, b]
  simp only [Category.assoc]
  erw [HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    ShortComplex.homologyπ_naturality_assoc,
    HomologicalComplex.π_homologyIsoSc'_inv]
  dsimp only [Page.One.cycleToHomology]
  simp only [← Category.assoc]
  congr 1
  apply (cancel_mono ((K.gradedPiece p).iCycles (p + q))).1
  simp only [Category.assoc, HomologicalComplex.liftCycles_i,
    HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  erw [ShortComplex.cyclesMap_i (GradedPiece.Column.scIso K p q).hom,
    HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]
  change u ≫ Page.One.cycleToGradedPiece K (p + q) p =
    w ≫ G.iCycles q ≫ 𝟙 (G.X q)
  rw [Category.comp_id]
  exact hw.symm

set_option backward.isDefEq.respectTransparency false in
/-- Every transition preserves strict successor representative classes. -/
theorem successorIso_coherence (K : FilteredComplex C) (r : ℕ) (p q : ℤ) :
    (presentationFromZero K).successorCycleToHomology r p q ≫
        ((sequenceFromZero K).iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, q)).hom ≫
        ((presentationFromZero K).entryIso (r + 1) p q).hom =
      DecreasingFilteredObject.Hom.Page.strictCycleToQuotient
        (K.d (p + q - 1) (p + q)) (K.d (p + q) (p + q + 1)) (r + 1) p := by
  have hp : (presentationFromZero K).successorCycleToPage r p q =
      successorToPage K r p q := by
    dsimp only [Page.Presentation.successorCycleToPage]
    erw [entryIsoFromZero_eq_refl]
    simp only [Iso.refl_inv]
    change Subobject.ofLE _ _ _ ≫ Page.Representative.toQuotient K r (p + q) p ≫
      (𝟙 (Page.Representative.quotient K r (p + q) p)) = _
    rw [Category.comp_id]
    simp only [successorToPage, quotientPage, Int.toNat_natCast,
      eqToHom_refl, Category.comp_id]
  have hc : (presentationFromZero K).successorCycleToHomology r p q =
      successorToHomology K r p q := by
    dsimp only [Page.Presentation.successorCycleToHomology, successorToHomology]
    congr 1
    apply (cancel_mono ((quotientPage K r (by omega)).iCycles (p, q))).1
    erw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
    exact hp
  rw [hc, entryIsoFromZero_eq_refl]
  change successorToHomology K r p q ≫
    ((successorIso K r p q).hom ≫ eqToHom (by rfl)) ≫ 𝟙 _ = _
  simpa only [successorIso, eqToHom_refl, Category.comp_id] using
    successorToHomology_comp_successorComparisonInverse K r p q

/-- Concrete association data for the actual E₀-starting subquotient construction. -/
def associationFromZero (K : FilteredComplex C) : Association K (sequenceFromZero K) where
  toPresentation := presentationFromZero K
  toComparison := comparisonFromZero K
  columnIso_inv_comp_entryIso := columnIsoFromZero_coherence K
  entryIso_comp_quotientToHomology := quotientPageIso_one_coherence K
  successorCycleToHomology_comp_iso := successorIso_coherence K

/-- A filtered complex's actual E₀-starting spectral sequence, bundled with its association. -/
def associatedFromZero (K : FilteredComplex C) : AssociatedSpectralSequence K :=
  (associationFromZero K).toAssociatedSpectralSequence

/-- A filtered-complex map induces the canonical morphism between the explicit associations. -/
def associationMapFromZero {K L : FilteredComplex C} (α : K ⟶ L) :
    Association.Hom (associationFromZero K) (associationFromZero L) α :=
  Association.Hom.canonical (associationFromZero K) (associationFromZero L) α

/-- The actual map of explicit spectral sequences on all pages, including page zero. -/
def mapFromZero {K L : FilteredComplex C} (α : K ⟶ L) :
    sequenceFromZero K ⟶ sequenceFromZero L :=
  (associationMapFromZero α).hom

/-- The explicit spectral-sequence construction preserves identities. -/
@[simp]
theorem mapFromZero_id (K : FilteredComplex C) :
    mapFromZero (𝟙 K) = 𝟙 (sequenceFromZero K) :=
  Association.IsCompatible.induced_id (associationFromZero K)

/-- The explicit spectral-sequence construction preserves composition. -/
@[simp]
theorem mapFromZero_comp {K L M : FilteredComplex C} (α : K ⟶ L) (β : L ⟶ M) :
    mapFromZero (α ≫ β) = mapFromZero α ≫ mapFromZero β :=
  Association.IsCompatible.induced_comp
    (associationFromZero K) (associationFromZero L) (associationFromZero M) α β

/-- The spectral sequence of a filtered complex is a functor, with the actual representative
quotients as pages and their induced quotient maps as morphism components. -/
@[stacks 012O "the spectral-sequence functor of filtered complexes"]
def functorFromZero : FilteredComplex C ⥤ CohomologicalSpectralSequence C 0 where
  obj := sequenceFromZero
  map := mapFromZero
  map_id := mapFromZero_id
  map_comp := mapFromZero_comp

end CategoryTheory.FilteredComplex.ExplicitSpectralSequence
