module

public import ReasLib.CategoryTheory.Filtration.Exhaustive
public import ReasLib.CategoryTheory.Filtration.GradedPiece
public import ReasLib.CategoryTheory.Filtration.Complete
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded
public import ReasLib.CategoryTheory.Homology.SpectralSequence.LimitStages

/-!
# Abutments of first-quadrant cohomological spectral sequences

This file records convergence to a graded target without choosing a filtered complex that
produces the spectral sequence.  An abutment consists of explicit limit stages and separated,
exhaustive filtrations whose graded pieces identify with the infinity page.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory

open Limits

namespace CohomologicalSpectralSequenceNat.Page.One

variable {C : Type u} [Category.{v} C] [Abelian C] {r₀ : ℤ}

/-- Reindex a first-quadrant cohomological spectral sequence from its initial page as a spectral
sequence starting at page one. -/
abbrev ofInitial (E : CohomologicalSpectralSequenceNat C r₀) :
    SpectralSequence C
      (fun r ↦ ComplexShape.spectralSequenceNat
        ⟨r₀ + r - 1, 1 - (r₀ + r - 1)⟩) 1 where
  page r hr := E.page (r₀ + r - 1)
    (CohomologicalSpectralSequence.Page.One.le_reindexedPage r₀ r hr)
  iso r r' pq hrr' hr := E.iso (r₀ + r - 1) (r₀ + r' - 1) pq
    (CohomologicalSpectralSequence.Page.One.reindexedPage_succ r₀ hrr')
    (CohomologicalSpectralSequence.Page.One.le_reindexedPage r₀ r hr)

end CohomologicalSpectralSequenceNat.Page.One

namespace CohomologicalSpectralSequenceNat

variable {C : Type u} [Category.{v} C] [Abelian C] {r₀ : ℤ}

/-- A first-quadrant cohomological spectral sequence is regular when every outgoing differential
from every bidegree vanishes on all sufficiently late pages. -/
@[stacks 012U "regular first-quadrant spectral sequence"]
def IsRegular (E : CohomologicalSpectralSequenceNat C r₀) : Prop :=
  ∀ pq : ℕ × ℕ, ∃ b : ℤ, ∀ ⦃r : ℤ⦄ (hr : r₀ ≤ r), b ≤ r →
    ∀ pq' : ℕ × ℕ, (E.page r hr).d pq pq' = 0

/-- Every first-quadrant cohomological spectral sequence is regular: sufficiently late
differentials leave the first quadrant. -/
@[stacks 012U "regularity of first-quadrant spectral sequences"]
theorem isRegular (E : CohomologicalSpectralSequenceNat C r₀) :
    IsRegular E := by
  intro pq
  refine ⟨(pq.2 : ℤ) + 2, ?_⟩
  intro r hr hb pq'
  apply (E.page r hr).shape
  intro hrel
  have hq := (ComplexShape.spectralSequenceNat_rel_iff _ _ _).mp hrel |>.2
  dsimp at hq
  omega

/-- Abutment data for a first-quadrant cohomological spectral sequence, relative to fixed limit
stages and fixed filtrations on the total-degree targets.  The initial page `r₀` is arbitrary. -/
@[stacks 012U "first-quadrant abutment with explicit limit stages"]
def AbutsAlong
    (E : CohomologicalSpectralSequenceNat C r₀) (H : ℕ → C)
    (L : SpectralSequence.LimitStages (Page.One.ofInitial E))
    (F : ∀ n : ℕ, DecreasingFiltration (H n)) : Prop :=
  (∀ n : ℕ, IndexedFiltration.IsSeparated (F n)) ∧
    (∀ n : ℕ, IndexedFiltration.IsExhaustive (F n)) ∧
      (∀ n : ℕ, (F n).stage 0 = ⊤ ∧
        (F n).stage (Int.ofNat (n + 1)) = ⊥) ∧
        ∀ (n p : ℕ), p ≤ n →
          IsIsomorphic ((F n).gradedPiece (Int.ofNat p))
            (L.infinityPage (p, n - p))

/-- A first-quadrant cohomological spectral sequence with arbitrary initial page abuts to `H`
when it admits limit stages and separated, exhaustive filtrations supported in degrees `0` through
`n` and realizing its infinity page. -/
@[stacks 012U "first-quadrant abutment"]
def AbutsTo (E : CohomologicalSpectralSequenceNat C r₀) (H : ℕ → C) : Prop :=
  ∃ (L : SpectralSequence.LimitStages (Page.One.ofInitial E))
    (F : ∀ n : ℕ, DecreasingFiltration (H n)),
    AbutsAlong E H L F

namespace AbutsAlong

variable {E : CohomologicalSpectralSequenceNat C r₀} {H : ℕ → C}
variable {L : SpectralSequence.LimitStages (Page.One.ofInitial E)}
variable {F : ∀ n : ℕ, DecreasingFiltration (H n)}

/-- Every target filtration in an explicit first-quadrant abutment is separated. -/
theorem isSeparated (h : AbutsAlong E H L F) (n : ℕ) :
    IndexedFiltration.IsSeparated (F n) := h.1 n

/-- Every target filtration in an explicit first-quadrant abutment is exhaustive. -/
theorem isExhaustive (h : AbutsAlong E H L F) (n : ℕ) :
    IndexedFiltration.IsExhaustive (F n) := h.2.1 n

/-- The target filtration in an explicit first-quadrant abutment is supported in degrees
`0` through `n`.  These endpoint conditions force all graded pieces outside that range to
vanish, as required by the first-quadrant infinity page. -/
theorem stage_bounds (h : AbutsAlong E H L F) (n : ℕ) :
    (F n).stage 0 = ⊤ ∧
      (F n).stage (Int.ofNat (n + 1)) = ⊥ := h.2.2.1 n

/-- The degree-`p` graded piece in an explicit first-quadrant abutment is isomorphic to the
corresponding infinity-page entry. -/
theorem gradedPiece_isomorphic (h : AbutsAlong E H L F)
    (n p : ℕ) (hp : p ≤ n) :
    IsIsomorphic ((F n).gradedPiece (Int.ofNat p))
      (L.infinityPage (p, n - p)) := h.2.2.2 n p hp

end AbutsAlong

namespace AbutsTo

variable {E : CohomologicalSpectralSequenceNat C r₀} {H H' : ℕ → C}

/-- An unqualified first-quadrant abutment supplies limit stages and filtrations satisfying
`AbutsAlong`. -/
theorem exists_along (h : AbutsTo E H) :
    ∃ (L : SpectralSequence.LimitStages (Page.One.ofInitial E))
      (F : ∀ n : ℕ, DecreasingFiltration (H n)),
      AbutsAlong E H L F := h

/-- Replacing every target by an isomorphic object does not change whether a first-quadrant
spectral sequence abuts to that target. -/
theorem congr_target (h : ∀ n : ℕ, IsIsomorphic (H n) (H' n)) :
    AbutsTo E H ↔ AbutsTo E H' := by
  classical
  suffices transfer : ∀ {H H' : ℕ → C}, (∀ n, IsIsomorphic (H n) (H' n)) →
      AbutsTo E H → AbutsTo E H' by
    exact ⟨transfer h, transfer (fun n ↦ (h n).map Iso.symm)⟩
  intro H H' h hE
  obtain ⟨L, F, hF⟩ := hE
  let e : ∀ n, H n ≅ H' n := fun n ↦ Classical.choice (h n)
  let G : ∀ n : ℕ, DecreasingFiltration (H' n) := fun n ↦
    { toFun := fun p ↦ (Subobject.mapIsoToOrderIso (e n)) (F n p)
      monotone' := (Subobject.mapIsoToOrderIso (e n)).monotone.comp (F n).monotone }
  have stage_eq (n : ℕ) (p : ℤ) :
      (G n).stage p = Subobject.mk (((F n).stage p).arrow ≫ (e n).hom) := by
    change (Subobject.map (e n).hom).obj ((F n).stage p) = _
    simpa only [Subobject.mk_arrow] using
      (Subobject.map_mk ((F n).stage p).arrow (e n).hom)
  let stageIso (n : ℕ) (p : ℤ) : ((G n).stage p : C) ≅ ((F n).stage p : C) :=
    Subobject.isoOfEqMk _ _ (stage_eq n p)
  have stageIso_arrow (n : ℕ) (p : ℤ) :
      (stageIso n p).hom ≫ ((F n).stage p).arrow ≫ (e n).hom =
        ((G n).stage p).arrow := by
    dsimp [stageIso]
    simp only [Subobject.isoOfEqMk_hom, Subobject.ofLEMk_comp]
  have bounds (n : ℕ) : (G n).stage 0 = ⊤ ∧
      (G n).stage (Int.ofNat (n + 1)) = ⊥ := by
    constructor
    · change (Subobject.mapIsoToOrderIso (e n)) ((F n).stage 0) = ⊤
      rw [(hF.2.2.1 n).1, OrderIso.map_top]
    · change (Subobject.mapIsoToOrderIso (e n))
        ((F n).stage (Int.ofNat (n + 1))) = ⊥
      rw [(hF.2.2.1 n).2, OrderIso.map_bot]
  refine ⟨L, G, ?_, ?_, bounds, ?_⟩
  · intro n Y hY
    simpa only [(bounds n).2] using hY (Int.ofNat (n + 1))
  · intro n Y hY
    simpa only [(bounds n).1] using hY 0
  · intro n p hp
    obtain ⟨i⟩ := hF.2.2.2 n p hp
    refine ⟨(cokernel.mapIso ((G n).succInclusion (Int.ofNat p))
      ((F n).succInclusion (Int.ofNat p))
      (stageIso n (Int.ofNat p + 1)) (stageIso n (Int.ofNat p)) ?_).trans i⟩
    apply (cancel_mono (((F n).stage (Int.ofNat p)).arrow ≫ (e n).hom)).1
    simp only [Category.assoc]
    rw [stageIso_arrow,
      ← Category.assoc ((F n).succInclusion (Int.ofNat p)),
      DecreasingFiltration.succInclusion_arrow, DecreasingFiltration.succInclusion_arrow]
    exact (stageIso_arrow n (Int.ofNat p + 1)).symm

end AbutsTo

/-- Relative to explicit limit stages and target filtrations, a first-quadrant spectral sequence
converges when it is regular, abuts along those stages, and every target filtration is complete. -/
@[stacks 012U "first-quadrant convergence with explicit limit stages"]
def ConvergesAlong
    (E : CohomologicalSpectralSequenceNat C r₀) (H : ℕ → C)
    (L : SpectralSequence.LimitStages (Page.One.ofInitial E))
    (F : ∀ n : ℕ, DecreasingFiltration (H n)) : Prop :=
  E.IsRegular ∧ AbutsAlong E H L F ∧
    ∀ n : ℕ, DecreasingFiltration.IsComplete (F n)

/-- A first-quadrant cohomological spectral sequence converges to a graded target when it admits
explicit limit stages and complete target filtrations satisfying `ConvergesAlong`. -/
@[stacks 012U "first-quadrant convergence to a graded target"]
def ConvergesTo
    (E : CohomologicalSpectralSequenceNat C r₀) (H : ℕ → C) : Prop :=
  ∃ (L : SpectralSequence.LimitStages (Page.One.ofInitial E))
    (F : ∀ n : ℕ, DecreasingFiltration (H n)),
    ConvergesAlong E H L F

namespace ConvergesAlong

variable {E : CohomologicalSpectralSequenceNat C r₀} {H : ℕ → C}
variable {L : SpectralSequence.LimitStages (Page.One.ofInitial E)}
variable {F : ∀ n : ℕ, DecreasingFiltration (H n)}

/-- Convergence along explicit limit stages supplies regularity. -/
theorem isRegular (h : ConvergesAlong E H L F) : E.IsRegular := h.1

/-- Convergence along explicit limit stages supplies an abutment along the same stages and
filtrations. -/
theorem abuts (h : ConvergesAlong E H L F) : AbutsAlong E H L F := h.2.1

/-- Every target filtration in an explicit convergence datum is complete. -/
theorem isComplete (h : ConvergesAlong E H L F) (n : ℕ) :
    DecreasingFiltration.IsComplete (F n) := h.2.2 n

end ConvergesAlong

namespace ConvergesTo

variable {E : CohomologicalSpectralSequenceNat C r₀} {H H' : ℕ → C}

/-- Convergence to a graded target supplies explicit limit stages and target filtrations. -/
theorem exists_along (h : ConvergesTo E H) :
    ∃ (L : SpectralSequence.LimitStages (Page.One.ofInitial E))
      (F : ∀ n : ℕ, DecreasingFiltration (H n)),
      ConvergesAlong E H L F := h

/-- Convergence to a graded target supplies regularity of the spectral sequence. -/
theorem isRegular (h : ConvergesTo E H) : E.IsRegular := by
  obtain ⟨L, F, hF⟩ := h
  exact hF.1

/-- Convergence to a graded target implies abutment to that target. -/
theorem abuts (h : ConvergesTo E H) : AbutsTo E H := by
  obtain ⟨L, F, hF⟩ := h
  exact ⟨L, F, hF.2.1⟩

set_option backward.isDefEq.respectTransparency false in
/-- Replacing every target by an isomorphic object does not change convergence. -/
theorem congr_target (h : ∀ n : ℕ, IsIsomorphic (H n) (H' n)) :
    ConvergesTo E H ↔ ConvergesTo E H' := by
  have complete {A : C} (F : DecreasingFiltration A) {b : ℤ}
      (hb : F.stage b = ⊥) : DecreasingFiltration.IsComplete F := by
    have zeroArrow (p : ℤ) (hp : b ≤ p) : (F.stage p).arrow = 0 := by
      have hbot : F.stage p = ⊥ := le_antisymm (hb ▸ F.antitone hp) bot_le
      rw [hbot]
      exact Subobject.bot_arrow
    let ρ (p : ℤ) (hp : b ≤ p) : F.quotientObj p ⟶ A :=
      cokernel.desc (F.stage p).arrow (𝟙 A) (by simpa using zeroArrow p hp)
    have πρ (p : ℤ) (hp : b ≤ p) : cokernel.π (F.stage p).arrow ≫ ρ p hp = 𝟙 A := by
      simp [ρ]
    refine ⟨{ lift := fun s ↦ s.π.app (Opposite.op b) ≫ ρ b le_rfl
              fac := ?_
              uniq := ?_ }⟩
    · intro s j
      let k : ℤ := max b (Opposite.unop j)
      let f : Opposite.op k ⟶ Opposite.op b := (homOfLE (le_max_left _ _)).op
      let g : Opposite.op k ⟶ j := (homOfLE (le_max_right _ _)).op
      have hf : F.quotientSystem.map f ≫ ρ b le_rfl =
          ρ k (le_max_left _ _) := by
        apply (cancel_epi (cokernel.π (F.stage k).arrow)).1
        simp [DecreasingFiltration.quotientSystem, ← Category.assoc, πρ]
      have hg : ρ k (le_max_left _ _) ≫
          cokernel.π (F.stage (Opposite.unop j)).arrow = F.quotientSystem.map g := by
        apply (cancel_epi (cokernel.π (F.stage k).arrow)).1
        simp [DecreasingFiltration.quotientSystem, ← Category.assoc, πρ]
      change (s.π.app (Opposite.op b) ≫ ρ b le_rfl) ≫
        cokernel.π (F.stage (Opposite.unop j)).arrow = s.π.app j
      erw [← s.w f, Category.assoc, Category.assoc,
        ← Category.assoc (F.quotientSystem.map f), hf, hg]
      exact s.w g
    · intro s m hm
      have hm' := congrArg (fun f ↦ f ≫ ρ b le_rfl) (hm (Opposite.op b))
      change (m ≫ cokernel.π (F.stage b).arrow) ≫ ρ b le_rfl = _ at hm'
      erw [Category.assoc, πρ b le_rfl, Category.comp_id] at hm'
      exact hm'
  have iff_abuts (H : ℕ → C) : ConvergesTo E H ↔ AbutsTo E H := by
    constructor
    · exact abuts
    · rintro ⟨L, F, hF⟩
      exact ⟨L, F, E.isRegular, hF, fun n ↦ complete (F n) (hF.2.2.1 n).2⟩
  rw [iff_abuts H, iff_abuts H']
  exact AbutsTo.congr_target h

end ConvergesTo

end CohomologicalSpectralSequenceNat

namespace E₂CohomologicalSpectralSequenceNat

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The arbitrary-initial-page abutment predicate specialized to a spectral sequence starting
at `E₂`. -/
@[stacks 012U "first-quadrant abutment with explicit limit stages"]
abbrev AbutsAlong
    (E : E₂CohomologicalSpectralSequenceNat C) (H : ℕ → C)
    (L : SpectralSequence.LimitStages
      (CohomologicalSpectralSequenceNat.Page.One.ofInitial E))
    (F : ∀ n : ℕ, DecreasingFiltration (H n)) : Prop :=
  CohomologicalSpectralSequenceNat.AbutsAlong E H L F

/-- The arbitrary-initial-page abutment predicate specialized to a spectral sequence starting
at `E₂`. -/
@[stacks 012U "first-quadrant abutment"]
abbrev AbutsTo (E : E₂CohomologicalSpectralSequenceNat C) (H : ℕ → C) : Prop :=
  CohomologicalSpectralSequenceNat.AbutsTo E H

/-- Convergence with explicit limit stages, specialized to a first-quadrant spectral sequence
starting at `E₂`. -/
@[stacks 012U "first-quadrant convergence with explicit limit stages"]
abbrev ConvergesAlong
    (E : E₂CohomologicalSpectralSequenceNat C) (H : ℕ → C)
    (L : SpectralSequence.LimitStages
      (CohomologicalSpectralSequenceNat.Page.One.ofInitial E))
    (F : ∀ n : ℕ, DecreasingFiltration (H n)) : Prop :=
  CohomologicalSpectralSequenceNat.ConvergesAlong E H L F

/-- Convergence to a graded target, specialized to a first-quadrant spectral sequence starting
at `E₂`. -/
@[stacks 012U "first-quadrant convergence to a graded target"]
abbrev ConvergesTo
    (E : E₂CohomologicalSpectralSequenceNat C) (H : ℕ → C) : Prop :=
  CohomologicalSpectralSequenceNat.ConvergesTo E H

namespace AbutsAlong

variable {E : E₂CohomologicalSpectralSequenceNat C} {H : ℕ → C}
variable {L : SpectralSequence.LimitStages
  (CohomologicalSpectralSequenceNat.Page.One.ofInitial E)}
variable {F : ∀ n : ℕ, DecreasingFiltration (H n)}

/-- Every target filtration in an explicit abutment is separated. -/
theorem isSeparated (h : AbutsAlong E H L F) (n : ℕ) :
    IndexedFiltration.IsSeparated (F n) := CohomologicalSpectralSequenceNat.AbutsAlong.isSeparated h n

/-- Every target filtration in an explicit abutment is exhaustive. -/
theorem isExhaustive (h : AbutsAlong E H L F) (n : ℕ) :
    IndexedFiltration.IsExhaustive (F n) := CohomologicalSpectralSequenceNat.AbutsAlong.isExhaustive h n

/-- The target filtration in an explicit first-quadrant abutment is supported in degrees
`0` through `n`. -/
theorem stage_bounds (h : AbutsAlong E H L F) (n : ℕ) :
    (F n).stage 0 = ⊤ ∧
      (F n).stage (Int.ofNat (n + 1)) = ⊥ :=
  CohomologicalSpectralSequenceNat.AbutsAlong.stage_bounds h n

/-- The degree-`p` graded piece of an explicit abutment is isomorphic to the corresponding
infinity-page entry. -/
theorem gradedPiece_isomorphic (h : AbutsAlong E H L F)
    (n p : ℕ) (hp : p ≤ n) :
    IsIsomorphic ((F n).gradedPiece (Int.ofNat p))
      (L.infinityPage (p, n - p)) := CohomologicalSpectralSequenceNat.AbutsAlong.gradedPiece_isomorphic h n p hp

end AbutsAlong

namespace AbutsTo

variable {E : E₂CohomologicalSpectralSequenceNat C} {H : ℕ → C}

/-- An unqualified abutment supplies limit stages and filtrations satisfying `AbutsAlong`. -/
theorem exists_along (h : AbutsTo E H) :
    ∃ (L : SpectralSequence.LimitStages
        (CohomologicalSpectralSequenceNat.Page.One.ofInitial E))
      (F : ∀ n : ℕ, DecreasingFiltration (H n)),
      AbutsAlong E H L F := CohomologicalSpectralSequenceNat.AbutsTo.exists_along h

end AbutsTo

namespace ConvergesAlong

variable {E : E₂CohomologicalSpectralSequenceNat C} {H : ℕ → C}
variable {L : SpectralSequence.LimitStages
  (CohomologicalSpectralSequenceNat.Page.One.ofInitial E)}
variable {F : ∀ n : ℕ, DecreasingFiltration (H n)}

/-- Explicit convergence from `E₂` supplies regularity. -/
theorem isRegular (h : ConvergesAlong E H L F) : E.IsRegular := CohomologicalSpectralSequenceNat.ConvergesAlong.isRegular h

/-- Explicit convergence from `E₂` supplies abutment along the same data. -/
theorem abuts (h : ConvergesAlong E H L F) : AbutsAlong E H L F := CohomologicalSpectralSequenceNat.ConvergesAlong.abuts h

/-- Every target filtration in an explicit convergence from `E₂` is complete. -/
theorem isComplete (h : ConvergesAlong E H L F) (n : ℕ) :
    DecreasingFiltration.IsComplete (F n) := CohomologicalSpectralSequenceNat.ConvergesAlong.isComplete h n

end ConvergesAlong

namespace ConvergesTo

variable {E : E₂CohomologicalSpectralSequenceNat C} {H H' : ℕ → C}

/-- Convergence from `E₂` supplies explicit limit stages and target filtrations. -/
theorem exists_along (h : ConvergesTo E H) :
    ∃ (L : SpectralSequence.LimitStages
        (CohomologicalSpectralSequenceNat.Page.One.ofInitial E))
      (F : ∀ n : ℕ, DecreasingFiltration (H n)),
      ConvergesAlong E H L F := CohomologicalSpectralSequenceNat.ConvergesTo.exists_along h

/-- Convergence from `E₂` supplies regularity. -/
theorem isRegular (h : ConvergesTo E H) : E.IsRegular := CohomologicalSpectralSequenceNat.ConvergesTo.isRegular h

/-- Convergence from `E₂` implies abutment. -/
theorem abuts (h : ConvergesTo E H) : AbutsTo E H := CohomologicalSpectralSequenceNat.ConvergesTo.abuts h

/-- Convergence from `E₂` is invariant under degreewise isomorphism of targets. -/
theorem congr_target (h : ∀ n : ℕ, IsIsomorphic (H n) (H' n)) :
    ConvergesTo E H ↔ ConvergesTo E H' := CohomologicalSpectralSequenceNat.ConvergesTo.congr_target h

end ConvergesTo

end E₂CohomologicalSpectralSequenceNat

end CategoryTheory
