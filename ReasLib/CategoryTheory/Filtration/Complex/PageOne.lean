module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence
public import ReasLib.CategoryTheory.Filtration.Complex.MorphismShift
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.TwoStep.Naturality
public import Mathlib.Algebra.Homology.HomologySequence

/-!
# The First Page of a Filtered Complex

This file gives the concrete boundary-map model for the first page of the spectral sequence of a
filtered cochain complex.  The construction is organized around the canonical two-step quotient
sequence

`0 ⟶ K.gradedPiece (p+1) ⟶ K.stage p / K.stage (p+2) ⟶ K.gradedPiece p ⟶ 0`.

It also develops the more specialized API for a differential which raises the filtration.  In
that case the differentials on the graded-piece complexes vanish, and the first differential is
the map on graded pieces induced by the original differential.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace FilteredComplex

/-! ## The explicit boundary page -/

namespace Page.One

namespace Boundary

variable [Abelian C]

/-- The stage-to-graded projection, using the canonical cokernel comparison. -/
noncomputable def stageProjection (K : FilteredComplex C) (p : ℤ) :
    K.stage p ⟶ K.gradedPiece p :=
  cokernel.π (K.stageComparison (lt_add_one p).le) ≫
    (HomologicalComplex.Filtered.TwoStep.GradedPiece.cokernelIso K p).inv

/-- On each term, the stage projection is the usual graded-piece cokernel projection. -/
@[simp]
theorem stageProjection_f (K : FilteredComplex C) (p n : ℤ) :
    (stageProjection K p).f n = cokernel.π ((K.X n).filtration.succInclusion p) := by
  change (cokernel.π (K.stageComparison (lt_add_one p).le)).f n ≫
    ((HomologicalComplex.Filtered.TwoStep.GradedPiece.cokernelIso K p).inv).f n = _
  exact PreservesCokernel.π_iso_hom (HomologicalComplex.eval C (ComplexShape.up ℤ) n)
    (K.stageComparison (lt_add_one p).le)

/-- The stage short complex whose connecting map lifts the two-step boundary. -/
noncomputable abbrev stageSequence (K : FilteredComplex C) (p : ℤ) :
    ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (K.stageComparison (lt_add_one p).le) (stageProjection K p)
    (by simp [stageProjection])

/-- Successive stage inclusions are monomorphisms, so their cokernel sequences are short exact. -/
theorem stageSequence_shortExact (K : FilteredComplex C) (p : ℤ) :
    (stageSequence K p).ShortExact := by
  letI hm : Mono (K.stageComparison (lt_add_one p).le) :=
    HomologicalComplex.mono_of_mono_f _ (fun n ↦ by
      change Mono ((K.X n).filtration.inclusion (lt_add_one p).le)
      infer_instance)
  let e : ShortComplex.cokernelSequence (K.stageComparison (lt_add_one p).le) ≅
      stageSequence K p :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (HomologicalComplex.Filtered.TwoStep.GradedPiece.cokernelIso K p).symm
      (by simp [stageSequence, ShortComplex.cokernelSequence])
      (by simp [stageSequence, stageProjection, ShortComplex.cokernelSequence])
  exact ShortComplex.shortExact_of_iso e
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := hm }

set_option backward.isDefEq.respectTransparency false in
/-- The stage quotient maps to the two-step quotient by its cokernel projection. -/
noncomputable abbrev stageToTwoStep (K : FilteredComplex C) (p : ℤ) :
    stageSequence K p ⟶ HomologicalComplex.Filtered.TwoStep.shortComplex K p :=
  ShortComplex.homMk (stageProjection K (p + 1))
    (cokernel.π (K.stageComparison (HomologicalComplex.Filtered.TwoStep.le p)))
    (𝟙 _)
    (by
      dsimp only [stageSequence, HomologicalComplex.Filtered.TwoStep.shortComplex]
      simp [stageProjection, HomologicalComplex.Filtered.TwoStep.left, cokernel.map, Category.assoc])
    (by
      dsimp only [stageSequence, HomologicalComplex.Filtered.TwoStep.shortComplex]
      simp [stageProjection, HomologicalComplex.Filtered.TwoStep.right, cokernel.map])

set_option backward.isDefEq.respectTransparency false in
/-- The two-step boundary factors through the connecting map of the stage sequence. -/
theorem boundary_factor (K : FilteredComplex C) (p i j : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) :
    HomologicalComplex.Filtered.TwoStep.boundary K p hij =
      (stageSequence_shortExact K p).δ i j hij ≫
        HomologicalComplex.homologyMap (stageProjection K (p + 1)) j := by
  simpa only [stageToTwoStep, ShortComplex.homMk_τ₁, ShortComplex.homMk_τ₃,
    HomologicalComplex.homologyMap_id, Category.id_comp,
    HomologicalComplex.Filtered.TwoStep.shortComplex,
    HomologicalComplex.Filtered.TwoStep.boundary]
    using (HomologicalComplex.HomologySequence.δ_naturality
      (stageToTwoStep K p) (stageSequence_shortExact K p)
      (HomologicalComplex.Filtered.TwoStep.shortExact K p) i j hij).symm

/-- Consecutive two-step connecting maps compose to zero: the first factors through stage
cohomology, and the projection from that stage is killed by the next connecting map. -/
theorem boundary_comp (K : FilteredComplex C) (p i j k : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) (hjk : (ComplexShape.up ℤ).Rel j k) :
    HomologicalComplex.Filtered.TwoStep.boundary K p hij ≫
      HomologicalComplex.Filtered.TwoStep.boundary K (p + 1) hjk = 0 := by
  rw [boundary_factor K p i j hij, boundary_factor K (p + 1) j k hjk]
  have hz := (stageSequence_shortExact K (p + 1)).comp_δ j k hjk
  dsimp only [stageSequence] at hz
  simp only [Category.assoc, reassoc_of% hz, zero_comp, comp_zero]

/-- Reindexing the target of the generic two-step connecting morphism from total degree to
bidegree does not change its underlying object. -/
theorem target_eq (K : FilteredComplex C) (p q : ℤ) :
    (K.gradedPiece (p + 1)).homology (p + q + 1) =
      (K.gradedPiece (p + 1)).homology ((p + 1) + q) := by
  congr 1
  omega

/-- The generic two-step connecting morphism written in cohomological bidegrees
`(p, q) ⟶ (p + 1, q)`. -/
@[stacks 012N "the first differential is the boundary map"]
noncomputable def bidegree (K : FilteredComplex C) (p q : ℤ) :
    (K.gradedPiece p).homology (p + q) ⟶
      (K.gradedPiece (p + 1)).homology ((p + 1) + q) :=
  HomologicalComplex.Filtered.TwoStep.boundary K p
      (ComplexShape.up_mk (p + q) (p + q + 1) rfl) ≫
    eqToHom (target_eq K p q)

/-- The bidegree form of the first boundary map is natural in filtered-complex morphisms. -/
@[reassoc, stacks 012N "naturality of the first boundary map"]
theorem naturality {K L : FilteredComplex C} (f : K ⟶ L) (p q : ℤ) :
    HomologicalComplex.homologyMap (FilteredComplex.gradedPieceMap f p) (p + q) ≫
        bidegree L p q =
      bidegree K p q ≫
        HomologicalComplex.homologyMap (FilteredComplex.gradedPieceMap f (p + 1))
          ((p + 1) + q) := by
  unfold bidegree
  rw [← Category.assoc,
    ← HomologicalComplex.Filtered.TwoStep.boundary_naturality]
  rw [Category.assoc]
  simpa only [Category.assoc] using congrArg
    (fun t ↦ HomologicalComplex.Filtered.TwoStep.boundary K p
      (ComplexShape.up_mk (p + q) (p + q + 1) rfl) ≫ t)
    (eqToHom_naturality
      (fun n ↦ HomologicalComplex.homologyMap (FilteredComplex.gradedPieceMap f (p + 1)) n)
      (by omega : p + q + 1 = (p + 1) + q))

end Boundary

namespace Differential

variable [Abelian C]

/-- The target of the boundary differential has the object prescribed by the target bidegree. -/
theorem target_eq (K : FilteredComplex C) {pq pq' : ℤ × ℤ}
    (h : (pq.1 + 1, pq.2) = pq') :
    (K.gradedPiece (pq.1 + 1)).homology ((pq.1 + 1) + pq.2) =
      (K.gradedPiece pq'.1).homology (pq'.1 + pq'.2) := by
  subst pq'
  rfl

/-- The differential of the explicit boundary model for the first page. -/
@[stacks 012N "differential of the boundary-model first page"]
noncomputable def map (K : FilteredComplex C) (pq pq' : ℤ × ℤ) :
    (K.gradedPiece pq.1).homology (pq.1 + pq.2) ⟶
      (K.gradedPiece pq'.1).homology (pq'.1 + pq'.2) :=
  if h : (pq.1 + 1, pq.2) = pq' then
    Boundary.bidegree K pq.1 pq.2 ≫ eqToHom (target_eq K h)
  else
    0

/-- The explicit first-page differential vanishes away from its prescribed bidegree. -/
theorem shape (K : FilteredComplex C) (pq pq' : ℤ × ℤ)
    (h : ¬ (ComplexShape.up' (⟨(1 : ℤ), 0⟩ : ℤ × ℤ)).Rel pq pq') :
    map K pq pq' = 0 := by
  apply dif_neg
  intro h'
  apply h
  change (pq.1 + 1, pq.2 + 0) = pq'
  simpa only [add_zero] using h'

/-- Two consecutive differentials in the explicit boundary page compose to zero. -/
theorem comp (K : FilteredComplex C) (pq pq' pq'' : ℤ × ℤ)
    (h : (ComplexShape.up' (⟨(1 : ℤ), 0⟩ : ℤ × ℤ)).Rel pq pq')
    (h' : (ComplexShape.up' (⟨(1 : ℤ), 0⟩ : ℤ × ℤ)).Rel pq' pq'') :
    map K pq pq' ≫ map K pq' pq'' = 0 := by
  obtain ⟨p, q⟩ := pq
  have hpq' : (p + 1, q) = pq' := by simpa using h
  rw [← hpq'] at h' ⊢
  have hpq'' : (p + 1 + 1, q) = pq'' := by simpa using h'
  rw [← hpq'']
  simp only [map, dite_true, eqToHom_refl, Category.comp_id]
  unfold Boundary.bidegree
  have hi : p + q + 1 = (p + 1) + q := by omega
  rw [Category.assoc, ← eqToHom_naturality_assoc
    (fun n ↦ HomologicalComplex.Filtered.TwoStep.boundary K (p + 1)
      (ComplexShape.up_mk n (n + 1) rfl)) hi]
  simp only [← Category.assoc, Boundary.boundary_comp, zero_comp]

end Differential

variable [Abelian C]

/-- The explicit first page whose entries are graded-piece cohomology and whose differential is
the connecting morphism of the generic two-step quotient sequence. -/
@[stacks 012N "the boundary-map model of the first page"]
noncomputable def complex (K : FilteredComplex C) :
    HomologicalComplex C (ComplexShape.up' (⟨(1 : ℤ), 0⟩ : ℤ × ℤ)) where
  X pq := (K.gradedPiece pq.1).homology (pq.1 + pq.2)
  d := Differential.map K
  shape := Differential.shape K
  d_comp_d' := Differential.comp K

/-- On its nonzero bidegree, the differential of the explicit first page is the boundary map. -/
theorem d (K : FilteredComplex C) (p q : ℤ) :
    (complex K).d (p, q) (p + 1, q) = Boundary.bidegree K p q := by
  simp [complex, Differential.map]

/-- The component on the explicit first page induced by a filtered-complex morphism. -/
@[stacks 012N "map on the boundary-model first page"]
noncomputable def mapComponent {K L : FilteredComplex C}
    (f : K ⟶ L) (pq : ℤ × ℤ) :
    (complex K).X pq ⟶ (complex L).X pq :=
  HomologicalComplex.homologyMap (FilteredComplex.gradedPieceMap f pq.1) (pq.1 + pq.2)

/-- The maps induced on explicit first-page entries commute with the boundary differentials. -/
@[reassoc, stacks 012N "naturality of the boundary-model first-page differential"]
theorem map_comm {K L : FilteredComplex C} (f : K ⟶ L) (pq pq' : ℤ × ℤ)
    (hpq : (ComplexShape.up' (⟨(1 : ℤ), 0⟩ : ℤ × ℤ)).Rel pq pq') :
    mapComponent f pq ≫ (complex L).d pq pq' =
      (complex K).d pq pq' ≫ mapComponent f pq' := by
  obtain ⟨p, q⟩ := pq
  have hpq' : (p + 1, q) = pq' := by simpa using hpq
  rw [← hpq']
  dsimp only [complex, mapComponent]
  simpa [Differential.map] using Boundary.naturality f p q

/-- The map of explicit boundary-model first pages induced by a filtered-complex morphism. -/
@[stacks 012N "map of boundary-model first pages"]
noncomputable def map {K L : FilteredComplex C} (f : K ⟶ L) :
    complex K ⟶ complex L where
  f := mapComponent f
  comm' := fun pq pq' hpq ↦ map_comm f pq pq' hpq

/-- The map of explicit first pages induced by an identity is the identity. -/
@[simp, stacks 012N "identity map of boundary-model first pages"]
theorem map_id (K : FilteredComplex C) : map (𝟙 K) = 𝟙 (complex K) := by
  apply HomologicalComplex.hom_ext
  intro pq
  exact ((FilteredComplex.gradedPieceFunctor pq.1) ⋙
    HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (pq.1 + pq.2)).map_id K

/-- The map of explicit first pages induced by a composite is the composite of the two maps. -/
@[simp, stacks 012N "composition of boundary-model first-page maps"]
theorem map_comp {K L M : FilteredComplex C} (f : K ⟶ L) (g : L ⟶ M) :
    map (f ≫ g) = map f ≫ map g := by
  apply HomologicalComplex.hom_ext
  intro pq
  exact ((FilteredComplex.gradedPieceFunctor pq.1) ⋙
    HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (pq.1 + pq.2)).map_comp f g

/-- The functor sending a filtered cochain complex to its explicit boundary-model first page. -/
@[stacks 012N "boundary-model first-page functor"]
noncomputable def functor :
    FilteredComplex C ⥤ HomologicalComplex C
      (ComplexShape.up' (⟨(1 : ℤ), 0⟩ : ℤ × ℤ)) where
  obj K := complex K
  map f := map f
  map_id K := map_id K
  map_comp f g := map_comp f g

namespace Functor

/-- The explicit first-page functor evaluates to the boundary-model first page. -/
@[simp, stacks 012N "object of the boundary-model first-page functor"]
theorem obj (K : FilteredComplex C) : (functor).obj K = complex K := rfl

/-- The explicit first-page functor maps a filtered-complex morphism by the boundary-model map. -/
@[simp, stacks 012N "map of the boundary-model first-page functor"]
theorem map {K L : FilteredComplex C} (f : K ⟶ L) :
    (functor).map f = Page.One.map f := rfl

end Functor

end Page.One

/-! ## Differentials which raise the filtration -/

namespace RaisesFiltration

section GradedPiece

variable [HasZeroMorphisms C] [HasCokernels C] {K : FilteredComplex C}

/-- A differential which raises the filtration induces the zero differential on every
graded-piece complex. -/
@[stacks 012N "the differential on every graded piece is zero"]
theorem gradedPiece_d_eq_zero (hK : K.RaisesFiltration) (n n' p : ℤ) :
    (K.gradedPiece p).d n n' = 0 := by
  by_cases h : n + 1 = n'
  · subst n'
    change (K.d n (n + 1)).gradedPieceMap p = 0
    apply (cancel_epi (cokernel.π ((K.X n).filtration.succInclusion p))).1
    simp only [DecreasingFilteredObject.Hom.gradedPieceMap, cokernel.π_desc, comp_zero]
    have hstage : (K.d n (n + 1)).stageMap p =
        (hK n).stageMap p ≫ (K.X (n + 1)).filtration.succInclusion p := by
      apply (cancel_mono ((K.X (n + 1)).filtration.stage p).arrow).1
      simp only [Category.assoc, DecreasingFiltration.succInclusion_arrow,
        DecreasingFilteredObject.Hom.stageMap_arrow]
      exact (Subobject.factorThru_arrow _ _ _).symm
    rw [hstage, Category.assoc, cokernel.condition, comp_zero]
  · exact (K.gradedPiece p).shape n n' h

/-- The target of the induced graded-piece map in total degree has the expected target
bidegree. -/
theorem bidegreeMapTarget_eq (hK : K.RaisesFiltration) (p q : ℤ) :
    (K.gradedPiece (p + 1)).X (p + q + 1) =
      (K.gradedPiece (p + 1)).X ((p + 1) + q) := by
  congr 1
  omega

/-- The map induced by the differential on graded pieces, written in bidegrees
`(p,q) ⟶ (p+1,q)`. -/
@[stacks 012N "first-page map induced by a filtration-raising differential"]
noncomputable def bidegreeMap (hK : K.RaisesFiltration) (p q : ℤ) :
    (K.gradedPiece p).X (p + q) ⟶ (K.gradedPiece (p + 1)).X ((p + 1) + q) :=
  (hK (p + q)).gradedPieceMap p ≫ eqToHom (bidegreeMapTarget_eq hK p q)

/-- The bidegree map induced by a filtration-raising differential is independent of the proof
that the differential raises the filtration. -/
@[stacks 012N "proof irrelevance for the raised first-page map"]
theorem bidegreeMap_proof_irrel (hK hK' : K.RaisesFiltration) (p q : ℤ) :
    hK.bidegreeMap p q = hK'.bidegreeMap p q := rfl

end GradedPiece

namespace Page.One

variable [Abelian C] {K : FilteredComplex C}

/-- When the differential raises the filtration, first-page cohomology is canonically the
corresponding graded-piece object. -/
@[stacks 012N "the first page for a filtration-raising differential"]
noncomputable def homologyIso (hK : K.RaisesFiltration) (p q : ℤ) :
    (K.gradedPiece p).homology (p + q) ≅ (K.gradedPiece p).X (p + q) :=
  ((K.gradedPiece p).isoHomologyπ (p + q - 1) (p + q)
      (CochainComplex.prev ℤ (p + q))
      (hK.gradedPiece_d_eq_zero (p + q - 1) (p + q) p)).symm ≪≫
    (K.gradedPiece p).iCyclesIso (p + q) (p + q + 1)
      (CochainComplex.next ℤ (p + q))
      (hK.gradedPiece_d_eq_zero (p + q) (p + q + 1) p)

open FilteredComplex.Page.One.Boundary

/-- The zero-differential homology comparison, indexed by total degree. -/
noncomputable abbrev totalHomologyIso {K : FilteredComplex C} (hK : K.RaisesFiltration) (p n : ℤ) :
    (K.gradedPiece p).homology n ≅ (K.gradedPiece p).X n :=
  ((K.gradedPiece p).isoHomologyπ (n - 1) n (CochainComplex.prev ℤ n)
    (hK.gradedPiece_d_eq_zero (n - 1) n p)).symm ≪≫
  (K.gradedPiece p).iCyclesIso n (n + 1) (CochainComplex.next ℤ n)
    (hK.gradedPiece_d_eq_zero n (n + 1) p)

set_option backward.isDefEq.respectTransparency false in
/-- For a filtration-raising differential, the two-step connecting map is the shifted
graded-piece map under the zero-differential homology comparisons. -/
theorem boundary_eq_gradedPieceMap {K : FilteredComplex C} (hK : K.RaisesFiltration) (p n : ℤ) :
    (totalHomologyIso hK p n).inv ≫
      HomologicalComplex.Filtered.TwoStep.boundary K p (ComplexShape.up_mk n (n + 1) rfl) ≫
      (totalHomologyIso hK (p + 1) (n + 1)).hom = (hK n).gradedPieceMap p := by
  let π := (stageProjection K p).f n
  let f := (hK n).stageMap p
  letI : Epi π := by dsimp [π]; rw [stageProjection_f]; infer_instance
  apply (cancel_epi π).1
  have hx : π ≫ (K.gradedPiece p).d n (n + 1) = 0 := by
    rw [hK.gradedPiece_d_eq_zero, comp_zero]
  have hf : f ≫ (K.stageComparison (lt_add_one p).le).f (n + 1) =
      (𝟙 (K.stage p).X n) ≫ (K.stage p).d n (n + 1) := by
    apply (cancel_mono ((K.X (n + 1)).filtration.stage p).arrow).1
    change (f ≫ (K.X (n + 1)).filtration.inclusion (lt_add_one p).le) ≫ _ =
      (𝟙 _ ≫ (K.d n (n + 1)).stageMap p) ≫ _
    simp only [Category.assoc, IndexedFiltration.inclusion_arrow, Category.id_comp,
      DecreasingFilteredObject.Hom.stageMap_arrow]
    exact Subobject.factorThru_arrow _ _ _
  have hδ := (stageSequence_shortExact K p).δ_eq n (n + 1)
    (ComplexShape.up_mk n (n + 1) rfl) π hx (𝟙 _) (by simp [π]) f hf
    (n + 1 + 1) (CochainComplex.next ℤ (n + 1))
  have hπ : π ≫ ((K.gradedPiece p).iCyclesIso n (n + 1)
      (CochainComplex.next ℤ n) (hK.gradedPiece_d_eq_zero n (n + 1) p)).inv =
      (K.gradedPiece p).liftCycles π (n + 1) (CochainComplex.next ℤ n) hx := by
    apply (cancel_mono ((K.gradedPiece p).iCycles n)).1
    simp
  change π ≫ _ = π ≫ _
  rw [totalHomologyIso, Iso.trans_inv, Iso.symm_inv, HomologicalComplex.isoHomologyπ_hom]
  rw [boundary_factor]
  simp only [← Category.assoc]
  rw [hπ]
  simp only [Category.assoc] at hδ ⊢
  rw [reassoc_of% hδ]
  simp only [HomologicalComplex.homologyπ_naturality_assoc,
    totalHomologyIso, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.iCyclesIso_hom,
    HomologicalComplex.isoHomologyπ_hom_inv_id_assoc,
    HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc]
  dsimp only [π, f]
  rw [stageProjection_f, stageProjection_f]
  simp [DecreasingFilteredObject.Hom.RaisesFiltrationBy.gradedPieceMap]

set_option backward.isDefEq.respectTransparency false in
/-- Bidegree form of the connecting-map computation for a filtration-raising differential. -/
theorem boundary_comm {K : FilteredComplex C} (hK : K.RaisesFiltration) (p q : ℤ) :
    FilteredComplex.Page.One.Boundary.bidegree K p q ≫ (homologyIso hK (p + 1) q).hom =
      (homologyIso hK p q).hom ≫ hK.bidegreeMap p q := by
  apply (cancel_epi (homologyIso hK p q).inv).1
  simp only [Iso.inv_hom_id_assoc]
  change (totalHomologyIso hK p (p + q)).inv ≫
    (HomologicalComplex.Filtered.TwoStep.boundary K p
      (ComplexShape.up_mk (p + q) (p + q + 1) rfl) ≫
      eqToHom (FilteredComplex.Page.One.Boundary.target_eq K p q)) ≫
      (totalHomologyIso hK (p + 1) ((p + 1) + q)).hom =
    (hK (p + q)).gradedPieceMap p ≫
      eqToHom (FilteredComplex.RaisesFiltration.bidegreeMapTarget_eq hK p q)
  rw [Category.assoc, ← eqToHom_naturality
    (fun n ↦ (totalHomologyIso hK (p + 1) n).hom)
    (by omega : p + q + 1 = (p + 1) + q)]
  simpa only [Category.assoc] using congrArg
    (fun f ↦ f ≫ eqToHom (FilteredComplex.RaisesFiltration.bidegreeMapTarget_eq hK p q))
    (boundary_eq_gradedPieceMap hK p (p + q))

/-- Composing the associated spectral-sequence comparison with `homologyIso` identifies the
first page directly with the graded-piece objects. -/
@[stacks 012N "first-page comparison for a filtration-raising differential"]
noncomputable def associatedIso (hK : K.RaisesFiltration)
    {E : CohomologicalSpectralSequence C 0} (A : FilteredComplex.Association K E)
    (p q : ℤ) :
    (E.page 1).X (p, q) ≅ (K.gradedPiece p).X (p + q) :=
  A.pageOneIso p q ≪≫ homologyIso hK p q

end Page.One

end RaisesFiltration

/-! ## Comparison with an associated spectral sequence -/

namespace Page.One

section BoundaryComparison

variable [Abelian C]

set_option backward.isDefEq.respectTransparency false in
/-- Strict-cycle classes in the quotient map to their graded-piece cohomology classes. -/
theorem strictToQuotient_comp_quotientToHomology (K : FilteredComplex C) (n p : ℤ) {T : C}
    (a : T ⟶ (Page.Representative.strictCycle K 1 n p : C)) :
    a ≫ Page.Representative.strictToQuotient K 1 n p ≫ quotientToHomology K n p =
      (K.gradedPiece p).liftCycles
        (a ≫ Subobject.ofLE (Page.Representative.strictCycle K 1 n p)
          (Page.Representative.cycle K 1 n p) _root_.le_sup_left ≫
          cycleToGradedPiece K n p)
        (n + 1) (CochainComplex.next ℤ n)
        (by rw [Category.assoc, Category.assoc, cycleToGradedPiece_comp_d, comp_zero, comp_zero]) ≫
        (K.gradedPiece p).homologyπ n := by
  change a ≫ (Subobject.ofLE _ _ _ ≫ cokernel.π _) ≫ cokernel.desc _ _ _ = _
  simp only [Category.assoc, cokernel.π_desc]
  dsimp only [cycleToHomology]
  simpa only [Category.assoc] using congrArg
    (fun t ↦ t ≫ (K.gradedPiece p).homologyπ n)
    ((K.gradedPiece p).comp_liftCycles (cycleToGradedPiece K n p) (n + 1)
      (CochainComplex.next ℤ n) (cycleToGradedPiece_comp_d K n p)
      (a ≫ Subobject.ofLE (Page.Representative.strictCycle K 1 n p)
        (Page.Representative.cycle K 1 n p) _root_.le_sup_left))

set_option backward.isDefEq.respectTransparency false in
/-- The explicit quotient differential agrees with the two-step boundary on graded-piece
cohomology. It suffices to compute on strict cycles, which cover the quotient. -/
theorem quotientToHomology_comp_boundary (K : FilteredComplex C) (n p : ℤ) :
    quotientToHomology K n p ≫
      HomologicalComplex.Filtered.TwoStep.boundary K p (ComplexShape.up_mk n (n + 1) rfl) =
    Page.Representative.differential K 1 n p ≫ quotientToHomology K (n + 1) (p + 1) := by
  let S := Page.Representative.strictCycle K 1 n p
  let S' := Page.Representative.strictCycle K 1 (n + 1) (p + 1)
  let u := Subobject.ofLE S ((K.X n).filtration.stage p) _root_.inf_le_left
  let v := Subobject.ofLE S (Page.Representative.cycle K 1 n p) _root_.le_sup_left
  let w := Subobject.ofLE S' (Page.Representative.cycle K 1 (n + 1) (p + 1)) _root_.le_sup_left
  let f : (S : C) ⟶ (S' : C) := S'.factorThru (S.arrow ≫ (K.d n (n + 1)).hom)
    (Page.Representative.d_factors K 1 n p)
  let x₁ := f ≫ Subobject.ofLE S' ((K.X (n + 1)).filtration.stage (p + 1)) _root_.inf_le_left
  let x₃ := v ≫ cycleToGradedPiece K n p
  have hx₃ : x₃ ≫ (K.gradedPiece p).d n (n + 1) = 0 := by
    dsimp only [x₃]
    rw [Category.assoc, cycleToGradedPiece_comp_d, comp_zero]
  have hu : u ≫ (Boundary.stageProjection K p).f n = x₃ := by
    rw [Boundary.stageProjection_f]
    dsimp only [u, x₃, v, cycleToGradedPiece]
    rw [← Category.assoc, Subobject.ofLE_comp_ofLE]
  have hx₁ : x₁ ≫ (K.stageComparison (lt_add_one p).le).f (n + 1) =
      u ≫ (K.stage p).d n (n + 1) := by
    apply (cancel_mono ((K.X (n + 1)).filtration.stage p).arrow).1
    change (x₁ ≫ (K.X (n + 1)).filtration.inclusion (lt_add_one p).le) ≫ _ =
      (u ≫ (K.d n (n + 1)).stageMap p) ≫ _
    simp only [Category.assoc, IndexedFiltration.inclusion_arrow,
      DecreasingFilteredObject.Hom.stageMap_arrow]
    simp only [x₁, u, Category.assoc, Subobject.ofLE_arrow]
    rw [← Category.assoc, Subobject.ofLE_arrow]
    exact Subobject.factorThru_arrow S' (S.arrow ≫ (K.d n (n + 1)).hom)
      (Page.Representative.d_factors K 1 n p)
  have hδ := (Boundary.stageSequence_shortExact K p).δ_eq n (n + 1)
    (ComplexShape.up_mk n (n + 1) rfl) x₃ hx₃ u hu x₁ hx₁
    (n + 1 + 1) (CochainComplex.next ℤ (n + 1))
  letI := Page.Representative.strictToQuotient_epi K 1 n p
  apply (cancel_epi (Page.Representative.strictToQuotient K 1 n p)).1
  rw [Page.Representative.strictToQuotient_differential_assoc]
  have hs := strictToQuotient_comp_quotientToHomology K n p (𝟙 (S : C))
  simp only [Category.id_comp] at hs
  change Page.Representative.strictToQuotient K 1 n p ≫ _ ≫ _ =
    (f ≫ Page.Representative.strictToQuotient K 1 (n + 1) (p + 1)) ≫ _
  rw [reassoc_of% hs, Boundary.boundary_factor]
  simp only [Category.assoc] at hδ ⊢
  rw [reassoc_of% hδ]
  rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap]
  have ht := strictToQuotient_comp_quotientToHomology K (n + 1) (p + 1) f
  rw [ht]
  congr 1
  congr 1
  rw [Boundary.stageProjection_f]
  dsimp only [x₁, w, cycleToGradedPiece]
  simp only [Category.assoc, Subobject.ofLE_comp_ofLE_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The representative presentation identifies the page-one differential with the boundary
in total degrees. -/
theorem pageIso_comp_quotientToHomology_boundary {K : FilteredComplex C}
    {E : CohomologicalSpectralSequence C 0} (A : Association K E) (n p : ℤ) :
    (E.page 1).d (p, n - p) (p + 1, n + 1 - (p + 1)) ≫
      (A.pageIso 1 (n + 1) (p + 1)).hom ≫ quotientToHomology K (n + 1) (p + 1) =
    (A.pageIso 1 n p).hom ≫ quotientToHomology K n p ≫
      HomologicalComplex.Filtered.TwoStep.boundary K p (ComplexShape.up_mk n (n + 1) rfl) := by
  have hd : Page.Differential.transport K E A.pageIso 1 n p =
      Page.Representative.differential K 1 n p := by
    apply (cancel_mono (eqToHom (Page.Representative.quotient_succ K 1 n p))).1
    letI := Page.Representative.strictToQuotient_epi K 1 n p
    apply (cancel_epi (Page.Representative.strictToQuotient K 1 n p)).1
    obtain ⟨hf, hf_eq⟩ := A.isRepresentation 1 n p
    obtain ⟨hg, hg_eq⟩ := Page.Representative.differential_isRepresented K 1 n p
    exact hf_eq.trans hg_eq.symm
  calc
    _ = (A.pageIso 1 n p).hom ≫
        Page.Differential.transport K E A.pageIso 1 n p ≫
        quotientToHomology K (n + 1) (p + 1) := by
      simp [Page.Differential.transport, Category.assoc]
    _ = _ := by rw [hd, ← quotientToHomology_comp_boundary]

set_option backward.isDefEq.respectTransparency false in
/-- Reindex the canonical first-page comparison to an independently specified total degree. -/
theorem pageOneIso_hom_reindex {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) (p q n : ℤ) (h : p + q = n) :
    (A.pageOneIso p q).hom ≫ eqToHom (congrArg (fun n ↦ (K.gradedPiece p).homology n) h) =
    eqToHom (congrArg (fun q ↦ (E.page 1).X (p, q)) (by omega : q = n - p)) ≫
      (A.pageIso 1 n p).hom ≫ quotientToHomology K n p := by
  let F := fun n ↦ (A.pageIso 1 n p).hom ≫ quotientToHomology K n p
  calc
    _ = eqToHom (congrArg (fun q ↦ (E.page 1).X (p, q))
        (by omega : q = p + q - p)) ≫ F (p + q) ≫
        eqToHom (congrArg (fun n ↦ (K.gradedPiece p).homology n) h) := by
      change (Page.One.iso A.toComparison p q).hom ≫ _ = _
      rw [← A.entryIso_comp_quotientToHomology]
      simp only [Page.Presentation.entryIso, Iso.trans_hom, eqToIso.hom, F, Category.assoc]
    _ = _ := by
      rw [eqToHom_naturality F h]
      simp only [← Category.assoc, eqToHom_trans]
      simp only [F, Category.assoc]

end BoundaryComparison

set_option backward.isDefEq.respectTransparency false in
/-- The first differential of an associated spectral sequence is the connecting morphism of the
canonical two-step quotient sequence. -/
@[stacks 012N "the first differential is the boundary map"]
theorem d_eq_boundary [Abelian C]
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : FilteredComplex.Association K E) (p q : ℤ) :
    CommSq
      ((E.page 1).d (p, q) (p + 1, q))
      ((A.pageOneIso p q).hom)
      ((A.pageOneIso (p + 1) q).hom)
      (Boundary.bidegree K p q) := by
  have hs := pageOneIso_hom_reindex A p q (p + q) rfl
  simp only [eqToHom_refl, Category.comp_id] at hs
  have ht := pageOneIso_hom_reindex A (p + 1) q (p + q + 1) (by omega)
  have hd (a b a' b' : ℤ × ℤ) (ha : a = a') (hb : b = b') :
      (E.page 1).d a b ≫ eqToHom (congrArg (E.page 1).X hb) =
      eqToHom (congrArg (E.page 1).X ha) ≫ (E.page 1).d a' b' := by
    subst a'
    subst b'
    simp
  refine ⟨?_⟩
  apply (cancel_mono (eqToHom (congrArg
    (fun n ↦ (K.gradedPiece (p + 1)).homology n)
    (by omega : (p + 1) + q = p + q + 1)))).1
  simp only [Boundary.bidegree, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  rw [ht]
  rw [← Category.assoc, hd (p, q) (p + 1, q)
    (p, p + q - p) (p + 1, p + q + 1 - (p + 1))
    (by congr 1; omega) (by congr 1; omega)]
  rw [Category.assoc, pageIso_comp_quotientToHomology_boundary A (p + q) p]
  simpa only [Category.assoc] using congrArg
    (fun f ↦ f ≫ HomologicalComplex.Filtered.TwoStep.boundary K p
      (ComplexShape.up_mk (p + q) (p + q + 1) rfl)) hs.symm

/-- The pointwise first-page comparisons carried by an association commute with every
differential of the explicit boundary-model first page. -/
@[reassoc, stacks 012N "differential compatibility of the first-page comparison"]
theorem associatedIso_comm [Abelian C]
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : FilteredComplex.Association K E) (pq pq' : ℤ × ℤ)
    (hpq : (ComplexShape.up' (⟨(1 : ℤ), 0⟩ : ℤ × ℤ)).Rel pq pq') :
    (A.pageOneIso pq.1 pq.2).hom ≫ (complex K).d pq pq' =
      (E.page 1).d pq pq' ≫ (A.pageOneIso pq'.1 pq'.2).hom := by
  obtain ⟨p, q⟩ := pq
  have hpq' : (p + 1, q) = pq' := by simpa using hpq
  rw [← hpq']
  dsimp only [complex]
  simpa [Differential.map] using (d_eq_boundary A p q).w.symm

/-- The first page of an associated spectral sequence is canonically the explicit
boundary-model first page. -/
@[stacks 012N "first-page complex comparison"]
noncomputable def associatedIso [Abelian C]
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : FilteredComplex.Association K E) :
    E.page 1 ≅ complex K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun pq ↦ A.pageOneIso pq.1 pq.2)
    (fun pq pq' hpq ↦ associatedIso_comm A pq pq' hpq)

/-- The component of the first-page complex comparison is the associated pointwise
first-page comparison. -/
@[simp, stacks 012N "component of the first-page complex comparison"]
theorem associatedIso_app [Abelian C]
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : FilteredComplex.Association K E) (p q : ℤ) :
    HomologicalComplex.Hom.isoApp (associatedIso A) (p, q) = A.pageOneIso p q := by
  apply HomologicalComplex.Hom.isoOfComponents_app

/-- The first-page complex comparisons are natural for association-induced maps of spectral
sequences. -/
@[reassoc, stacks 012O "naturality of the first-page complex comparison"]
theorem associatedIso_hom_naturality [Abelian C]
    {K L : FilteredComplex C} {E E' : CohomologicalSpectralSequence C 0}
    {A : FilteredComplex.Association K E} {B : FilteredComplex.Association L E'}
    {α : K ⟶ L} (φ : FilteredComplex.Association.Hom A B α) :
    φ.hom.hom 1 ≫ (associatedIso B).hom = (associatedIso A).hom ≫ map α := by
  apply HomologicalComplex.hom_ext
  rintro ⟨p, q⟩
  exact φ.pageOne_naturality p q

/-- The inverse first-page complex comparisons are natural for association-induced maps of
spectral sequences. -/
@[reassoc, stacks 012O "inverse naturality of the first-page complex comparison"]
theorem associatedIso_inv_naturality [Abelian C]
    {K L : FilteredComplex C} {E E' : CohomologicalSpectralSequence C 0}
    {A : FilteredComplex.Association K E} {B : FilteredComplex.Association L E'}
    {α : K ⟶ L} (φ : FilteredComplex.Association.Hom A B α) :
    map α ≫ (associatedIso B).inv = (associatedIso A).inv ≫ φ.hom.hom 1 := by
  apply HomologicalComplex.hom_ext
  rintro ⟨p, q⟩
  exact φ.pageOne_inv_naturality p q

/-- Conjugating the explicit boundary-model map by the first-page complex comparisons recovers
the underlying first-page morphism. -/
@[reassoc, stacks 012O "computation of the first-page complex map"]
theorem associatedIso_naturality_inv [Abelian C]
    {K L : FilteredComplex C} {E E' : CohomologicalSpectralSequence C 0}
    {A : FilteredComplex.Association K E} {B : FilteredComplex.Association L E'}
    {α : K ⟶ L} (φ : FilteredComplex.Association.Hom A B α) :
    (associatedIso A).hom ≫ map α ≫ (associatedIso B).inv = φ.hom.hom 1 := by
  apply HomologicalComplex.hom_ext
  rintro ⟨p, q⟩
  exact φ.pageOne_naturality_inv p q

/-- If the differential raises the filtration, then under the canonical first-page
identifications the first differential is the map on graded pieces induced by the original
differential. -/
@[stacks 012N "the first differential when the filtration is raised"]
theorem d_eq_raisedGradedPieceMap [Abelian C]
    {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : FilteredComplex.Association K E) (hK : K.RaisesFiltration) (p q : ℤ) :
    CommSq
      ((E.page 1).d (p, q) (p + 1, q))
      ((RaisesFiltration.Page.One.associatedIso hK A p q).hom)
      ((RaisesFiltration.Page.One.associatedIso hK A (p + 1) q).hom)
      (hK.bidegreeMap p q) := by
  refine ⟨?_⟩
  simp only [RaisesFiltration.Page.One.associatedIso, Iso.trans_hom]
  calc
    _ = (A.pageOneIso p q).hom ≫ Boundary.bidegree K p q ≫
        (RaisesFiltration.Page.One.homologyIso hK (p + 1) q).hom := by
      rw [← Category.assoc, (d_eq_boundary A p q).w, Category.assoc]
    _ = _ := by rw [RaisesFiltration.Page.One.boundary_comm, ← Category.assoc]

end Page.One

end FilteredComplex

end CategoryTheory
