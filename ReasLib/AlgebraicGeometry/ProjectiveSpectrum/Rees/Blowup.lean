module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Sober
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Rees.StrictTransform
public import ReasLib.RingTheory.ReesAlgebra.Grading.Zero
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Localization

/-!
# Scheme-theoretic geometry of a Rees blowup

This module records the morphism from the projective spectrum of a Rees algebra
to the affine spectrum of its coefficient ring, together with its restriction
away from the center and the generic-point description of strict transforms.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Polynomial
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.ReesProj

variable {A : Type u} [CommRing A]

/-- The canonical identification of the degree-zero Rees spectrum with the base spectrum. -/
def degreeZeroSpecIso (I : Ideal A) :
    Spec (.of (ReesAlgebra.Grading.grade I 0)) ≅ Spec (.of A) :=
  (Scheme.Spec.mapIso (ReesAlgebra.Grading.degreeZeroRingEquiv I).toCommRingCatIso.op).symm

/-- The canonical morphism from the Rees projective spectrum to the base spectrum. -/
def toSpec (I : Ideal A) :
    Proj (ReesAlgebra.Grading.grade I) ⟶ Spec (.of A) :=
  Proj.toSpecZero (ReesAlgebra.Grading.grade I) ≫ (degreeZeroSpecIso I).hom

/-- The base ideal of a point under the Rees blowup morphism is the contracted homogeneous ideal. -/
theorem toSpec_base_asIdeal (I : Ideal A)
    (x : Proj (ReesAlgebra.Grading.grade I)) :
    ((toSpec I).base x).asIdeal =
      Ideal.comap (algebraMap A (reesAlgebra I)) x.asHomogeneousIdeal.toIdeal := by
  let 𝒜 := ReesAlgebra.Grading.grade I
  let y : (Proj.basicOpen 𝒜 1).toScheme :=
    ((Scheme.topIso (Proj 𝒜)).inv ≫ (Scheme.isoOfEq _ (Proj.basicOpen_one 𝒜)).inv) x
  have hy : y.1 = x := by
    dsimp only [y]
    simp only [Scheme.Hom.comp_apply, Scheme.isoOfEq_inv, Scheme.homOfLE_apply]
    exact congrArg (fun f : Proj 𝒜 ⟶ Proj 𝒜 => f x) (Scheme.topIso (Proj 𝒜)).inv_hom_id
  ext a
  change ReesAlgebra.Grading.zeroAlgebraMap I a ∈
    ((Proj.toSpecZero 𝒜).base x).asIdeal ↔ _
  change HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (1 : reesAlgebra I))
    (ReesAlgebra.Grading.zeroAlgebraMap I a) ∈
      ((ProjectiveSpectrum.Proj.toSpec 𝒜 1).base y).asIdeal ↔ _
  refine (ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 y
    ⟨0, ReesAlgebra.Grading.zeroAlgebraMap I a, 1, one_mem _⟩).trans ?_
  change algebraMap A (reesAlgebra I) a ∈ y.1.asHomogeneousIdeal ↔ _
  rw [hy]
  exact Iff.rfl

/-- The open complement of the center in the base affine scheme. -/
def openAway (I : Ideal A) : (Spec (.of A)).Opens where
  carrier := (PrimeSpectrum.zeroLocus (I : Set A))ᶜ
  is_open' := (PrimeSpectrum.isClosed_zeroLocus (I : Set A)).isOpen_compl

/-- The carrier of the open complement is the complement of the center's zero locus. -/
theorem coe_openAway (I : Ideal A) :
    (openAway I : Set (Spec (.of A))) = (PrimeSpectrum.zeroLocus (I : Set A))ᶜ := rfl

/-- A base point lies in the open complement exactly when its prime avoids the center. -/
theorem mem_openAway_iff (I : Ideal A) (ξ : Spec (.of A)) :
    ξ ∈ openAway I ↔ ¬ I ≤ ξ.asIdeal := by
  exact not_congr (PrimeSpectrum.mem_zeroLocus ξ (I : Set A))

/-- For a generic point, avoiding the center is equivalent to the closed set not lying in it. -/
theorem genericPoint_mem_openAway_iff_not_subset (I : Ideal A)
    {Z : Set (Spec (.of A))} {ξ : Spec (.of A)} (hξ : IsGenericPoint ξ Z) :
    ξ ∈ openAway I ↔ ¬ Z ⊆ PrimeSpectrum.zeroLocus (I : Set A) := by
  exact not_congr (hξ.mem_closed_set_iff (PrimeSpectrum.isClosed_zeroLocus (I : Set A)))

/-- For a generic point, avoiding the center is equivalent to meeting the open complement. -/
theorem genericPoint_mem_openAway_iff_nonempty (I : Ideal A)
    {Z : Set (Spec (.of A))} {ξ : Spec (.of A)} (hξ : IsGenericPoint ξ Z) :
    ξ ∈ openAway I ↔ (Z ∩ openAway I).Nonempty := by
  exact hξ.mem_open_set_iff (openAway I).isOpen

/-- For a generic point, avoiding the center is equivalent to not belonging to its zero locus. -/
theorem genericPoint_mem_openAway_iff_not_mem_zeroLocus (I : Ideal A)
    {Z : Set (Spec (.of A))} {ξ : Spec (.of A)} (hξ : IsGenericPoint ξ Z) :
    ξ ∈ openAway I ↔ ξ ∉ PrimeSpectrum.zeroLocus (I : Set A) := Iff.rfl

/-- The Rees blowup morphism restricts to a homeomorphism away from the center. -/
theorem isHomeomorph_restrict_openAway (I : Ideal A) :
    IsHomeomorph (toSpec I ∣_ openAway I).base := sorry

/-- Every point outside the center has a unique preimage under the Rees blowup morphism. -/
theorem existsUnique_preimage (I : Ideal A) {ξ : Spec (.of A)} (hξ : ξ ∈ openAway I) :
    ∃! x : Proj (ReesAlgebra.Grading.grade I), toSpec I x = ξ := by
  obtain ⟨x, hx⟩ := (isHomeomorph_restrict_openAway I).surjective ⟨ξ, hξ⟩
  have hx' : toSpec I x.1 = ξ := by
    simpa only [morphismRestrict_base_coe] using congrArg Subtype.val hx
  refine ⟨x.1, hx', ?_⟩
  intro y hy
  have hyU : y ∈ (toSpec I ⁻¹ᵁ openAway I) := by
    change toSpec I y ∈ openAway I
    rw [hy]
    exact hξ
  have hyx : (toSpec I ∣_ openAway I) ⟨y, hyU⟩ =
      (toSpec I ∣_ openAway I) x := by
    apply Subtype.ext
    simpa only [morphismRestrict_base_coe] using hy.trans hx'.symm
  exact congrArg Subtype.val ((isHomeomorph_restrict_openAway I).injective hyx)

/-- An irreducible closed set meeting the open complement has strict transform equal to the
closure of the point above its generic point. -/
theorem strictTransform_eq_closure_singleton (I : Ideal A)
    {Z : Set (Spec (.of A))} {ξ : Spec (.of A)}
    {ξ' : Proj (ReesAlgebra.Grading.grade I)} (hξ : IsGenericPoint ξ Z)
    (hU : ξ ∈ openAway I) (hξ' : toSpec I ξ' = ξ) :
    ReesAlgebra.strictTransform I Z = closure {ξ'} := by
  have hmap : ReesAlgebra.toSpec I = (toSpec I).base := by
    funext x
    apply PrimeSpectrum.ext
    exact (toSpec_base_asIdeal I x).symm
  rw [ReesAlgebra.strictTransform_def, hmap]
  have hxU : ξ' ∈ (toSpec I ⁻¹ᵁ openAway I) := by
    change toSpec I ξ' ∈ openAway I
    rw [hξ']
    exact hU
  let ξU : (toSpec I ⁻¹ᵁ openAway I).toScheme := ⟨ξ', hxU⟩
  have hhome := isHomeomorph_restrict_openAway I
  have hind := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    hhome.continuous hhome.injective hhome.isOpenMap).isInducing
  apply subset_antisymm
  · apply closure_minimal ?_ isClosed_closure
    intro y hy
    let yU : (toSpec I ⁻¹ᵁ openAway I).toScheme := ⟨y, hy.2⟩
    have hs : (toSpec I ∣_ openAway I) ξU ⤳ (toSpec I ∣_ openAway I) yU := by
      apply (subtype_specializes_iff _ _).mpr
      simpa only [morphismRestrict_base_coe, ξU, yU, hξ'] using hξ.specializes hy.1
    exact specializes_iff_mem_closure.mp
      ((subtype_specializes_iff ξU yU).mp (hind.specializes_iff.mp hs))
  · apply closure_mono
    intro y hy
    obtain rfl : y = ξ' := hy
    exact ⟨hξ' ▸ hξ.mem, hξ' ▸ hU⟩

end AlgebraicGeometry.ReesProj

namespace AlgebraicGeometry.ReesProj

open AffineBlowupChart

variable {A : Type u} [CommRing A]

/-- The parameter chart `D₊(s t)` of the Rees blowup with center `(I,s)`. -/
def parameterChart (I : Ideal A) : Scheme :=
  Spec (.of (Parameter.chart I))

/-- The parameter chart is an actual homogeneous basic open in the Rees projective spectrum. -/
def parameterChartInclusion (I : Ideal A) : parameterChart I ⟶
    Proj (ReesAlgebra.Grading.grade (Parameter.center I)) :=
  Proj.awayι (ReesAlgebra.Grading.grade (Parameter.center I))
    (ReesAlgebra.Grading.degreeOne (Parameter.center I) (Parameter.parameter I))
    (ReesAlgebra.Grading.degreeOne_mem (Parameter.center I) (Parameter.parameter I))
    Nat.zero_lt_one

/-- The special fibre of the parameter chart, defined by the equation `s=0`. -/
def parameterChartSpecialFiber (I : Ideal A) : Scheme :=
  Spec (.of (Parameter.specialFiber I))

/-- The quotient homomorphism gives the inclusion of the special fibre into the chart. -/
def parameterChartSpecialFiberInclusion (I : Ideal A) :
    parameterChartSpecialFiber I ⟶ parameterChart I :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {Parameter.s I})))

/-- The normal-cone comparison is induced by the specified coefficient homomorphism. -/
def normalConeToParameterSpecialFiber (I : Ideal A) :
    Spec (.of (Ideal.AssociatedGraded.ring I)) ⟶ parameterChartSpecialFiber I :=
  Spec.map (CommRingCat.ofHom (Parameter.toGraded I))

/-- The normal-cone comparison is an isomorphism with the coefficient-extraction forward
map and the explicit fraction-formula reverse map. -/
def normalConeParameterSpecialFiberIso (I : Ideal A) :
    Spec (.of (Ideal.AssociatedGraded.ring I)) ≅ parameterChartSpecialFiber I :=
  Scheme.Spec.mapIso (Parameter.specialFiberIso I).op

/-- The scheme isomorphism retains the specified coefficient comparison as its forward map. -/
@[simp] theorem normalConeParameterSpecialFiberIso_hom (I : Ideal A) :
    (normalConeParameterSpecialFiberIso I).hom = normalConeToParameterSpecialFiber I := rfl

/-- On the affine parameter chart, the normal cone maps into the Rees blowup by the
coefficient comparison, quotient inclusion, and actual basic-open inclusion. -/
def normalConeToParameterBlowup (I : Ideal A) :
    Spec (.of (Ideal.AssociatedGraded.ring I)) ⟶
      Proj (ReesAlgebra.Grading.grade (Parameter.center I)) :=
  normalConeToParameterSpecialFiber I ≫ parameterChartSpecialFiberInclusion I ≫
    parameterChartInclusion I

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero structural map on the normal-cone parameter chart is evaluation at `s = 0`. -/
theorem normalConeToParameterBlowup_toSpec (I : Ideal A) :
    normalConeToParameterBlowup I ≫
      Proj.toSpecZero (ReesAlgebra.Grading.grade (AffineBlowupChart.Parameter.center I)) ≫
      Spec.map (CommRingCat.ofHom (ReesAlgebra.Grading.zeroAlgebraMap _)) =
    Spec.map (CommRingCat.ofHom (algebraMap A (Ideal.AssociatedGraded.ring I))) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) := by
  have hs : (AffineBlowupChart.Parameter.chartToGraded I).comp
      (AffineBlowupChart.algebraMap (AffineBlowupChart.Parameter.center I)
        (AffineBlowupChart.Parameter.parameter I)) =
      (algebraMap A (Ideal.AssociatedGraded.ring I)).comp (Polynomial.evalRingHom 0) := by
    apply RingHom.ext
    intro p
    exact AffineBlowupChart.Parameter.chartToGraded_algebraMap I p
  simp only [normalConeToParameterBlowup, parameterChartInclusion, Category.assoc,
    normalConeToParameterSpecialFiber, parameterChartSpecialFiberInclusion]
  rw [← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero]
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom
    ((AffineBlowupChart.Parameter.chartToGraded I).comp
      (AffineBlowupChart.algebraMap (AffineBlowupChart.Parameter.center I)
        (AffineBlowupChart.Parameter.parameter I)))) = _
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hs

set_option backward.isDefEq.respectTransparency false in
/-- The normal-cone/special-fibre comparison commutes with coefficient localization. -/
theorem normalConeToParameterSpecialFiber_localization (I : Ideal A) (M : Submonoid A) :
    Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
        (algebraMap A (Localization M)) Ideal.le_comap_map)) ≫
        normalConeToParameterSpecialFiber I =
      normalConeToParameterSpecialFiber (I.map (algebraMap A (Localization M))) ≫
        Spec.map (CommRingCat.ofHom (Parameter.specialFiberMap I
          (I.map (algebraMap A (Localization M)))
          (algebraMap A (Localization M)) Ideal.le_comap_map)) := by
  simpa only [normalConeToParameterSpecialFiber, parameterChartSpecialFiber, CommRingCat.ofHom_comp,
    AlgebraicGeometry.Spec.map_comp]
    using congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (Parameter.toGraded_localization I M).symm

end AlgebraicGeometry.ReesProj
