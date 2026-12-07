module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.ExceptionalDivisor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealStalk

/-!
# Affine charts of blowups

This file defines the canonical affine chart of a chosen blowup associated to an element of the
center ideal on an affine open and characterizes its points using the exceptional divisor.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

open CategoryTheory
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

variable {X : Scheme.{u}} {I : X.IdealSheafData}

namespace Blowup

/-- The affine identification of a Rees presentation respects the base map.
The degree-one compatibility in the presentation is essential here: apply its
linearity to `r * a` and use that the degree-one sections generate the first twist.
This is a property of the supplied presentation, not a new choice of identification. -/
theorem reesPresentation_affineOpenIso_over (π : Blowup X I) (U : X.affineOpens) :
    (π.reesPresentation.affineOpenIso U).hom ≫
        Proj.toSpecZero (ReesAlgebra.Grading.grade (I.ideal U)) ≫
        Spec.map (CommRingCat.ofHom (ReesAlgebra.Grading.zeroAlgebraMap (I.ideal U))) ≫
        U.2.isoSpec.inv =
      π.hom ∣_ (U : X.Opens) := sorry

/-- The canonical open immersion of the affine blowup chart associated to a center element into
the chosen blowup. -/
noncomputable def affineChartι (π : Blowup X I) (U : X.affineOpens) (a : I.ideal U) :
    Spec (.of (affineBlowupChart (I.ideal U) a)) ⟶ π.scheme :=
  Proj.awayι (ReesAlgebra.Grading.grade (I.ideal U))
      (ReesAlgebra.Grading.degreeOne (I.ideal U) a)
      (ReesAlgebra.Grading.degreeOne_mem (I.ideal U) a) Nat.zero_lt_one ≫
    (π.preimageAffineOpenIso U).inv ≫
    (π.hom ⁻¹ᵁ (U : X.Opens)).ι

/-- The specified chart map is an open immersion. -/
instance affineChartι_isOpenImmersion (π : Blowup X I) (U : X.affineOpens)
    (a : I.ideal U) : IsOpenImmersion (π.affineChartι U a) := by
  dsimp only [affineChartι]
  exact @IsOpenImmersion.comp _ _ _ _ _ inferInstance
    (@IsOpenImmersion.comp _ _ _ _ _ inferInstance
      (IsOpenImmersion.ofRestrict π.scheme
        (π.hom ⁻¹ᵁ (U : X.Opens)).isOpenEmbedding))

set_option backward.isDefEq.respectTransparency false in
/-- On the actual affine chart the blowup structure map is induced by the
degree-zero coefficient map. -/
theorem affineChartι_over (π : Blowup X I) (U : X.affineOpens) (a : I.ideal U) :
    π.affineChartι U a ≫ π.hom =
      Spec.map (CommRingCat.ofHom (AffineBlowupChart.algebraMap (I.ideal U) a)) ≫
        U.2.fromSpec := by
  have hover : (π.preimageAffineOpenIso U).inv ≫ π.hom ∣_ (U : X.Opens) =
      Proj.toSpecZero (ReesAlgebra.Grading.grade (I.ideal U)) ≫
        Spec.map (CommRingCat.ofHom (ReesAlgebra.Grading.zeroAlgebraMap (I.ideal U))) ≫
        U.2.isoSpec.inv := by
    rw [Iso.inv_comp_eq]
    exact (reesPresentation_affineOpenIso_over π U).symm
  unfold affineChartι
  simp only [Category.assoc]
  rw [← morphismRestrict_ι π.hom (U : X.Opens),
    ← Category.assoc _ _ (U : X.Opens).ι, hover]
  simp only [Category.assoc]
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp_assoc]
  rfl

/-- The open subset of a chosen blowup covered by the affine chart associated to a center
element. -/
noncomputable def affineChartOpen (π : Blowup X I) (U : X.affineOpens) (a : I.ideal U) :
    π.scheme.Opens :=
  @Scheme.Hom.opensRange _ _ (π.affineChartι U a) (by
    dsimp only [affineChartι]
    exact @IsOpenImmersion.comp _ _ _ _ _ inferInstance
      (@IsOpenImmersion.comp _ _ _ _ _ inferInstance
        (IsOpenImmersion.ofRestrict π.scheme
          (π.hom ⁻¹ᵁ (U : X.Opens)).isOpenEmbedding)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Two charts over the same affine open intersect where the corresponding homogeneous
fraction is invertible. This calculation uses the supplied Rees presentation. -/
theorem affineChartι_preimage_affineChartOpen (π : Blowup X I) (U : X.affineOpens)
    (a b : I.ideal U) :
    π.affineChartι U a ⁻¹ᵁ π.affineChartOpen U b =
      PrimeSpectrum.basicOpen (AffineBlowupChart.basicFraction (I.ideal U) a b) := by
  let g := (π.preimageAffineOpenIso U).inv ≫ (π.hom ⁻¹ᵁ (U : X.Opens)).ι
  have hg : IsOpenImmersion g := by
    dsimp [g]
    infer_instance
  change (Proj.awayι _ _ (ReesAlgebra.Grading.degreeOne_mem _ a) Nat.zero_lt_one ≫ g) ⁻¹ᵁ
    (Proj.awayι _ _ (ReesAlgebra.Grading.degreeOne_mem _ b) Nat.zero_lt_one ≫ g).opensRange = _
  rw [Scheme.Hom.opensRange_comp, Scheme.Hom.comp_preimage,
    Scheme.Hom.preimage_image_eq, Proj.opensRange_awayι,
    Proj.awayι_preimage_basicOpen _ (ReesAlgebra.Grading.degreeOne_mem _ a)
      Nat.zero_lt_one (ReesAlgebra.Grading.degreeOne_mem _ b) Nat.zero_lt_one]
  congr 1
  simp [HomogeneousLocalization.Away.isLocalizationElem, AffineBlowupChart.basicFraction]

/-- A point over an affine open lies in the chart associated to a center element exactly when
the element maps to a nonzerodivisor generating the stalk ideal of the exceptional divisor. -/
theorem mem_affineChartOpen_iff_exceptionalDivisor_stalkIdeal_eq_span
    (π : Blowup X I) (U : X.affineOpens) (a : I.ideal U)
    (x' : π.scheme) (hxU : π.hom x' ∈ (U : Set X)) :
    x' ∈ π.affineChartOpen U a ↔
      let a_x' : π.scheme.presheaf.stalk x' :=
        (Scheme.Hom.stalkMap π.hom x').hom
          (X.presheaf.germ (U : X.Opens) (π.hom x') hxU a.1)
      a_x' ∈ nonZeroDivisors (π.scheme.presheaf.stalk x') ∧
        RingedSpace.idealSheafStalkIdeal π.exceptionalDivisor.toSubobject x' =
          Ideal.span ({a_x'} : Set (π.scheme.presheaf.stalk x')) := sorry

end Blowup

end

end AlgebraicGeometry
