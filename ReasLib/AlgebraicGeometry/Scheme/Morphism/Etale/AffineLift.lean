module

public import ReasLib.RingTheory.RingHom.QuotientLift.LocallyNilpotent.Construction
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Affine schemes from the Jacobian lift

These are the spectra and the actual restriction map of the polynomial/Jacobian
construction. No lift object is selected from essential surjectivity. An explicit
finite dimension-zero submersive presentation is the input. Every étale algebra
admits such a presentation (`Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero`).
The ideal is arbitrary; in particular no finite-order hypothesis is imposed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Etale.PresentationLift

open Algebra.Etale.QuotientConstruction

variable {R S : Type u} [CommRing R] [CommRing S] (I : Ideal R) [Algebra (R ⧸ I) S]
variable [Algebra R S] [IsScalarTower R (R ⧸ I) S]
variable {ι σ : Type u} [Finite ι] [Finite σ]
variable (P : Algebra.SubmersivePresentation (R ⧸ I) S ι σ)

/-- The lifted affine scheme has the explicitly constructed localized quotient as coordinates. -/
noncomputable def scheme : Scheme.{u} := Spec (CommRingCat.of (Ring I P))

/-- Its structure map to the ambient affine base. -/
noncomputable def hom : scheme I P ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Ring I P)))

/-- The original affine scheme maps to the lift by the specified ring reduction. -/
noncomputable def restriction : Spec (CommRingCat.of S) ⟶ scheme I P :=
  Spec.map (CommRingCat.ofHom (reduction I P).toRingHom)

theorem etale_hom (hP : P.dimension = 0) : Etale (hom I P) := by
  letI := etale I P hP
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem restriction_hom : restriction I P ≫ hom I P =
    Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) S)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  dsimp only [restriction, hom, scheme]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  exact reduction_algebraMap I P r

set_option backward.isDefEq.respectTransparency false in
/-- The restriction square is Cartesian, with the prescribed reduction map. -/
theorem isPullback : IsPullback
    (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) S))) (restriction I P)
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) (hom I P) := by
  let Q := R ⧸ I
  let T := Q ⊗[R] Ring I P
  let E : T ≃ₐ[Q] S := tensorEquiv I P
  let e : Spec (CommRingCat.of S) ≅ Spec (CommRingCat.of T) :=
    Scheme.Spec.mapIso E.toRingEquiv.toCommRingCatIso.op
  have H : IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap Q T)))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : Ring I P →ₐ[R] T).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap R Q))) (hom I P) := by
    apply (IsPullback.of_hasPullback
      (Spec.map (CommRingCat.ofHom (algebraMap R Q))) (hom I P)).of_iso
      (pullbackSpecIso R Q (Ring I P)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simpa only [hom, Q, T, Iso.refl_hom, Category.comp_id] using
        (pullbackSpecIso_hom_fst' R Q (Ring I P)).symm
    · simpa only [hom, Q, T, Iso.refl_hom, Category.comp_id,
        AlgHom.toRingHom_eq_coe] using (pullbackSpecIso_hom_snd R Q (Ring I P)).symm
    · simp
    · simp
  apply H.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · change e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Q T)) = _
    change Spec.map (CommRingCat.ofHom E.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Q T)) = _
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact E.commutes r
  · change Spec.map (CommRingCat.ofHom E.toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : Ring I P →ₐ[R] T).toRingHom) = _
    rw [← Spec.map_comp]
    rfl
  · simp [Q, Ideal.Quotient.algebraMap_eq]
  · simp

end AlgebraicGeometry.Etale.PresentationLift

namespace AlgebraicGeometry.Etale.AffinePresentationLift

variable {X Z Y : Scheme.{u}} (i : Z ⟶ X) (g : Y ⟶ Z)

/-- Output of the affine construction, retaining the actual restriction map. -/
structure Data where
  /-- The constructed affine scheme upstairs. -/
  scheme : Scheme.{u}
  affine : IsAffine scheme
  /-- Its structural morphism. -/
  hom : scheme ⟶ X
  /-- The specified map from the original closed fibre. -/
  restriction : Y ⟶ scheme
  etale : Etale hom
  isPullback : IsPullback g restriction i hom

namespace Data

variable {i g} (D : Data i g)

/-- The comparison isomorphism is induced by the specified Cartesian square. -/
noncomputable def comparison : Over.mk g ≅ Over.mk (pullback.fst i D.hom) :=
  Over.isoMk D.isPullback.isoPullback (by exact D.isPullback.isoPullback_hom_fst)

@[reassoc (attr := simp)]
theorem comparison_hom_snd :
    D.comparison.hom.left ≫ pullback.snd i D.hom = D.restriction :=
  D.isPullback.isoPullback_hom_snd

/-- The restriction of any such Cartesian lift is a general thickening. -/
theorem restriction_isThickening [IsThickening i] : IsThickening D.restriction where
  toIsClosedImmersion := MorphismProperty.of_isPullback D.isPullback
    (inferInstance : IsClosedImmersion i)
  toSurjective := MorphismProperty.of_isPullback D.isPullback (inferInstance : Surjective i)

end Data

/-- The coordinate algebra over the ambient affine base, with its prescribed map. -/
abbrev coordinateAlgebra : Algebra Γ(X, ⊤) Γ(Y, ⊤) :=
  ((g.appTop).hom.comp (i.appTop).hom).toAlgebra

/-- The coordinate algebra over the quotient by the kernel of the closed immersion. -/
abbrev quotientCoordinateAlgebra :
    Algebra (Γ(X, ⊤) ⧸ RingHom.ker (i.appTop).hom) Γ(Y, ⊤) :=
  ((g.appTop).hom.comp (RingHom.kerLift (i.appTop).hom)).toAlgebra

/-- The explicit standard presentation required by the affine lifting construction. -/
abbrev Presentation (ι σ : Type u) [Finite σ] :=
  letI := quotientCoordinateAlgebra i g
  Algebra.SubmersivePresentation (Γ(X, ⊤) ⧸ RingHom.ker (i.appTop).hom) Γ(Y, ⊤) ι σ

variable {ι σ : Type u} [Finite ι] [Finite σ] (P : Presentation i g ι σ)

/-- Dimension of the input presentation, with the prescribed coordinate algebra. -/
noncomputable def dimension : ℕ :=
  letI := quotientCoordinateAlgebra i g
  P.dimension

set_option backward.isDefEq.respectTransparency false in
/-- An actual affine extension over the original schemes. Only the input standard
presentation and coefficient lifts are noncanonical; no extension object is chosen.
The closed immersion may be any thickening, with no finite-order hypothesis. -/
noncomputable def data [IsAffine X] [IsAffine Z] [IsAffine Y] [IsClosedImmersion i]
    (hP : dimension i g P = 0) : Data i g := by
  let R := Γ(X, ⊤)
  let J := RingHom.ker (i.appTop).hom
  let Q := R ⧸ J
  letI := coordinateAlgebra i g
  letI := quotientCoordinateAlgebra i g
  letI : IsScalarTower R Q Γ(Y, ⊤) :=
    IsScalarTower.of_algebraMap_eq' (by ext r; rfl)
  let eQ : Q ≃+* Γ(Z, ⊤) :=
    RingHom.quotientKerEquivOfSurjective (i.app_surjective ⊤ (isAffineOpen_top X))
  let eZ : Z ≅ Spec (CommRingCat.of Q) :=
    Z.isoSpec ≪≫ Scheme.Spec.mapIso eQ.toCommRingCatIso.op
  let f := PresentationLift.hom J P ≫ X.isoSpec.inv
  let c := Y.isoSpec.hom ≫ PresentationLift.restriction J P
  have hleft : Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Q Γ(Y, ⊤))) =
      g ≫ eZ.hom := by
    change Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Q Γ(Y, ⊤))) =
      g ≫ Z.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom eQ.toRingHom)
    rw [← Scheme.isoSpec_hom_naturality_assoc g, ← Spec.map_comp]
    rfl
  have hbase : eZ.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      i ≫ X.isoSpec.hom := by
    change (Z.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom eQ.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = _
    rw [Category.assoc, ← Spec.map_comp]
    have he : CommRingCat.ofHom (Ideal.Quotient.mk J) ≫
        CommRingCat.ofHom eQ.toRingHom = i.appTop := by
      ext r
      exact RingHom.quotientKerEquivOfSurjective_apply_mk
        (i.app_surjective ⊤ (isAffineOpen_top X)) r
    rw [he]
    exact Scheme.isoSpec_hom_naturality i
  have H : IsPullback g c i f := by
    apply (PresentationLift.isPullback J P).of_iso'
      Y.isoSpec eZ (Iso.refl _) X.isoSpec
    · exact hleft
    · simp [c]
    · exact hbase
    · simp [f]
  letI : Etale (PresentationLift.hom J P) := PresentationLift.etale_hom J P hP
  exact
    { scheme := PresentationLift.scheme J P
      affine := by dsimp [PresentationLift.scheme]; infer_instance
      hom := f
      restriction := c
      etale := inferInstance
      isPullback := H }

end AlgebraicGeometry.Etale.AffinePresentationLift

namespace AlgebraicGeometry.Etale.PresentationLift

open Algebra.Etale.QuotientConstruction

variable {R S : Type u} [CommRing R] [CommRing S] (I : Ideal R) [Algebra (R ⧸ I) S]
variable [Algebra R S] [IsScalarTower R (R ⧸ I) S]
variable {ι σ : Type u} [Finite ι] [Finite σ]
variable (P : Algebra.SubmersivePresentation (R ⧸ I) S ι σ)

/-- An arbitrary locally nilpotent quotient defines a thickening of spectra. -/
theorem quotient_isThickening (hI : I.IsLocallyNilpotent) :
    IsThickening (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) where
  toIsClosedImmersion := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  toSurjective := ⟨by
    change Function.Surjective (PrimeSpectrum.comap (Ideal.Quotient.mk I))
    rw [← Set.range_eq_univ, range_comap_of_surjective (R ⧸ I) (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    ext p
    simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_univ, iff_true]
    exact hI.le_prime p.asIdeal⟩

/-- The specified restriction is a thickening, without a uniform nilpotence exponent. -/
theorem restriction_isThickening (hI : I.IsLocallyNilpotent) :
    IsThickening (restriction I P) where
  toIsClosedImmersion := MorphismProperty.of_isPullback (isPullback I P)
    (quotient_isThickening I hI).toIsClosedImmersion
  toSurjective := MorphismProperty.of_isPullback (isPullback I P)
    (quotient_isThickening I hI).toSurjective

end AlgebraicGeometry.Etale.PresentationLift
