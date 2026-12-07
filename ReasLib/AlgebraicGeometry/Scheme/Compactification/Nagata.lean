module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.OpenCover
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Proper
public import Mathlib.RingTheory.Extension.Presentation.Basic

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of

noncomputable section

/-- Take the scheme-theoretic image of a specified quasi-compact immersion into a
proper scheme. Both the ambient scheme and the interior map are explicit. -/
def ofImmersion {S : Scheme.{u}} {X : Over S} (Y : Over S) (j : X ⟶ Y)
    [IsImmersion j.left] [QuasiCompact j.left] [IsProper Y.hom] : Of S X := by
  let Y' : Over S := Over.mk (j.left.imageι ≫ Y.hom)
  let j' : X ⟶ Y' := Over.homMk j.left.toImage (by
    change j.left.toImage ≫ j.left.imageι ≫ Y.hom = X.hom
    rw [← Category.assoc, j.left.toImage_imageι]
    exact Over.w j)
  letI : IsOpenImmersion j'.left := by
    change IsOpenImmersion j.left.toImage
    infer_instance
  letI : QuasiCompact j'.left := by
    change QuasiCompact j.left.toImage
    infer_instance
  letI : IsProper Y'.hom := by
    change IsProper (j.left.imageι ≫ Y.hom)
    infer_instance
  exact mk S Y' j'

/-- The image compactification has the canonical map to the scheme-theoretic image
as its interior immersion. -/
theorem ofImmersion_ι {S : Scheme.{u}} {X : Over S} (Y : Over S) (j : X ⟶ Y)
    [IsImmersion j.left] [QuasiCompact j.left] [IsProper Y.hom] :
    ι (ofImmersion Y j) = j.left.toImage := rfl

/-- The interior triangle of the image compactification is the given immersion. -/
theorem ofImmersion_ι_imageι {S : Scheme.{u}} {X : Over S} (Y : Over S) (j : X ⟶ Y)
    [IsImmersion j.left] [QuasiCompact j.left] [IsProper Y.hom] :
    ι (ofImmersion Y j) ≫ j.left.imageι = j.left :=
  j.left.toImage_imageι

/-- The algebra structure on global sections induced by the specified structure map. -/
abbrev affineAlgebra {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) : Algebra R Γ(X, ⊤) :=
  (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop).hom).toAlgebra

/-- Local finite type on an affine scheme gives a genuinely finitely generated
algebra of global sections. -/
theorem affineAlgebra_finiteType {R : Type u} [CommRing R] {X : Scheme.{u}}
    [IsAffine X] (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] :
    @Algebra.FiniteType R Γ(X, ⊤) _ _ (affineAlgebra f) := by
  have h := HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f
    (inferInstanceAs (LocallyOfFiniteType f))
  exact h.comp (RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective)

/-- Embed an affine scheme in a projective standard chart using mathlib's finite
presentation of its global-section algebra. The presentation is chosen only from
mathlib's fully proved finite-presentation theorem. -/
def affineEmbedding {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] :
    X ⟶ ProjectiveSpace.scheme R
      (@Algebra.Presentation.ofFinitePresentationVars R Γ(X, ⊤) _ _
        (affineAlgebra f)
        ((@Algebra.FinitePresentation.of_finiteType R Γ(X, ⊤) _ _
          (affineAlgebra f) _).mp (affineAlgebra_finiteType f))) := by
  letI := affineAlgebra f
  letI : Algebra.FiniteType R Γ(X, ⊤) := affineAlgebra_finiteType f
  letI : Algebra.FinitePresentation R Γ(X, ⊤) :=
    (Algebra.FinitePresentation.of_finiteType).mp inferInstance
  let n := Algebra.Presentation.ofFinitePresentationVars R Γ(X, ⊤)
  let P := Algebra.Presentation.ofFinitePresentation R Γ(X, ⊤)
  let g : MvPolynomial (ULift.{u} (Fin n)) R →ₐ[R] Γ(X, ⊤) :=
    (MvPolynomial.aeval P.val).comp
      (MvPolynomial.renameEquiv R Equiv.ulift).toAlgHom
  exact X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g.toRingHom) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of R)).inv ≫
    (ProjectiveSpace.CoordinateChart.iso n 0).inv ≫
    (ProjectiveSpace.coordinateBasicOpen (R := R) n 0).1.ι

/-- The explicitly embedded affine scheme lies over the original affine base. -/
theorem affineEmbedding_over {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] :
    affineEmbedding f ≫ ProjectiveSpace.toSpec R _ = f := by
  letI := affineAlgebra f
  letI : Algebra.FiniteType R Γ(X, ⊤) := affineAlgebra_finiteType f
  letI : Algebra.FinitePresentation R Γ(X, ⊤) :=
    (Algebra.FinitePresentation.of_finiteType).mp inferInstance
  let n := Algebra.Presentation.ofFinitePresentationVars R Γ(X, ⊤)
  let P := Algebra.Presentation.ofFinitePresentation R Γ(X, ⊤)
  let g : MvPolynomial (ULift.{u} (Fin n)) R →ₐ[R] Γ(X, ⊤) :=
    (MvPolynomial.aeval P.val).comp
      (MvPolynomial.renameEquiv R Equiv.ulift).toAlgHom
  have hc : (ProjectiveSpace.CoordinateChart.iso (R := R) n 0).inv ≫
      (ProjectiveSpace.coordinateBasicOpen (R := R) n 0).1.ι ≫
        ProjectiveSpace.toSpec R n =
      (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of R)) ↘ Spec (CommRingCat.of R)) := by
    rw [← ProjectiveSpace.CoordinateChart.comparison_toSpec]
    change (ProjectiveSpace.CoordinateChart.iso (R := R) n 0).inv ≫
      (ProjectiveSpace.CoordinateChart.iso (R := R) n 0).hom ≫ _ = _
    rw [Iso.inv_hom_id_assoc]
  change (X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g.toRingHom) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of R)).inv ≫
    (ProjectiveSpace.CoordinateChart.iso n 0).inv ≫
    (ProjectiveSpace.coordinateBasicOpen (R := R) n 0).1.ι) ≫
      ProjectiveSpace.toSpec R n = f
  simp only [Category.assoc]
  rw [hc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  have hg : CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom g.toRingHom =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop := by
    ext r
    exact g.commutes r
  rw [hg, Spec.map_comp, ← Category.assoc, X.isoSpec_hom_naturality f]
  simp only [Scheme.isoSpec, asIso_hom, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]


/-- The projective-chart embedding is an immersion: its affine part is the
spectrum of the surjective polynomial presentation map. -/
theorem affineEmbedding_isImmersion {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] : IsImmersion (affineEmbedding f) := by
  letI := affineAlgebra f
  letI : Algebra.FiniteType R Γ(X, ⊤) := affineAlgebra_finiteType f
  letI : Algebra.FinitePresentation R Γ(X, ⊤) :=
    (Algebra.FinitePresentation.of_finiteType).mp inferInstance
  let n := Algebra.Presentation.ofFinitePresentationVars R Γ(X, ⊤)
  let P := Algebra.Presentation.ofFinitePresentation R Γ(X, ⊤)
  let g : MvPolynomial (ULift.{u} (Fin n)) R →ₐ[R] Γ(X, ⊤) :=
    (MvPolynomial.aeval P.val).comp
      (MvPolynomial.renameEquiv R Equiv.ulift).toAlgHom
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom g.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _
      (P.toGenerators.aeval_val_surjective.comp
        (MvPolynomial.renameEquiv R Equiv.ulift).surjective)
  change IsImmersion (X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom g.toRingHom) ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of R)).inv ≫
    (ProjectiveSpace.CoordinateChart.iso n 0).inv ≫
    (ProjectiveSpace.coordinateBasicOpen (R := R) n 0).1.ι)
  infer_instance

/-- Compactify an affine scheme locally of finite type over a Noetherian affine
base by its scheme-theoretic closure in the explicit projective chart embedding.
No compactification object is selected from an existence theorem. -/
def ofAffine {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] : Of (Spec (CommRingCat.of R)) (Over.mk f) := by
  letI := affineAlgebra f
  letI : Algebra.FiniteType R Γ(X, ⊤) := affineAlgebra_finiteType f
  letI : Algebra.FinitePresentation R Γ(X, ⊤) :=
    (Algebra.FinitePresentation.of_finiteType).mp inferInstance
  let n := Algebra.Presentation.ofFinitePresentationVars R Γ(X, ⊤)
  let Y : Over (Spec (CommRingCat.of R)) := Over.mk (ProjectiveSpace.toSpec R n)
  let j : Over.mk f ⟶ Y :=
    Over.homMk (affineEmbedding f) (affineEmbedding_over f)
  letI : IsImmersion j.left := affineEmbedding_isImmersion f
  letI : IsProper Y.hom := ProjectiveSpace.toSpec_isProper R n
  letI : QuasiCompact (j.left ≫ Y.hom) :=
    (Over.w j).symm ▸ (inferInstanceAs (QuasiCompact f))
  letI : QuasiCompact j.left := QuasiCompact.of_comp j.left Y.hom
  exact ofImmersion Y j

/-- The ambient of the affine compactification is the actual scheme-theoretic image. -/
theorem ofAffine_ambient {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] :
    (ofAffine f).obj.right.left = (affineEmbedding f).image := rfl

/-- The open immersion of the affine compactification is the canonical image factor. -/
theorem ofAffine_ι {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] :
    ι (ofAffine f) = (affineEmbedding f).toImage := rfl

/-- The proper map is the closed image inclusion followed by the projective projection. -/
theorem ofAffine_hom {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] :
    (ofAffine f).obj.right.hom =
      (affineEmbedding f).imageι ≫ ProjectiveSpace.toSpec R _ := rfl

/-- A separated finite-type morphism to a quasi-compact and quasi-separated scheme admits a
Nagata compactification over its base. -/
theorem nonempty_of_finiteType {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace S] [QuasiSeparatedSpace S]
    [Scheme.Hom.FiniteType f] [IsSeparated f] :
    Nonempty (Of S (Over.mk f)) := sorry

end

end AlgebraicGeometry.Scheme.Compactification.Of
