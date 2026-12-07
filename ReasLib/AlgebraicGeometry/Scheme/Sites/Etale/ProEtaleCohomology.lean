module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleComparison

/-!
# Cohomology of étale-to-pro-étale inverse images

On an affine scheme, inverse images of injective abelian étale sheaves have
vanishing pro-étale cohomology in positive degrees.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- Use the given sheafification certificate for pro-étale abelian sheaves before
trying the concrete-category construction, whose covering shapes may be larger
than the coefficient universe. -/
instance (priority := 3000) ProEt.hasWeakSheafify_addCommGrp_of_hasSheafify
    (X : Scheme.{u}) [HasSheafify (ProEt.topology X) AddCommGrpCat.{u}] :
    HasWeakSheafify (ProEt.topology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

/-- On an affine scheme, the inverse image of an injective abelian sheaf on the
small étale site has zero pro-étale cohomology in every positive degree. -/
theorem etaleToProEtPullback_injective_isZero_cohomology
    (X : Scheme.{u}) [IsAffine X]
    [∀ F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, (etaleToProEt X).op.HasLeftKanExtension F]
    [HasSheafify (ProEt.topology X) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (ProEt.topology X) AddCommGrpCat.{u})]
    (I : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective I]
    {p : ℕ} (hp : 0 < p) :
    IsZero (((etaleToProEtPullback X AddCommGrpCat.{u}).obj I).H' p (ProEt.mk (𝟙 X))) :=
  sorry

end AlgebraicGeometry.Scheme
