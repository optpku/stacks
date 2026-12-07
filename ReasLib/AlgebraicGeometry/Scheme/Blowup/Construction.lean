module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Rees.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily.Section
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.Basis.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# Canonical global Rees blowups

Compatibility interfaces for the canonical Rees construction in `Blowup.Rees`
and the infinity blowup of the specified kernel ideal. This module does not
construct a second gluing diagram or a second deformation space.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

variable {X X' : Scheme.{u}} {I : X.IdealSheafData}

namespace Blowup

namespace Construction

/-! Compatibility names for the Rees owner, valid for arbitrary quasi-coherent centers. -/
namespace ReesGluing

set_option backward.isDefEq.respectTransparency false

/-- Restriction acts on a Rees polynomial by restricting each coefficient. -/
def sectionRestrict (I : X.IdealSheafData) {U V : X.affineOpens} (h : U ≤ V) :
    ReesAlgebra.Grading.grade (I.ideal V) →+*ᵍ ReesAlgebra.Grading.grade (I.ideal U) :=
  Blowup.ReesGluing.sectionRestrict I h

/-- Restriction to an affine open generates the target irrelevant ideal.
This is the localization property of the powers of a quasi-coherent ideal. -/
theorem irrelevant_le_map_sectionRestrict (I : X.IdealSheafData)
    {U V : X.affineOpens} (h : U ≤ V) :
    HomogeneousIdeal.irrelevant (ReesAlgebra.Grading.grade (I.ideal U)) ≤
      (HomogeneousIdeal.irrelevant (ReesAlgebra.Grading.grade (I.ideal V))).map
        (sectionRestrict I h) :=
  Blowup.ReesGluing.irrelevant_le_map_sectionRestrict I h

/-- The actual morphism of projective spectra induced by coefficient restriction. -/
def transition (I : X.IdealSheafData) {U V : X.affineOpens} (h : U ≤ V) :
    Proj (ReesAlgebra.Grading.grade (I.ideal U)) ⟶
      Proj (ReesAlgebra.Grading.grade (I.ideal V)) :=
  Blowup.ReesGluing.transition I h

/-- On homogeneous affine charts, transition maps are the Spec maps of homogeneous
localization of the coefficient restriction. -/
theorem awayι_transition (I : X.IdealSheafData) {U V : X.affineOpens} (h : U ≤ V)
    {n : ℕ} (hn : 0 < n) (a : reesAlgebra (I.ideal V))
    (ha : a ∈ ReesAlgebra.Grading.grade (I.ideal V) n) :
    Proj.awayι (ReesAlgebra.Grading.grade (I.ideal U)) (sectionRestrict I h a)
        ((sectionRestrict I h).2 ha) hn ≫ transition I h =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (sectionRestrict I h) a)) ≫
        Proj.awayι (ReesAlgebra.Grading.grade (I.ideal V)) a ha hn :=
  Blowup.ReesGluing.awayι_transition I h hn a ha

/-- The structural map of the affine Rees model comes from its degree-zero scalars. -/
def toAffineOpen (I : X.IdealSheafData) (U : X.affineOpens) :
    Proj (ReesAlgebra.Grading.grade (I.ideal U)) ⟶ (U : X.Opens).toScheme :=
  Blowup.ReesGluing.toAffineOpen I U

/-- The affine Rees models form cartesian squares along inclusions of affine opens. -/
theorem isPullback_transition (I : X.IdealSheafData)
    {U V : X.affineOpens} (h : U ≤ V) :
    CategoryTheory.IsPullback (transition I h) (toAffineOpen I U) (toAffineOpen I V)
      (X.homOfLE h) :=
  Blowup.ReesGluing.isPullback_transition I h

/-- Coefficient restrictions compose, hence so do the induced projective-spectrum maps. -/
theorem sectionRestrict_comp (I : X.IdealSheafData)
    {U V W : X.affineOpens} (h : U ≤ V) (k : V ≤ W) :
    sectionRestrict I (h.trans k) = (sectionRestrict I h).comp (sectionRestrict I k) :=
  Blowup.ReesGluing.sectionRestrict_comp I h k

/-- The induced projective-spectrum restrictions compose. -/
theorem transition_comp (I : X.IdealSheafData)
    {U V W : X.affineOpens} (h : U ≤ V) (k : V ≤ W) :
    transition I (h.trans k) = transition I h ≫ transition I k :=
  Blowup.ReesGluing.transition_comp I h k

/-- Restricting coefficients along the identity is the identity graded map. -/
theorem sectionRestrict_id (I : X.IdealSheafData) (U : X.affineOpens) :
    sectionRestrict I (le_refl U) = GradedRingHom.id _ := by
  apply GradedRingHom.ext
  intro x
  apply Subtype.ext
  change Polynomial.map (X.presheaf.map (𝟙 (U : X.Opens)).op).hom x.1 = x.1
  simp

/-- Transitions along identity inclusions are identity maps. -/
theorem transition_id (I : X.IdealSheafData) (U : X.affineOpens) :
    transition I (le_refl U) = 𝟙 _ := by
  change Proj.map (sectionRestrict I (le_refl U))
    (irrelevant_le_map_sectionRestrict I (le_refl U)) = 𝟙 _
  simpa only [sectionRestrict_id] using
    (Proj.map_id (𝒜 := ReesAlgebra.Grading.grade (I.ideal U)))

/-- The native relative-gluing diagram consists of the actual affine Rees projective spectra. -/
@[implicit_reducible] def nativeData (I : X.IdealSheafData) : X.directedAffineCover.RelativeGluingData :=
  Blowup.ReesGluing.nativeData I

end ReesGluing

/-- The scheme constructed by gluing the affine Rees projective spectra. -/
@[implicit_reducible] def reesScheme (I : X.IdealSheafData) : Scheme.{u} :=
  Blowup.reesScheme I

/-- The global structural morphism is the descent of the explicit affine Rees maps. -/
def reesπ (I : X.IdealSheafData) : reesScheme I ⟶ X :=
  Blowup.reesπ I

/-- The local identification is the canonical comparison of two pullbacks of the affine open. -/
def reesAffineOpenIso (I : X.IdealSheafData) (U : X.affineOpens) :
    (reesπ I ⁻¹ᵁ (U : X.Opens)).toScheme ≅
      Proj (ReesAlgebra.Grading.grade (I.ideal U)) :=
  Blowup.reesAffineOpenIso I U

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem reesAffineOpenIso_inv_ι (I : X.IdealSheafData) (U : X.affineOpens) :
    (reesAffineOpenIso I U).inv ≫ (reesπ I ⁻¹ᵁ (U : X.Opens)).ι =
      CategoryTheory.Limits.colimit.ι (ReesGluing.nativeData I).functor U :=
  Blowup.reesAffineOpenIso_inv_ι I U

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem reesAffineOpenIso_inv_over (I : X.IdealSheafData) (U : X.affineOpens) :
    (reesAffineOpenIso I U).inv ≫ reesπ I ∣_ (U : X.Opens) =
      ReesGluing.toAffineOpen I U :=
  Blowup.reesAffineOpenIso_inv_over I U

/-- The affine identification computes the restriction of the global structure morphism. -/
theorem reesAffineOpenIso_hom_over (I : X.IdealSheafData) (U : X.affineOpens) :
    (reesAffineOpenIso I U).hom ≫ ReesGluing.toAffineOpen I U =
      reesπ I ∣_ (U : X.Opens) :=
  Blowup.reesAffineOpenIso_hom_over I U

/-- Transitions of the constructed blowup are the actual coefficient-restriction maps. -/
theorem reesAffineOpenIso_transition (I : X.IdealSheafData)
    {U V : X.affineOpens} (h : U ≤ V) :
    (reesAffineOpenIso I U).inv ≫
        (reesScheme I).homOfLE ((reesπ I).preimage_mono h) ≫
        (reesAffineOpenIso I V).hom = ReesGluing.transition I h :=
  Blowup.reesAffineOpenIso_transition I h

/-- The explicitly glued Rees morphism satisfies the blowup universal property.
The property is kept separate from the scheme and morphism data above. -/
theorem reesπ_isBlowup (I : X.IdealSheafData) : IsBlowup (reesπ I) I :=
  Blowup.reesπ_isBlowup I

end Construction


/-- The ideal sheaf cut out by a map into `X` followed by the relative infinity
section of `X ×ₛ ℙ¹ₛ`. -/
noncomputable def Construction.infinityCenter {S X Z : Scheme.{u}}
    (p : X ⟶ S) (i : Z ⟶ X) :
    (ProjectiveLineFamily.space (Over.mk p)).IdealSheafData :=
  (i ≫ ProjectiveLineFamily.infinitySection (Over.mk p)).ker

/-- The scheme obtained by gluing the affine Rees-Proj charts for the fixed
infinity center. -/
noncomputable def Construction.infinityBlowup {S X Z : Scheme.{u}}
    (p : X ⟶ S) (i : Z ⟶ X) : Scheme.{u} :=
  Blowup.reesScheme (Construction.infinityCenter p i)

/-- The structural map of `infinityBlowup` to `X ×ₛ ℙ¹ₛ`. -/
noncomputable def Construction.infinityBlowupMap {S X Z : Scheme.{u}}
    (p : X ⟶ S) (i : Z ⟶ X) :
    Construction.infinityBlowup p i ⟶ ProjectiveLineFamily.space (Over.mk p) :=
  Blowup.reesπ (Construction.infinityCenter p i)

@[simp]
theorem Construction.infinityBlowupMap_isBlowup {S X Z : Scheme.{u}}
    (p : X ⟶ S) (i : Z ⟶ X) :
    IsBlowup (Construction.infinityBlowupMap p i)
      (i ≫ ProjectiveLineFamily.infinitySection (Over.mk p)).ker :=
  Blowup.reesπ_isBlowup (Construction.infinityCenter p i)

/-- The affine Rees-Proj chart of the fixed infinity blowup over an affine open. -/
noncomputable def Construction.infinityBlowupAffineOpenIso {S X Z : Scheme.{u}}
    (p : X ⟶ S) (i : Z ⟶ X)
    (U : (ProjectiveLineFamily.space (Over.mk p)).affineOpens) :
    ((Construction.infinityBlowupMap p i) ⁻¹ᵁ
        (U : (ProjectiveLineFamily.space (Over.mk p)).Opens)).toScheme ≅
      Proj (ReesAlgebra.Grading.grade ((Construction.infinityCenter p i).ideal U)) :=
  Blowup.reesAffineOpenIso (Construction.infinityCenter p i) U

@[simp]
theorem Construction.infinityBlowupAffineOpenIso_over {S X Z : Scheme.{u}}
    (p : X ⟶ S) (i : Z ⟶ X)
    (U : (ProjectiveLineFamily.space (Over.mk p)).affineOpens) :
    (Construction.infinityBlowupAffineOpenIso p i U).hom ≫
        Construction.ReesGluing.toAffineOpen (Construction.infinityCenter p i) U =
      Construction.infinityBlowupMap p i ∣_
        (U : (ProjectiveLineFamily.space (Over.mk p)).Opens) :=
  Blowup.reesAffineOpenIso_hom_over (Construction.infinityCenter p i) U

end Blowup

end

end AlgebraicGeometry
