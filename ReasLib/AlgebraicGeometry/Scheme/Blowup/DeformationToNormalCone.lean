module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Projective
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily.Section
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.IsoOverOpen.BaseChange

/-!
# The canonical blowup at infinity

For a closed immersion `i : Z ⟶ X` over an arbitrary scheme `S`, the deformation construction
starts with `Bl_{∞(Z)}(X ×ₛ ℙ¹ₛ)`. The scheme, map, and local charts below reuse the canonical
Rees construction. No separatedness of `X ⟶ S` is needed: an immersion can first be replaced
by its closed immersion `liftCoborder` into its open coborder.

This module supplies only the blowup layer of Stacks, Section 0FBG. The normal-cone embedding
and its comparison with the infinity fibre belong to the normal-cone layer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Blowup.DeformationToNormalCone

set_option backward.isDefEq.respectTransparency false

variable {S X Z : Scheme.{u}}

/-- The infinity section is closed over any base, since the projective-line projection is
separated. This imposes no separatedness condition on `p`. -/
theorem infinitySection_isClosedImmersion (p : X ⟶ S) :
    IsClosedImmersion (ProjectiveLineFamily.infinitySection (Over.mk p)) := by
  haveI : IsSeparated (pullback.fst p (ProjectiveSpace.toBase 1 S)) := by
    exact MorphismProperty.pullback_fst _ _
      (MorphismProperty.pullback_fst (terminal.from S) _
        (inferInstanceAs (IsSeparated
          (terminal.from (ProjectiveSpace.scheme (ULift.{u} ℤ) 1)))))
  haveI : IsClosedImmersion
      (ProjectiveLineFamily.infinitySection (Over.mk p) ≫
        pullback.fst p (ProjectiveSpace.toBase 1 S)) := by
    have h : ProjectiveLineFamily.infinitySection (Over.mk p) ≫
        pullback.fst p (ProjectiveSpace.toBase 1 S) = 𝟙 X :=
      pullback.lift_fst _ _ _
    rw [h]
    exact MorphismProperty.id_mem @IsClosedImmersion X
  exact IsClosedImmersion.of_comp (ProjectiveLineFamily.infinitySection (Over.mk p))
    (pullback.fst p (ProjectiveSpace.toBase 1 S))

/-- The specified inclusion of the center at infinity. -/
def infinityCenterInclusion (p : X ⟶ S) (i : Z ⟶ X) :
    Z ⟶ ProjectiveLineFamily.space (Over.mk p) :=
  i ≫ ProjectiveLineFamily.infinitySection (Over.mk p)

theorem infinityCenterInclusion_isClosedImmersion (p : X ⟶ S) (i : Z ⟶ X)
    [IsClosedImmersion i] : IsClosedImmersion (infinityCenterInclusion p i) := by
  letI := infinitySection_isClosedImmersion p
  dsimp [infinityCenterInclusion]
  infer_instance

/-- The actual ideal of `∞(Z)`, obtained from the specified inclusion. -/
def infinityCenter (p : X ⟶ S) (i : Z ⟶ X) :
    (ProjectiveLineFamily.space (Over.mk p)).IdealSheafData :=
  (infinityCenterInclusion p i).ker

/-- The canonical Rees blowup, without a second gluing construction or a chosen presentation. -/
@[implicit_reducible] def infinityBlowup (p : X ⟶ S) (i : Z ⟶ X) : Scheme.{u} :=
  Blowup.reesScheme (infinityCenter p i)

/-- The canonical blowup map to the projective-line family. -/
def infinityBlowupMap (p : X ⟶ S) (i : Z ⟶ X) :
    infinityBlowup p i ⟶ ProjectiveLineFamily.space (Over.mk p) :=
  Blowup.reesπ (infinityCenter p i)

theorem infinityBlowupMap_isBlowup (p : X ⟶ S) (i : Z ⟶ X) :
    IsBlowup (infinityBlowupMap p i) (infinityCenter p i) :=
  Blowup.reesπ_isBlowup (infinityCenter p i)

/-- The structure map of the blowup to the ambient scheme. -/
def infinityBlowupToX (p : X ⟶ S) (i : Z ⟶ X) : infinityBlowup p i ⟶ X :=
  infinityBlowupMap p i ≫ pullback.fst p (ProjectiveSpace.toBase 1 S)

/-- The deformation is a scheme over the original base. -/
def infinityBlowupToBase (p : X ⟶ S) (i : Z ⟶ X) : infinityBlowup p i ⟶ S :=
  infinityBlowupToX p i ≫ p

/-- The local Rees-Proj model is the existing canonical affine-open comparison. -/
def infinityBlowupAffineOpenIso (p : X ⟶ S) (i : Z ⟶ X)
    (U : (ProjectiveLineFamily.space (Over.mk p)).affineOpens) :
    (infinityBlowupMap p i ⁻¹ᵁ
      (U : (ProjectiveLineFamily.space (Over.mk p)).Opens)).toScheme ≅
        Proj (ReesAlgebra.Grading.grade ((infinityCenter p i).ideal U)) :=
  Blowup.reesAffineOpenIso (infinityCenter p i) U

/-- The affine comparison respects the specified structure map. -/
theorem infinityBlowupAffineOpenIso_over (p : X ⟶ S) (i : Z ⟶ X)
    (U : (ProjectiveLineFamily.space (Over.mk p)).affineOpens) :
    (infinityBlowupAffineOpenIso p i U).hom ≫
      Blowup.ReesGluing.toAffineOpen (infinityCenter p i) U =
        infinityBlowupMap p i ∣_ (U : (ProjectiveLineFamily.space (Over.mk p)).Opens) :=
  Blowup.reesAffineOpenIso_hom_over (infinityCenter p i) U

/-- Finite type of the original closed center implies finite type of its inclusion at infinity.
Locally the new ideal is `(I, s)` in `A[s]` (Stacks 0FBG). -/
theorem infinityCenter_isFiniteType (p : X ⟶ S) (i : Z ⟶ X) [IsClosedImmersion i]
    (hi : i.ker.IsFiniteType) : (infinityCenter p i).IsFiniteType := sorry

theorem infinityBlowupMap_projective (p : X ⟶ S) (i : Z ⟶ X) [IsClosedImmersion i]
    (hi : i.ker.IsFiniteType) : Projective (infinityBlowupMap p i) :=
  Blowup.projective_of_isBlowup _ (infinityBlowupMap_isBlowup p i)
    (infinityCenter_isFiniteType p i hi)

theorem infinityBlowupMap_proper (p : X ⟶ S) (i : Z ⟶ X) [IsClosedImmersion i]
    (hi : i.ker.IsFiniteType) : IsProper (infinityBlowupMap p i) :=
  (infinityBlowupMap_projective p i hi).isProper

/-- The affine parameter part `X ×ₛ 𝔸¹ₛ`, the complement of the infinity section.
This is relative affineness over `X`; the ambient scheme need not be affine. -/
def affinePart (p : X ⟶ S) : (ProjectiveLineFamily.space (Over.mk p)).Opens :=
  ⟨((ProjectiveLineFamily.infinitySection (Over.mk p)).ker.support :
      Set (ProjectiveLineFamily.space (Over.mk p)))ᶜ,
    (ProjectiveLineFamily.infinitySection (Over.mk p)).ker.support.2.isOpen_compl⟩

/-- The affine parameter part is the actual complement of the specified infinity section. -/
theorem affinePart_coe (p : X ⟶ S) :
    (affinePart p : Set (ProjectiveLineFamily.space (Over.mk p))) =
      (Set.range (ProjectiveLineFamily.infinitySection (Over.mk p)))ᶜ := by
  letI := infinitySection_isClosedImmersion p
  change ((ProjectiveLineFamily.infinitySection (Over.mk p)).ker.support :
    Set (ProjectiveLineFamily.space (Over.mk p)))ᶜ = _
  rw [Scheme.Hom.support_ker,
    (ProjectiveLineFamily.infinitySection (Over.mk p)).isClosedEmbedding.isClosed_range.closure_eq]

/-- The center at infinity is disjoint from the affine parameter part. -/
theorem affinePart_le_compl_center (p : X ⟶ S) (i : Z ⟶ X) :
    affinePart p ≤ ⟨((infinityCenter p i).support :
        Set (ProjectiveLineFamily.space (Over.mk p)))ᶜ,
      (infinityCenter p i).support.2.isOpen_compl⟩ := by
  intro x hx hxcenter
  exact hx (Scheme.IdealSheafData.support_antitone
    (i.le_ker_comp (ProjectiveLineFamily.infinitySection (Over.mk p))) hxcenter)

/-- The specified blowup map is invertible on the affine parameter part, without any
finite-type hypothesis. -/
theorem infinityBlowupMap_isIso_affinePart (p : X ⟶ S) (i : Z ⟶ X) :
    IsIso (infinityBlowupMap p i ∣_ affinePart p) := by
  letI := infinityBlowupMap_isBlowup p i
  exact Scheme.Hom.isIso_restrict_of_le _ (affinePart_le_compl_center p i)
    (IsBlowup.isIso_restrict_compl_support (I := infinityCenter p i))

/-- The inverse is that of the specified restriction of the canonical blowup map (D1). -/
def affinePartIso (p : X ⟶ S) (i : Z ⟶ X) :
    (infinityBlowupMap p i ⁻¹ᵁ affinePart p).toScheme ≅ (affinePart p).toScheme :=
  @asIso _ _ _ _ (infinityBlowupMap p i ∣_ affinePart p)
    (infinityBlowupMap_isIso_affinePart p i)

@[reassoc (attr := simp)]
theorem affinePartIso_hom_inv (p : X ⟶ S) (i : Z ⟶ X) :
    (infinityBlowupMap p i ∣_ affinePart p) ≫ (affinePartIso p i).inv = 𝟙 _ :=
  (affinePartIso p i).hom_inv_id

@[reassoc (attr := simp)]
theorem affinePartIso_inv_hom (p : X ⟶ S) (i : Z ⟶ X) :
    (affinePartIso p i).inv ≫ (infinityBlowupMap p i ∣_ affinePart p) = 𝟙 _ :=
  (affinePartIso p i).inv_hom_id

end AlgebraicGeometry.Blowup.DeformationToNormalCone
