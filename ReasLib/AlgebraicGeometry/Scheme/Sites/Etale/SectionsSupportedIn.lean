module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport

/-!
# Étale sections supported in a subset

Supported sections form an additive subgroup, and restriction takes support
into the inverse image of the original support subset.
-/

public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

namespace SectionsSupportedIn

/-- The zero section has support contained in every subset. -/
private theorem zero_support_subset (U : X.Etale) (Z : Set U.left) :
    (abelianSheafSectionSupport F U 0 : Set U.left) ⊆ Z := by
  have hv : vanishesOn F U 0 ⊤ := by
    unfold vanishesOn
    exact map_zero _
  have ht := le_largestVanishingOpen F U 0 ⊤ hv
  intro x hx
  exact False.elim (hx (ht (by trivial)))

/-- A sum of sections supported in a subset is supported in the same subset. -/
private theorem add_support_subset (U : X.Etale) (Z : Set U.left)
    (σ τ : F.1.obj (op U))
    (hσ : (abelianSheafSectionSupport F U σ : Set U.left) ⊆ Z)
    (hτ : (abelianSheafSectionSupport F U τ : Set U.left) ⊆ Z) :
    (abelianSheafSectionSupport F U (σ + τ) : Set U.left) ⊆ Z := by
  intro x hx
  exact (abelianSheafSectionSupport_add_subset F U σ τ hx).elim (fun h ↦ hσ h) (fun h ↦ hτ h)

set_option backward.isDefEq.respectTransparency false in
/-- The negative of a section supported in a subset is supported in that subset. -/
private theorem neg_support_subset (U : X.Etale) (Z : Set U.left)
    (σ : F.1.obj (op U))
    (hσ : (abelianSheafSectionSupport F U σ : Set U.left) ⊆ Z) :
    (abelianSheafSectionSupport F U (-σ) : Set U.left) ⊆ Z := by
  have hv : vanishesOn F U (-σ) (largestVanishingOpen F U σ) := by
    unfold vanishesOn
    change (F.1.map
      (MorphismProperty.Over.homMk (largestVanishingOpen F U σ).ι :
        Scheme.Etale.mk ((largestVanishingOpen F U σ).ι ≫ U.hom) ⟶ U).op).hom (-σ) = 0
    rw [map_neg]
    simpa only [neg_zero] using congrArg Neg.neg (largestVanishingOpen_spec F U σ)
  have hl := le_largestVanishingOpen F U (-σ) (largestVanishingOpen F U σ) hv
  intro x hx
  apply hσ
  exact fun h ↦ hx (hl h)

end SectionsSupportedIn

/-- The additive group of sections of an abelian sheaf `F` on an object `U` of
`X.Etale` whose étale section support is contained in `Z`. -/
def abelianSheafSectionsSupportedIn (U : X.Etale) (Z : Set U.left) :
    AddSubgroup (F.1.obj (op U)) where
  carrier := {σ | (abelianSheafSectionSupport F U σ : Set U.left) ⊆ Z}
  zero_mem' := SectionsSupportedIn.zero_support_subset F U Z
  add_mem' := fun {σ τ} hσ hτ => SectionsSupportedIn.add_support_subset F U Z σ τ hσ hτ
  neg_mem' := fun {σ} hσ => SectionsSupportedIn.neg_support_subset F U Z σ hσ

/-- Membership in supported étale sections is containment of étale section support. -/
theorem mem_abelianSheafSectionsSupportedIn_iff (U : X.Etale) (Z : Set U.left)
    (σ : F.1.obj (op U)) :
    σ ∈ abelianSheafSectionsSupportedIn F U Z ↔
      (abelianSheafSectionSupport F U σ : Set U.left) ⊆ Z := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along an étale morphism cannot enlarge section support beyond
its inverse image. -/
theorem abelianSheafSectionSupport_restrict_subset {U U' : X.Etale}
    (φ : U' ⟶ U) (σ : F.1.obj (op U)) :
    (abelianSheafSectionSupport F U' (F.1.map φ.op σ) : Set U'.left) ⊆
      φ.left ⁻¹' (abelianSheafSectionSupport F U σ : Set U.left) := by
  let W := largestVanishingOpen F U σ
  let W' : U'.left.Opens := φ.left ⁻¹ᵁ W
  let ψ : Scheme.Etale.mk (W'.ι ≫ U'.hom) ⟶ U' :=
    MorphismProperty.Over.homMk W'.ι
  have hv : vanishesOn F U' (F.1.map φ.op σ) W' := by
    change F.1.map ψ.op (F.1.map φ.op σ) = 0
    have hz := (restrict_eq_zero_iff_image_subset F U σ W
      (largestVanishingOpen_spec F U σ)
      (le_largestVanishingOpen F U σ) (ψ ≫ φ)).2 (by
        rintro _ ⟨z, rfl⟩
        exact z.property)
    simpa only [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply] using hz
  have hl := le_largestVanishingOpen F U' (F.1.map φ.op σ) W' hv
  intro z hz
  exact fun h ↦ hz (hl h)

set_option backward.isDefEq.respectTransparency false in
/-- Section support commutes with restriction on the small étale site. -/
theorem abelianSheafSectionSupport_restrict_eq {U U' : X.Etale}
    (φ : U' ⟶ U) (σ : F.1.obj (op U)) :
    (abelianSheafSectionSupport F U' (F.1.map φ.op σ) : Set U'.left) =
      φ.left ⁻¹' (abelianSheafSectionSupport F U σ : Set U.left) := by
  apply Set.Subset.antisymm (abelianSheafSectionSupport_restrict_subset F φ σ)
  let W := largestVanishingOpen F U σ
  let W' := largestVanishingOpen F U' (F.1.map φ.op σ)
  let ψ : Scheme.Etale.mk (W'.ι ≫ U'.hom) ⟶ U' :=
    MorphismProperty.Over.homMk W'.ι
  have hz : F.1.map (ψ ≫ φ).op σ = 0 := by
    have hv := largestVanishingOpen_spec F U' (F.1.map φ.op σ)
    change F.1.map ψ.op (F.1.map φ.op σ) = 0 at hv
    simpa only [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply] using hv
  have hrange := (restrict_eq_zero_iff_image_subset F U σ W
    (largestVanishingOpen_spec F U σ) (le_largestVanishingOpen F U σ) (ψ ≫ φ)).1 hz
  intro x hx hzero
  exact hx (hrange ⟨⟨x, hzero⟩, rfl⟩)

namespace SectionsSupportedIn

/-- Restriction of a supported section is supported in the inverse-image subset. -/
private theorem restrict_mem {U U' : X.Etale} (φ : U' ⟶ U) (Z : Set U.left)
    (σ : abelianSheafSectionsSupportedIn F U Z) :
    F.1.map φ.op σ.val ∈ abelianSheafSectionsSupportedIn F U' (φ.left ⁻¹' Z) := by
  intro x hx
  exact σ.property (abelianSheafSectionSupport_restrict_subset F φ σ.val hx)

end SectionsSupportedIn

/-- Restriction of supported étale sections along a morphism of `X.Etale`. -/
@[expose]
def restrictSupportedIn {U U' : X.Etale} (φ : U' ⟶ U) (Z : Set U.left) :
    abelianSheafSectionsSupportedIn F U Z →+
      abelianSheafSectionsSupportedIn F U' (φ.left ⁻¹' Z) :=
  ((F.1.map φ.op).hom.restrict (abelianSheafSectionsSupportedIn F U Z)).codRestrict
    (abelianSheafSectionsSupportedIn F U' (φ.left ⁻¹' Z))
    (fun σ ↦ (mem_abelianSheafSectionsSupportedIn_iff F U' (φ.left ⁻¹' Z) _).mpr
      ((abelianSheafSectionSupport_restrict_subset F φ σ.val).trans
        (Set.preimage_mono ((mem_abelianSheafSectionsSupportedIn_iff F U Z σ.val).mp
          σ.property))))

/-- Restriction of supported étale sections acts by the étale sheaf restriction map. -/
theorem restrictSupportedIn_apply {U U' : X.Etale} (φ : U' ⟶ U) (Z : Set U.left)
    (σ : abelianSheafSectionsSupportedIn F U Z) :
    (restrictSupportedIn F φ Z σ).val = F.1.map φ.op σ.val := rfl

end AlgebraicGeometry.Scheme.Etale

end
