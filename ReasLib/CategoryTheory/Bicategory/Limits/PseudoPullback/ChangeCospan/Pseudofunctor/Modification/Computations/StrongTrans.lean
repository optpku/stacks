module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan.Pseudofunctor.Modification.Construction.StrongTrans
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan.Pseudofunctor.Modification.Computations.Action
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Strong-transformation computations for readable change-of-cospan modifications

This leaf records the fields and functoriality formulas of the packaged
`changeCospan.modification.strongTrans`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory.CospanTransform

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

/-- The object component of a readable modification strong transformation is
the corresponding contravariant cone morphism.
-/
@[simp]
theorem changeCospan.modification.strongTrans.app
    {ψ φ : CospanTransform f g f' g'} (Γ : ψ ⟶ φ)
    (S : PseudoPullbackCone f g) :
    (changeCospan.modification.strongTrans Γ).app S =
      changeCospan.modification.map Γ S := sorry

/-- The naturality isomorphism of a readable modification strong
transformation is the explicit readable naturality isomorphism.
-/
@[simp]
theorem changeCospan.modification.strongTrans.naturality
    {ψ φ : CospanTransform f g f' g'} (Γ : ψ ⟶ φ)
    {S T : PseudoPullbackCone f g} (u : S ⟶ T) :
    (changeCospan.modification.strongTrans Γ).naturality u =
      changeCospan.modification.naturality Γ u := sorry

/-- Readable change of cospan sends an identity modification to the identity
strong transformation.
-/
@[simp]
theorem changeCospan.modification.strongTrans.id
    (ψ : CospanTransform f g f' g') :
    changeCospan.modification.strongTrans (𝟙 ψ) =
      Pseudofunctor.StrongTrans.id
        (changeCospan.pseudofunctor ψ) := sorry

/-- The object component of the strong transformation induced by an identity
modification is the identity readable cone morphism.
-/
@[simp]
theorem changeCospan.modification.strongTrans.id.app
    (ψ : CospanTransform f g f' g')
    (S : PseudoPullbackCone f g) :
    (changeCospan.modification.strongTrans (𝟙 ψ)).app S =
      𝟙 (S.changeCospan ψ) := sorry

/-- Object components reverse vertical composition up to the canonical
unitor comparison of readable cone morphisms. -/
abbrev changeCospan.modification.strongTrans.comp.app
    {ψ φ χ : CospanTransform f g f' g'}
    (Γ : ψ ⟶ φ) (Δ : φ ⟶ χ)
    (S : PseudoPullbackCone f g) :
    (changeCospan.modification.strongTrans (Γ ≫ Δ)).app S ≅
      (changeCospan.modification.strongTrans Δ).app S ≫
        (changeCospan.modification.strongTrans Γ).app S :=
  changeCospan.modification.map.comp Γ Δ S

/-- Naturality of the readable composition comparison. -/
theorem changeCospan.modification.strongTrans.comp.naturality
    {ψ φ χ : CospanTransform f g f' g'}
    (Γ : ψ ⟶ φ) (Δ : φ ⟶ χ)
    {S T : PseudoPullbackCone f g} (u : S ⟶ T) :
    (changeCospan.pseudofunctor χ).map u ◁
          (changeCospan.modification.strongTrans.comp.app Γ Δ T).hom ≫
        ((Pseudofunctor.StrongTrans.vcomp
          (changeCospan.modification.strongTrans Δ)
          (changeCospan.modification.strongTrans Γ)).naturality u).hom =
      ((changeCospan.modification.strongTrans (Γ ≫ Δ)).naturality u).hom ≫
        (changeCospan.modification.strongTrans.comp.app Γ Δ S).hom ▷
          (changeCospan.pseudofunctor ψ).map u := sorry

/-- Readable modification strong transformations reverse vertical composition
up to an invertible modification with the explicit pointwise unitor comparison. -/
def changeCospan.modification.strongTrans.comp
    {ψ φ χ : CospanTransform f g f' g'}
    (Γ : ψ ⟶ φ) (Δ : φ ⟶ χ) :
    @Iso _ Pseudofunctor.StrongTrans.homCategoryOwner
      (changeCospan.modification.strongTrans (Γ ≫ Δ))
      (Pseudofunctor.StrongTrans.vcomp
        (changeCospan.modification.strongTrans Δ)
        (changeCospan.modification.strongTrans Γ)) :=
  Pseudofunctor.StrongTrans.isoMk
    (changeCospan.modification.strongTrans.comp.app Γ Δ)
    (changeCospan.modification.strongTrans.comp.naturality Γ Δ)

end Bicategory.PseudoPullbackCone

end CategoryTheory
