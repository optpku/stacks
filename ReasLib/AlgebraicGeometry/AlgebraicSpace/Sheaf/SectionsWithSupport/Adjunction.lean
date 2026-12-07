module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.SectionsWithSupport
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.InverseImage.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! # The direct-image adjunction for sections with support on a closed subspace -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

-- Local instance justification (defeq pin): sheaf preadditive inference otherwise differs from the Abelian-induced structures fixed by DerivedCategory.Qh and exact-derived factorization; pin the existing canonical projections consistently for homotopy categories, additive binders, and derived models.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]

/-- Restriction to the open complement kills sections of a direct image from the
closed subspace. This equation supplies a kernel lift, rather than an inverse
selected from an invertibility assertion. -/
theorem directImage_sectionsWithSupportOn_condition :
    let U := OpenSubspace.fromOpens
      ⟨(ClosedSubspace.ofι i).pointsSetᶜ,
        (ClosedSubspace.isClosed_pointsSet (ClosedSubspace.ofι i)).isOpen_compl⟩
    Functor.whiskerLeft (sheafPushforward AddCommGrpCat.{u + 1} i)
      (sheafAdjunction AddCommGrpCat.{u + 1} U.ι).unit = 0 := sorry

set_option backward.isDefEq.respectTransparency false in
/-- On a direct image every section is supported on the closed subspace. The
inverse of the support inclusion is the kernel lift of the identity. -/
def directImage_sectionsWithSupportOnIso :
    sheafPushforward AddCommGrpCat.{u + 1} i ⋙ sectionsWithSupportOn i ≅
      sheafPushforward AddCommGrpCat.{u + 1} i ⋙
        𝟭 (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) := by
  let U := OpenSubspace.fromOpens
    ⟨(ClosedSubspace.ofι i).pointsSetᶜ,
      (ClosedSubspace.isClosed_pointsSet (ClosedSubspace.ofι i)).isOpen_compl⟩
  let η := (sheafAdjunction AddCommGrpCat.{u + 1} U.ι).unit
  let W := (Functor.whiskeringLeft
    (Sheaf (smallEtaleTopology Z) AddCommGrpCat.{u + 1})
    (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})).obj
    (sheafPushforward AddCommGrpCat.{u + 1} i)
  let k := (KernelFork.ofι (kernel.ι η) (kernel.condition η)).map W
  let hk : IsLimit k := KernelFork.mapIsLimit _ (kernelIsKernel η) W
  have hz : W.map η = 0 := by
    exact directImage_sectionsWithSupportOn_condition i
  let s := KernelFork.IsLimit.lift' hk (𝟙 _) ((Category.id_comp _).trans hz)
  letI : Mono k.ι := Fork.IsLimit.mono hk
  let e : k.pt ≅ W.obj (𝟭 (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})) :=
    { hom := k.ι
      inv := s.val
      hom_inv_id := (cancel_mono k.ι).mp (by
        rw [Category.assoc, s.property, Category.comp_id, Category.id_comp])
      inv_hom_id := s.property }
  exact e

/-- The constructed isomorphism retains the support-kernel inclusion. -/
@[simp]
theorem directImage_sectionsWithSupportOnIso_hom :
    (directImage_sectionsWithSupportOnIso i).hom =
      Functor.whiskerLeft (sheafPushforward AddCommGrpCat.{u + 1} i)
        (sectionsWithSupportOnι i) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The support-kernel inclusion is invertible on direct images from the closed subspace. -/
instance directImage_sectionsWithSupportOnι_isIso :
    IsIso (Functor.whiskerLeft (sheafPushforward AddCommGrpCat.{u + 1} i) (sectionsWithSupportOnι i)) :=
  (directImage_sectionsWithSupportOnIso i).isIso_hom

/-- The supported subsheaf is isomorphic to the direct image of its inverse image,
using the inverse-image/direct-image unit. -/
def sectionsWithSupportOnUnitIso :
    sectionsWithSupportOn i ≅ sectionsWithSupport i ⋙ sheafPushforward AddCommGrpCat.{u + 1} i :=
  (Functor.rightUnitor (sectionsWithSupportOn i)).symm ≪≫
    @asIso _ _ _ _
      (Functor.whiskerLeft (sectionsWithSupportOn i) (sheafAdjunction AddCommGrpCat.{u + 1} i).unit)
      (@NatIso.isIso_of_isIso_app _ _ _ _ _ _
        (Functor.whiskerLeft (sectionsWithSupportOn i) (sheafAdjunction AddCommGrpCat.{u + 1} i).unit)
        (fun F ↦ sectionsWithSupportOn_unit_isIso i F)) ≪≫
    (Functor.associator _ _ _).symm

/-- The unit for direct image and sections with support, obtained by inverting
the inverse-image counit and the support inclusion on direct images. -/
def sectionsWithSupportAdjunctionUnit :
    𝟭 (Sheaf (smallEtaleTopology Z) AddCommGrpCat.{u + 1}) ⟶
      sheafPushforward AddCommGrpCat.{u + 1} i ⋙ sectionsWithSupport i :=
  (asIso (sheafAdjunction AddCommGrpCat.{u + 1} i).counit).inv ≫
    Functor.whiskerRight
      ((Functor.rightUnitor (sheafPushforward AddCommGrpCat.{u + 1} i)).inv ≫
        (directImage_sectionsWithSupportOnIso i).inv)
      (sheafInverseImage AddCommGrpCat.{u + 1} i) ≫
    (Functor.associator _ _ _).hom

/-- The counit for direct image and sections with support is the inverse supported
unit followed by the supported-subsheaf inclusion. -/
def sectionsWithSupportAdjunctionCounit :
    sectionsWithSupport i ⋙ sheafPushforward AddCommGrpCat.{u + 1} i ⟶
      𝟭 (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :=
  (sectionsWithSupportOnUnitIso i).inv ≫ sectionsWithSupportOnι i

/-- The support-adjunction unit and counit satisfy the left triangle identity. -/
theorem sectionsWithSupportAdjunction_left_triangle :
    Functor.whiskerRight (sectionsWithSupportAdjunctionUnit i) (sheafPushforward AddCommGrpCat.{u + 1} i) ≫
      (Functor.associator (sheafPushforward AddCommGrpCat.{u + 1} i) (sectionsWithSupport i)
        (sheafPushforward AddCommGrpCat.{u + 1} i)).hom ≫
      Functor.whiskerLeft (sheafPushforward AddCommGrpCat.{u + 1} i) (sectionsWithSupportAdjunctionCounit i) =
    𝟙 (𝟭 (Sheaf (smallEtaleTopology Z) AddCommGrpCat.{u + 1}) ⋙ sheafPushforward AddCommGrpCat.{u + 1} i) := sorry

/-- The support-adjunction unit and counit satisfy the right triangle identity. -/
theorem sectionsWithSupportAdjunction_right_triangle :
    Functor.whiskerLeft (sectionsWithSupport i) (sectionsWithSupportAdjunctionUnit i) ≫
      (Functor.associator (sectionsWithSupport i) (sheafPushforward AddCommGrpCat.{u + 1} i)
        (sectionsWithSupport i)).inv ≫
      Functor.whiskerRight (sectionsWithSupportAdjunctionCounit i) (sectionsWithSupport i) =
    𝟙 (sectionsWithSupport i ⋙ 𝟭 (Sheaf (smallEtaleTopology Z) AddCommGrpCat.{u + 1})) := sorry

/-- Direct image along a closed immersion is left adjoint to sections with support. -/
def sectionsWithSupportAdjunction :
    sheafPushforward AddCommGrpCat.{u + 1} i ⊣ sectionsWithSupport i :=
  Adjunction.mkOfUnitCounit {
    unit := sectionsWithSupportAdjunctionUnit i
    counit := sectionsWithSupportAdjunctionCounit i
    left_triangle := sectionsWithSupportAdjunction_left_triangle i
    right_triangle := sectionsWithSupportAdjunction_right_triangle i }

/-- Sections with support on a closed subspace are additive. -/
instance sectionsWithSupport_additive
    [Abelian (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [Abelian (Sheaf (smallEtaleTopology Z) AddCommGrpCat.{u + 1})]
    [(sheafPushforward AddCommGrpCat.{u + 1} i).Additive] :
    (sectionsWithSupport i).Additive :=
  (sectionsWithSupportAdjunction i).right_adjoint_additive

end AlgebraicGeometry.AlgebraicSpace
