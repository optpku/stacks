module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections.Abelian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pushforward.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.RestrictedPushforward.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RestrictToScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.AffineEtale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Permanence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.AbsoluteAffineDiagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute.Permanence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Small
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Compact
public import Mathlib.Algebra.Category.Grp.Ulift

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.DerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

/-- Pullback along a quasi-compact, quasi-separated morphism preserves compact
objects, since its specified right adjoint preserves small coproducts. -/
theorem isCompactObject_pullback {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [LocallySmall.{u} (DerivedQCoh X)] (E : DerivedQCoh Y) (hE : IsCompactObject E) :
    IsCompactObject ((pullback f).obj E) := by
  let adj := pullbackPushforwardCohomologyAdjunction f
  letI : (pushforwardCohomologyIn f).IsRightAdjoint := adj.isRightAdjoint
  letI : (pushforwardCohomologyIn f).Additive :=
    Functor.additive_of_preserves_binary_products _
  letI : (pullback f).Additive := adj.left_adjoint_additive
  letI : IsCompactObject E := hE
  let e : preadditiveCoyoneda.obj (Opposite.op ((pullback f).obj E)) ≅
      pushforwardCohomologyIn f ⋙ preadditiveCoyoneda.obj (Opposite.op E) :=
    NatIso.ofComponents
      (fun M ↦ (adj.homAddEquiv E M).toAddCommGrpIso)
      (fun g ↦ by
        ext a
        exact adj.homEquiv_naturality_right a g)
  apply IsCompactObject.of_preservesCoproducts_of_locallySmall.{u}
  intro I
  exact CategoryTheory.Limits.preservesColimitsOfShape_of_natIso e.symm

/-- Restriction to an affine scheme uses actual derived pullback followed by the
specified étale-to-Zariski equivalence. No representative or inverse is chosen. -/
def affineSchemeRestriction {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : CategoryTheory.Over S) [AlgebraicGeometry.IsAffine U.left]
    (f : AlgebraicGeometry.AlgebraicSpace.ofOver U ⟶ X) :
    DerivedQCoh X ⥤ Scheme.DerivedQCoh U.left :=
  AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.pullback f ⋙
    AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.spaceToSchemeDerived U

/-- The canonical affine restriction of a compact object remains compact. -/
theorem isCompactObject_affineSchemeRestriction {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : CategoryTheory.Over S) [AlgebraicGeometry.IsAffine U.left]
    (f : AlgebraicGeometry.AlgebraicSpace.ofOver U ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] (E : DerivedQCoh X)
    (hE : IsCompactObject E) :
    IsCompactObject ((affineSchemeRestriction U f).obj E) := by
  letI : LocallySmall.{u} (DerivedQCoh (ofOver U)) :=
    locallySmall_of_faithful (schemeRestrictionEquivalence U).symm.functor
  letI : (schemeRestrictionEquivalence U).symm.functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  exact (schemeRestrictionEquivalence U).symm.isCompactObject_obj _
    (isCompactObject_pullback f E hE)

/-- The scheme affine compact/perfect criterion applies to the actual affine restriction.
This is the affine conclusion in the compact-to-perfect argument, before étale descent. -/
theorem isPerfect_affineSchemeRestriction_of_isCompactObject
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : CategoryTheory.Over S) [AlgebraicGeometry.IsAffine U.left]
    (f : AlgebraicGeometry.AlgebraicSpace.ofOver U ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] (E : DerivedQCoh X)
    (hE : IsCompactObject E) :
    RingedSpace.ModuleDerived.IsPerfect ((affineSchemeRestriction U f).obj E).obj :=
  Scheme.DerivedQCoh.isPerfect_of_isCompactObject
    (isCompactObject_affineSchemeRestriction U f E hE)

/-! The perfect-to-compact direction is checked against the actual full-subcategory
inclusion.  The fixed-left tensor is transported through the canonical braiding to
the fixed-right derived tensor, whose tensor--internal-Hom adjunction supplies the
coproduct preservation. -/

/-- The perfect dual, tensored on the right, stays in the quasi-coherent derived
subcategory. Its object and morphism maps are those of fixed-right derived tensor. -/
def perfectDualTensor {S : Scheme.{u}} {X : AlgebraicSpace S}
    {E : DerivedQCoh X} (hE : ModuleDerived.IsPerfect E.obj) :
    DerivedQCoh X ⥤ DerivedQCoh X :=
  tensorRight ⟨ModuleDerived.dual E.obj,
    (ModuleDerived.isPerfect_dual E.obj hE).quasiCoherent⟩

/-- The canonical braiding changes fixed-right tensor into the fixed-left tensor
appearing in the Hom–H⁰ comparison. -/
def perfectDualTensorInclusionIso {S : Scheme.{u}} {X : AlgebraicSpace S}
    {E : DerivedQCoh X} (hE : ModuleDerived.IsPerfect E.obj) :
    perfectDualTensor hE ⋙ inclusion X ≅
      inclusion X ⋙ DerivedTensor.Bifunctor.leftFunctor (ModuleDerived.dual E.obj) :=
  tensorRight.inclusionIso _ ≪≫
    Functor.isoWhiskerLeft (inclusion X)
      (DerivedTensor.Bifunctor.Right.iso (ModuleDerived.dual E.obj) ≪≫
        NatIso.ofComponents
          (fun M ↦ DerivedTensor.Bifunctor.comm M (ModuleDerived.dual E.obj))
          (fun f ↦ (DerivedTensor.Bifunctor.braiding (C := X.Modules)).hom.naturality
            (Prod.mkHom f (𝟙 (ModuleDerived.dual E.obj)))))

/-- Fixed dual tensor preserves coproducts by the tensor–RHom adjunction and
reflection through the fully faithful quasi-coherent inclusion. -/
theorem perfectDualTensor_preservesCoproducts {S : Scheme.{u}} {X : AlgebraicSpace S}
    {E : DerivedQCoh X} (hE : ModuleDerived.IsPerfect E.obj) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (perfectDualTensor hE) := by
  let D := ModuleDerived.dual E.obj
  letI : PreservesColimitsOfShape (Discrete I) (inclusion X) :=
    inclusion_preservesCoproducts_of_exact X I
  letI : (DerivedTensor.Right.functor D).IsLeftAdjoint :=
    (ModuleDerived.InternalHom.adjunction D).isLeftAdjoint
  letI : PreservesColimitsOfShape (Discrete I) (perfectDualTensor hE ⋙ inclusion X) :=
    preservesColimitsOfShape_of_natIso (tensorRight.inclusionIso _).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (inclusion X)

/-- Restricting the ambient coyoneda to the full subcategory identifies a map
with its underlying derived-module map, with no representative choice. -/
def preadditiveCoyonedaInclusionIso {S : Scheme.{u}} {X : AlgebraicSpace S}
    (E : DerivedQCoh X) :
    preadditiveCoyoneda.obj (Opposite.op E) ≅
      inclusion X ⋙ preadditiveCoyoneda.obj (Opposite.op E.obj) :=
  NatIso.ofComponents
    (fun M ↦ ({ toFun := fun f ↦ f.hom
                invFun := fun f ↦ ObjectProperty.homMk f
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_add' := fun _ _ ↦ rfl } : (E ⟶ M) ≃+ (E.obj ⟶ M.obj)).toAddCommGrpIso)
    (fun _ ↦ by ext; rfl)

/-- The canonical ambient Hom–H⁰ comparison, restricted along the actual
quasi-coherent inclusion and the actual fixed-dual tensor comparison. -/
def perfectHomH0RestrictedIso {S : Scheme.{u}} {X : AlgebraicSpace S}
    {E : DerivedQCoh X} (hE : ModuleDerived.IsPerfect E.obj) :
    preadditiveCoyoneda.obj (Opposite.op E) ≅
      perfectDualTensor hE ⋙ Modules.moduleDerivedQCohGlobalSectionsAb X ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0 ⋙
          AddCommGrpCat.uliftFunctor.{u + 1, u} :=
  preadditiveCoyonedaInclusionIso E ≪≫
    Functor.isoWhiskerLeft (inclusion X) (Modules.perfectHomH0Iso E.obj hE) ≪≫
    Functor.isoWhiskerRight (perfectDualTensorInclusionIso hE).symm
      (Modules.moduleDerivedGlobalSectionsAb X ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0 ⋙
          AddCommGrpCat.uliftFunctor.{u + 1, u})

theorem perfectHomH0_restricted_preservesCoproducts_qcqs
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X]
    {E : DerivedQCoh X} (hE : ModuleDerived.IsPerfect E.obj) (I : Type u) :
    PreservesColimitsOfShape (Discrete I)
      (preadditiveCoyoneda.obj (Opposite.op E)) := by
  letI := perfectDualTensor_preservesCoproducts hE I
  letI := Modules.moduleDerivedGlobalSectionsAb_h0_preservesCoproducts_qcqs X I
  letI : PreservesColimitsOfShape (Discrete I)
      (perfectDualTensor hE ⋙ Modules.moduleDerivedQCohGlobalSectionsAb X ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0 ⋙
          AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
    change PreservesColimitsOfShape (Discrete I)
      ((perfectDualTensor hE ⋙ (Modules.moduleDerivedQCohGlobalSectionsAb X ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0)) ⋙
          AddCommGrpCat.uliftFunctor.{u + 1, u})
    infer_instance
  exact preservesColimitsOfShape_of_natIso (perfectHomH0RestrictedIso hE).symm

theorem isCompactObject_of_isPerfect
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X]
    [LocallySmall.{u} (DerivedQCoh X)]
    {E : DerivedQCoh X} (hE : ModuleDerived.IsPerfect E.obj) :
    IsCompactObject E := by
  apply IsCompactObject.of_preservesCoproducts_of_locallySmall.{u}
  exact perfectHomH0_restricted_preservesCoproducts_qcqs hE

private theorem locallySmall_moduleDerived {S : Scheme.{u}} (X : AlgebraicSpace S) :
    LocallySmall.{u} (ModuleDerived X) := by
  letI : IsGrothendieckAbelian.{u} X.Modules :=
    AlgebraicGeometry.AlgebraicSpace.modulesIsGrothendieckAbelian X
  constructor
  intro K L
  let K₀ := (DerivedCategory.Q (C := X.Modules)).objPreimage K
  let L₀ := (DerivedCategory.Q (C := X.Modules)).objPreimage L
  let K' : HomotopyCategory X.Modules (ComplexShape.up ℤ) :=
    (HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K₀
  let L' : HomotopyCategory X.Modules (ComplexShape.up ℤ) :=
    (HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj L₀
  letI : Localization.HasSmallLocalizedHom.{u}
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) K' L' :=
    DerivedCategory.HomotopyLocalizedHom.of_grothendieck K' L'
  let eK := (DerivedCategory.quotientCompQhIso X.Modules).app K₀ ≪≫
    (DerivedCategory.Q (C := X.Modules)).objObjPreimageIso K
  let eL := (DerivedCategory.quotientCompQhIso X.Modules).app L₀ ≪≫
    (DerivedCategory.Q (C := X.Modules)).objObjPreimageIso L
  have hs : Small.{u} ((DerivedCategory.Qh (C := X.Modules)).obj K' ⟶
      (DerivedCategory.Qh (C := X.Modules)).obj L') :=
    Localization.small_of_hasSmallLocalizedHom
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))
      (DerivedCategory.Qh (C := X.Modules)) K' L'
  letI : Small.{u} ((DerivedCategory.Qh (C := X.Modules)).obj K' ⟶
      (DerivedCategory.Qh (C := X.Modules)).obj L') := hs
  let map : (K ⟶ L) →
      ((DerivedCategory.Qh (C := X.Modules)).obj K' ⟶
        (DerivedCategory.Qh (C := X.Modules)).obj L') :=
    fun f ↦ eK.hom ≫ f ≫ eL.inv
  exact small_of_injective (f := map) (by
    intro f g h
    apply (cancel_mono eL.inv).mp
    apply (cancel_epi eK.hom).mp
    change (eK.hom ≫ f ≫ eL.inv) = (eK.hom ≫ g ≫ eL.inv) at h
    simpa only [Category.assoc] using h)

/-- On an absolutely quasi-compact and quasi-separated algebraic space, a derived
module with quasicoherent cohomology is compact in the quasicoherent derived
category exactly when its underlying derived module is perfect. -/
theorem isCompactObject_iff_isPerfect {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X] (object : DerivedQCoh X) :
    IsCompactObject object ↔ ModuleDerived.IsPerfect object.obj := by
  constructor
  · intro hE
    apply (ModuleDerived.isPerfect_iff_affineEtale object.obj).mpr
    intro U _ f _
    letI : CompactSpace U.left := by infer_instance
    letI : IsQuasiCompact (ofOver U) :=
      AlgebraicGeometry.AlgebraicSpace.instIsQuasiCompact_ofOver U
    have hscheme : RingedSpace.ModuleDerived.IsPerfect
        ((affineSchemeRestriction U f).obj object).obj :=
      isPerfect_affineSchemeRestriction_of_isCompactObject U f object hE
    have hspace : ModuleDerived.IsPerfect ((pullback f).obj object).obj := by
      apply (spaceToSchemeDerived_isPerfect_iff U ((pullback f).obj object)).mp
      simpa [affineSchemeRestriction] using hscheme
    exact hspace
  · intro hE
    letI : LocallySmall.{u} (ModuleDerived X) := locallySmall_moduleDerived X
    letI : LocallySmall.{u} (DerivedQCoh X) :=
      locallySmall_of_faithful (inclusion X)
    exact isCompactObject_of_isPerfect hE

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
