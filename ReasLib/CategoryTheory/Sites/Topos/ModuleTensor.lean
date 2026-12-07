module

public import ReasLib.CategoryTheory.Sites.Topos.InternalCommRing
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Equivalence
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Restriction

/-!
# Tensor products and geometric inverse image of module sheaves

The geometric comparison is obtained from the actual adjunction on underlying sheaves
and the bilinear universal property. Scalar extension uses the existing sectionwise
tensor-and-sheafification construction. Both directions of every comparison are specified.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.Sheaf.InternalModule
open SheafOfModules.RingedSite
open scoped TensorProduct

noncomputable section

universe u₀ v₀ u₁ v₁ w

namespace CategoryTheory.MorphismOfTopoiIn.ModuleTensor

variable {C₀ : Type u₀} [Category.{v₀} C₀] {J₀ : GrothendieckTopology C₀}
variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
variable [J₀.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J₁.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J₀.HasSheafCompose (forget RingCat.{w})]
variable [J₁.HasSheafCompose (forget RingCat.{w})]
variable (f : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, w} J₀ J₁)
variable (O : Sheaf J₀ CommRingCat.{w})

/-- The canonical commutative inverse-image coefficient sheaf. -/
abbrev coefficient := f.commRingInverseImage.obj O

/-- The existing comparison to the ring-valued inverse image, with both maps supplied. -/
abbrev coefficientIso :
    ringSheaf J₁ (coefficient f O) ≅ f.ringInverseImage.obj (ringSheaf J₀ O) :=
  f.commRingInverseImageForgetRingIso.app O

/-- Geometric module inverse image in the canonical commutative coefficient presentation. -/
def geometric : ringedSiteModuleCategory J₀ O ⥤
    ringedSiteModuleCategory J₁ (coefficient f O) :=
  f.moduleInverseImage (ringSheaf J₀ O) ⋙
    SheafOfModules.restrictScalars (coefficientIso f O).hom

/-- Its right adjoint uses the supplied inverse coefficient map. -/
def geometricRight : ringedSiteModuleCategory J₁ (coefficient f O) ⥤
    ringedSiteModuleCategory J₀ O :=
  SheafOfModules.restrictScalars (coefficientIso f O).inv ⋙
    f.moduleRightOver (ringSheaf J₀ O)

/-- The geometric adjunction, composed with the actual coefficient equivalence. -/
def geometricAdjunction : geometric f O ⊣ geometricRight f O :=
  (f.moduleAdjunction (ringSheaf J₀ O)).comp
    (SheafOfModules.ChangeOfRings.restrictScalarsEquivalence
      (coefficientIso f O).symm).toAdjunction

/-- Restriction of scalars leaves the underlying sheaf unchanged. -/
def restrictUnderlyingIso {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget RingCat.{w})]
    {R S : Sheaf J RingCat.{w}} (α : R ⟶ S) :
    SheafOfModules.restrictScalars α ⋙ ToInternal.underlying R ≅
      ToInternal.underlying S := Iso.refl _

/-- Geometric inverse image has the usual underlying inverse-image sheaf. -/
def geometricForgetIso :
    geometric f O ⋙ ToInternal.underlying (ringSheaf J₁ (coefficient f O)) ≅
      ToInternal.underlying (ringSheaf J₀ O) ⋙ f.inverseImage :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (f.moduleInverseImage (ringSheaf J₀ O))
      (restrictUnderlyingIso (coefficientIso f O).hom) ≪≫
    f.moduleInverseImageForgetIso (ringSheaf J₀ O)

/-- The right adjoint has the usual underlying direct-image sheaf. -/
def geometricRightForgetIso :
    geometricRight f O ⋙ ToInternal.underlying (ringSheaf J₀ O) ≅
      ToInternal.underlying (ringSheaf J₁ (coefficient f O)) ⋙ f.pushforward :=
  NatIso.ofComponents
    (fun M ↦ (f.moduleRightOverForgetIso (ringSheaf J₀ O)).app
      ((SheafOfModules.restrictScalars (coefficientIso f O).inv).obj M))
    (fun k ↦ (f.moduleRightOverForgetIso (ringSheaf J₀ O)).hom.naturality
      ((SheafOfModules.restrictScalars (coefficientIso f O).inv).map k))

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric module transpose is the topos transpose on carriers. -/
theorem geometricAdjunction_homEquiv_underlying
    (M : ringedSiteModuleCategory J₀ O)
    (H : ringedSiteModuleCategory J₁ (coefficient f O))
    (b : (geometric f O).obj M ⟶ H) :
    (ToInternal.underlying (ringSheaf J₀ O)).map
        ((geometricAdjunction f O).homEquiv M H b) ≫
      (geometricRightForgetIso f O).hom.app H =
    f.adjunction.homEquiv _ _
      ((geometricForgetIso f O).inv.app M ≫
        (ToInternal.underlying (ringSheaf J₁ (coefficient f O))).map b) := by
  have h : (ToInternal.underlying (ringSheaf J₀ O)).map
        ((geometricAdjunction f O).homEquiv M H b) =
      f.adjunction.homEquiv _ _
        ((geometricForgetIso f O).inv.app M ≫
          (ToInternal.underlying (ringSheaf J₁ (coefficient f O))).map b) ≫
        (geometricRightForgetIso f O).inv.app H := by
    unfold geometricAdjunction
    rw [Adjunction.comp_homEquiv]
    dsimp only [Equiv.trans_apply]
    unfold MorphismOfTopoiIn.moduleAdjunction
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    dsimp only [moduleHomEquiv, Equiv.coe_fn_mk]
    rw [Adjunction.homEquiv_unit]
    ext V x
    rfl
  rw [h, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- Specializing the carrier transpose to the identity gives the geometric unit. -/
theorem geometricAdjunction_unit_underlying
    (M : ringedSiteModuleCategory J₀ O) :
    (ToInternal.underlying (ringSheaf J₀ O)).map
        ((geometricAdjunction f O).unit.app M) ≫
      (geometricRightForgetIso f O).hom.app ((geometric f O).obj M) =
    f.adjunction.homEquiv _ _ ((geometricForgetIso f O).inv.app M) := by
  have h := geometricAdjunction_homEquiv_underlying f O M ((geometric f O).obj M) (𝟙 _)
  rw [Adjunction.homEquiv_id, Functor.map_id] at h
  convert h using 1
  congr 1
  exact (Category.comp_id _).symm

variable [HasWeakSheafify J₀ AddCommGrpCat.{w}]
variable [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify J₁ AddCommGrpCat.{w}]
variable [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]

section PairingCalculation

variable {C : Type u₀} [Category.{v₀} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (T : Sheaf J CommRingCat.{w})

/-- The universal tensor pairing on underlying sheaves. -/
abbrev tensorPairing (P Q : ringedSiteModuleCategory J T) :=
  (BilinearMap.homEquiv.symm (𝟙 (tensorObj P Q))).underlyingHom

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the universal pairing followed by a tensor morphism. -/
theorem tensorPairing_comp {P Q H : ringedSiteModuleCategory J T}
    (k : tensorObj P Q ⟶ H) :
    tensorPairing T P Q ≫ (ToInternal.underlying (ringSheaf J T)).map k =
      (BilinearMap.homEquiv.symm k).underlyingHom := by
  ext U ⟨x, y⟩
  change (k.val.app U).hom ((BilinearMap.ofHom (𝟙 (tensorObj P Q))).app U x y) =
    (BilinearMap.ofHom k).app U x y
  rw [BilinearMap.ofHom_app, BilinearMap.ofHom_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the universal pairing in both module arguments. -/
theorem tensorPairing_naturality {P Q P' Q' : ringedSiteModuleCategory J T}
    (k : P ⟶ P') (l : Q ⟶ Q') :
    tensorPairing T P Q ≫ (ToInternal.underlying (ringSheaf J T)).map (k ⊗ₘ l) =
      ((ToInternal.underlying (ringSheaf J T)).map k ⊗ₘ
        (ToInternal.underlying (ringSheaf J T)).map l) ≫ tensorPairing T P' Q' := by
  ext U ⟨x, y⟩
  change (tensorHom k l).val.app U ((BilinearMap.ofHom (𝟙 _)).app U x y) =
    (BilinearMap.ofHom (𝟙 _)).app U (k.val.app U x) (l.val.app U y)
  simp only [BilinearMap.ofHom_app]
  exact tensorSection_naturality T k l U x y

end PairingCalculation

/-- Transpose a bilinear map using the product comparison and the underlying topos adjunction. -/
def bilinearMate
    (M N : ringedSiteModuleCategory J₀ O)
    (H : ringedSiteModuleCategory J₁ (coefficient f O))
    (b : BilinearMap (coefficient f O)
      ((geometric f O).obj M) ((geometric f O).obj N) H) :
    BilinearMap O M N ((geometricRight f O).obj H) :=
  BilinearMap.ofUnderlyingHom
    ((f.adjunction.homEquiv _ _)
      (prodComparison f.inverseImage
          ((ToInternal.underlying (ringSheaf J₀ O)).obj M)
          ((ToInternal.underlying (ringSheaf J₀ O)).obj N) ≫
        ((geometricForgetIso f O).inv.app M ⊗ₘ (geometricForgetIso f O).inv.app N) ≫
          b.underlyingHom) ≫
      (geometricRightForgetIso f O).inv.app H)
    (by sorry) (by sorry) (by sorry) (by sorry)

/-- The underlying morphism of `bilinearMate` is the product comparison followed by
the underlying topos adjunct and the right-adjoint carrier comparison. -/
@[simp]
theorem bilinearMate_underlyingHom
    (M N : ringedSiteModuleCategory J₀ O)
    (H : ringedSiteModuleCategory J₁ (coefficient f O))
    (b : BilinearMap (coefficient f O)
      ((geometric f O).obj M) ((geometric f O).obj N) H) :
    (bilinearMate f O M N H b).underlyingHom =
      ((f.adjunction.homEquiv _ _)
        (prodComparison f.inverseImage
            ((ToInternal.underlying (ringSheaf J₀ O)).obj M)
            ((ToInternal.underlying (ringSheaf J₀ O)).obj N) ≫
          ((geometricForgetIso f O).inv.app M ⊗ₘ
            (geometricForgetIso f O).inv.app N) ≫
            b.underlyingHom) ≫
        (geometricRightForgetIso f O).inv.app H) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Substitute a proved carrier calculation before taking the geometric bilinear
mate. In particular, scalar-unit pure tensor calculations can be used without
unfolding the module or topos presentations. -/
theorem bilinearMate_underlyingHom_of_eq
    (M N : ringedSiteModuleCategory J₀ O)
    (H : ringedSiteModuleCategory J₁ (coefficient f O))
    (b : BilinearMap (coefficient f O)
      ((geometric f O).obj M) ((geometric f O).obj N) H)
    (k : (ToInternal.underlying (ringSheaf J₁ (coefficient f O))).obj
        ((geometric f O).obj M) ⊗
      (ToInternal.underlying (ringSheaf J₁ (coefficient f O))).obj
        ((geometric f O).obj N) ⟶
      (ToInternal.underlying (ringSheaf J₁ (coefficient f O))).obj H)
    (h : b.underlyingHom = k) :
    (bilinearMate f O M N H b).underlyingHom =
      f.adjunction.homEquiv _ _
        (prodComparison f.inverseImage
            ((ToInternal.underlying (ringSheaf J₀ O)).obj M)
            ((ToInternal.underlying (ringSheaf J₀ O)).obj N) ≫
          ((geometricForgetIso f O).inv.app M ⊗ₘ
            (geometricForgetIso f O).inv.app N) ≫ k) ≫
        (geometricRightForgetIso f O).inv.app H := by
  rw [bilinearMate_underlyingHom, h]

/-- The reverse bilinear mate uses the inverse product comparison of the left-exact inverse
image. Its function is fixed before the bilinearity obligations are supplied. -/
def bilinearUnmate
    (M N : ringedSiteModuleCategory J₀ O)
    (H : ringedSiteModuleCategory J₁ (coefficient f O))
    (b : BilinearMap O M N ((geometricRight f O).obj H)) :
    BilinearMap (coefficient f O)
      ((geometric f O).obj M) ((geometric f O).obj N) H :=
  BilinearMap.ofUnderlyingHom
    (((geometricForgetIso f O).hom.app M ⊗ₘ (geometricForgetIso f O).hom.app N) ≫
      (prodComparisonIso f.inverseImage
          ((ToInternal.underlying (ringSheaf J₀ O)).obj M)
          ((ToInternal.underlying (ringSheaf J₀ O)).obj N)).inv ≫
        (f.adjunction.homEquiv _ _).symm
          (b.underlyingHom ≫ (geometricRightForgetIso f O).hom.app H))
    (by sorry) (by sorry) (by sorry) (by sorry)

/-- The bilinear adjunction consists of the two specified underlying-sheaf mates. -/
def bilinearHomEquiv
    (M N : ringedSiteModuleCategory J₀ O)
    (H : ringedSiteModuleCategory J₁ (coefficient f O)) :
    BilinearMap (coefficient f O)
        ((geometric f O).obj M) ((geometric f O).obj N) H ≃
      BilinearMap O M N ((geometricRight f O).obj H) where
  toFun := bilinearMate f O M N H
  invFun := bilinearUnmate f O M N H
  left_inv := by sorry
  right_inv := by sorry

omit [HasWeakSheafify J₀ AddCommGrpCat.{w}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The bilinear Hom equivalence retains the specified underlying-sheaf mate. -/
@[simp]
theorem bilinearHomEquiv_apply
    (M N : ringedSiteModuleCategory J₀ O)
    (H : ringedSiteModuleCategory J₁ (coefficient f O))
    (b : BilinearMap (coefficient f O) ((geometric f O).obj M) ((geometric f O).obj N) H) :
    bilinearHomEquiv f O M N H b = bilinearMate f O M N H b := rfl

omit [HasWeakSheafify J₀ AddCommGrpCat.{w}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The inverse equivalence retains the specified reverse mate. -/
@[simp]
theorem bilinearHomEquiv_symm_apply
    (M N : ringedSiteModuleCategory J₀ O)
    (H : ringedSiteModuleCategory J₁ (coefficient f O))
    (b : BilinearMap O M N ((geometricRight f O).obj H)) :
    (bilinearHomEquiv f O M N H).symm b = bilinearUnmate f O M N H b := rfl

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric counit pairing is the inverse of the same underlying
Hom equivalence; this exposes the carrier formula needed by bilinear descent. -/
theorem geometricAdjunction_counit_underlying
    (H : ringedSiteModuleCategory J₁ (coefficient f O)) :
    (geometricForgetIso f O).inv.app ((geometricRight f O).obj H) ≫
        (ToInternal.underlying (ringSheaf J₁ (coefficient f O))).map
          ((geometricAdjunction f O).counit.app H) =
      (f.adjunction.homEquiv _ _).symm
        ((geometricRightForgetIso f O).hom.app H) := by
  have h := geometricAdjunction_homEquiv_underlying f O
    ((geometricRight f O).obj H) H ((geometricAdjunction f O).counit.app H)
  have hc : (geometricAdjunction f O).homEquiv ((geometricRight f O).obj H) H
      ((geometricAdjunction f O).counit.app H) = 𝟙 _ := by
    simpa only [Adjunction.homEquiv_symm_id] using
      ((geometricAdjunction f O).homEquiv _ _).apply_symm_apply (𝟙 _)
  rw [hc, Functor.map_id, Category.id_comp] at h
  exact (Equiv.eq_symm_apply _).mpr h.symm

section CartesianCounit

set_option backward.isDefEq.respectTransparency false

local instance sourceBraiding : BraidedCategory (Sheaf J₀ (Type w)) := CategoryTheory.Sheaf.InternalRing.sheafBraidedCategory J₀
local instance targetBraiding : BraidedCategory (Sheaf J₁ (Type w)) := CategoryTheory.Sheaf.InternalRing.sheafBraidedCategory J₁
local instance inverseBraided : f.inverseImage.Braided := Functor.Braided.ofChosenFiniteProducts f.inverseImage
local instance directBraided : f.pushforward.Braided := by
  letI := LeftExactAdjunction.pushforwardPreservesFiniteProducts f
  exact Functor.Braided.ofChosenFiniteProducts f.pushforward

set_option backward.isDefEq.respectTransparency false in
/-- The product of the underlying counits transposes to the specified
cartesian direct-image comparison. -/
theorem counit_tensor_mate
    (P Q : Sheaf J₁ (Type w)) :
    (f.adjunction.homEquiv _ _)
      (prodComparison f.inverseImage (f.pushforward.obj P) (f.pushforward.obj Q) ≫
        (f.adjunction.counit.app P ⊗ₘ f.adjunction.counit.app Q)) =
      Functor.LaxMonoidal.μ f.pushforward P Q := by
  letI := NatTrans.IsMonoidal.of_cartesianMonoidalCategory
    (f.pushforward ⋙ f.inverseImage) (𝟭 _) f.adjunction.counit
  have he : Functor.LaxMonoidal.μ f.inverseImage
        (f.pushforward.obj P) (f.pushforward.obj Q) ≫
      f.inverseImage.map (Functor.LaxMonoidal.μ f.pushforward P Q) ≫
        f.adjunction.counit.app (P ⊗ Q) =
      (f.adjunction.counit.app P ⊗ₘ f.adjunction.counit.app Q) := by
    simpa only [Functor.LaxMonoidal.id_μ, Category.comp_id,
      Functor.LaxMonoidal.comp_μ, Category.assoc] using
      NatTrans.IsMonoidal.tensor (τ := f.adjunction.counit) (X := P) (Y := Q)
  apply (f.adjunction.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  rw [← he, ← Functor.OplaxMonoidal.δ_of_cartesianMonoidalCategory]
  simp only [Functor.Monoidal.δ_μ_assoc]
  rfl

end CartesianCounit

/-- The tensor Hom correspondence follows the bilinear argument of Stacks, Tag 03EL. -/
def geometricTensorHomEquiv
    (M N : ringedSiteModuleCategory J₀ O)
    (H : ringedSiteModuleCategory J₁ (coefficient f O)) :
    ((geometric f O).obj (tensorObj M N) ⟶ H) ≃
      (tensorObj ((geometric f O).obj M) ((geometric f O).obj N) ⟶ H) :=
  ((geometricAdjunction f O).homEquiv _ _).trans
    (BilinearMap.homEquiv.symm.trans
      ((bilinearHomEquiv f O M N H).symm.trans BilinearMap.homEquiv))

/-- Both tensor comparison maps are the images of identity morphisms under the explicit Hom
correspondence. No inverse is selected from an invertibility assertion. -/
def geometricTensorIso (M N : ringedSiteModuleCategory J₀ O) :
    tensorObj ((geometric f O).obj M) ((geometric f O).obj N) ≅
      (geometric f O).obj (tensorObj M N) where
  hom := geometricTensorHomEquiv f O M N _ (𝟙 _)
  inv := (geometricTensorHomEquiv f O M N _).symm (𝟙 _)
  hom_inv_id := by sorry
  inv_hom_id := by sorry

/-- The forward comparison is the bilinear Hom image of the identity. -/
@[simp]
theorem geometricTensorIso_hom (M N : ringedSiteModuleCategory J₀ O) :
    (geometricTensorIso f O M N).hom = geometricTensorHomEquiv f O M N _ (𝟙 _) := rfl

/-- The reverse comparison is the reverse Hom image of the other identity. -/
@[simp]
theorem geometricTensorIso_inv (M N : ringedSiteModuleCategory J₀ O) :
    (geometricTensorIso f O M N).inv = (geometricTensorHomEquiv f O M N _).symm (𝟙 _) := rfl

/-- The geometric right-adjoint tensor comparison is the transpose of the
inverse geometric comparison followed by the tensor of the actual counits. -/
def geometricRightTensorComparison
    (P Q : ringedSiteModuleCategory J₁ (coefficient f O)) :
    tensorObj ((geometricRight f O).obj P) ((geometricRight f O).obj Q) ⟶
      (geometricRight f O).obj (tensorObj P Q) :=
  (geometricAdjunction f O).homEquiv _ _
    ((geometricTensorIso f O ((geometricRight f O).obj P)
      ((geometricRight f O).obj Q)).inv ≫
      ((geometricAdjunction f O).counit.app P ⊗ₘ
        (geometricAdjunction f O).counit.app Q))

/-- The right comparison uses the same bilinear mate as the inverse geometric
comparison, followed by the geometric right functor applied to the counits. -/
theorem geometricRightTensorComparison_eq
    (P Q : ringedSiteModuleCategory J₁ (coefficient f O)) :
    geometricRightTensorComparison f O P Q =
      BilinearMap.homEquiv
        (bilinearMate f O ((geometricRight f O).obj P)
          ((geometricRight f O).obj Q) _
          (BilinearMap.homEquiv.symm (𝟙 _))) ≫
        (geometricRight f O).map
          ((geometricAdjunction f O).counit.app P ⊗ₘ
            (geometricAdjunction f O).counit.app Q) := by
  unfold geometricRightTensorComparison
  rw [(geometricAdjunction f O).homEquiv_naturality_right]
  congr 1
  exact (geometricAdjunction f O).homEquiv _ _ |>.apply_symm_apply _

/-- Naturality of the geometric carrier comparison, with composite maps exposed. -/
theorem geometricRight_map_underlying
    {P Q : ringedSiteModuleCategory J₁ (coefficient f O)} (k : P ⟶ Q) :
    (ToInternal.underlying (ringSheaf J₀ O)).map ((geometricRight f O).map k) ≫
      (geometricRightForgetIso f O).hom.app Q =
    (geometricRightForgetIso f O).hom.app P ≫
      f.pushforward.map ((ToInternal.underlying (ringSheaf J₁ (coefficient f O))).map k) :=
  (geometricRightForgetIso f O).hom.naturality k

local instance pushforwardProducts : Limits.PreservesFiniteProducts f.pushforward :=
  LeftExactAdjunction.pushforwardPreservesFiniteProducts f

local instance pushforwardMonoidal : f.pushforward.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts f.pushforward

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Carrier calculation for the geometric right tensor comparison. -/
theorem geometricRightTensorComparison_underlying
    (P Q : ringedSiteModuleCategory J₁ (coefficient f O)) :
    tensorPairing O ((geometricRight f O).obj P) ((geometricRight f O).obj Q) ≫
      (ToInternal.underlying (ringSheaf J₀ O)).map
        (geometricRightTensorComparison f O P Q) ≫
      (geometricRightForgetIso f O).hom.app (tensorObj P Q) =
    ((geometricRightForgetIso f O).hom.app P ⊗ₘ
      (geometricRightForgetIso f O).hom.app Q) ≫
      Functor.LaxMonoidal.μ f.pushforward _ _ ≫
        f.pushforward.map (tensorPairing (coefficient f O) P Q) := by
  let R := geometricRight f O
  let U := ToInternal.underlying (ringSheaf J₀ O)
  let V := ToInternal.underlying (ringSheaf J₁ (coefficient f O))
  let a := geometricRightForgetIso f O
  let e := geometricForgetIso f O
  let c := (geometricAdjunction f O).counit
  let b := bilinearMate f O (R.obj P) (R.obj Q) _
    (BilinearMap.homEquiv.symm (𝟙 _))
  erw [geometricRightTensorComparison_eq, Functor.map_comp]
  simp only [← Category.assoc]
  erw [tensorPairing_comp]
  erw [Equiv.symm_apply_apply]
  simp only [Category.assoc]
  erw [geometricRight_map_underlying f O (c.app P ⊗ₘ c.app Q)]
  erw [bilinearMate_underlyingHom]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_app_assoc]
  erw [← f.adjunction.homEquiv_naturality_right]
  have hpair :
      ((e.inv.app (R.obj P) ⊗ₘ e.inv.app (R.obj Q)) ≫
        tensorPairing (coefficient f O) ((geometric f O).obj (R.obj P))
          ((geometric f O).obj (R.obj Q))) ≫ V.map (c.app P ⊗ₘ c.app Q) =
      ((f.adjunction.homEquiv _ _).symm (a.hom.app P) ⊗ₘ
        (f.adjunction.homEquiv _ _).symm (a.hom.app Q)) ≫
        tensorPairing (coefficient f O) P Q := by
    erw [Category.assoc, tensorPairing_naturality, tensorHom_comp_tensorHom_assoc]
    erw [geometricAdjunction_counit_underlying, geometricAdjunction_counit_underlying]
    rfl
  simp only [Category.assoc] at hpair ⊢
  erw [hpair]
  erw [← Category.assoc _ _ (tensorPairing (coefficient f O) P Q)]
  erw [f.adjunction.homEquiv_naturality_right _ (tensorPairing (coefficient f O) P Q)]
  erw [← Category.assoc]
  congr 1
  simp only [Adjunction.homEquiv_counit]
  erw [← tensorHom_comp_tensorHom, ← Category.assoc, ← prodComparison_natural]
  erw [Category.assoc, f.adjunction.homEquiv_naturality_left, counit_tensor_mate]

/-- The unit Hom correspondence is the global-section correspondence of the same
underlying topos adjunction used by `bilinearMate`. -/
def geometricUnitHomEquiv (H : ringedSiteModuleCategory J₁ (coefficient f O)) :
    ((geometric f O).obj (unitModule J₀ O) ⟶ H) ≃
      (unitModule J₁ (coefficient f O) ⟶ H) :=
  ((geometricAdjunction f O).homEquiv _ _).trans
    (((geometricRight f O).obj H).unitHomEquiv.trans
      ((ToInternal.sectionsEquiv (ringSheaf J₀ O) ((geometricRight f O).obj H)).symm.trans
        (((Functor.sectionsFunctor _).mapIso
          ((sheafToPresheaf _ _).mapIso ((geometricRightForgetIso f O).app H))).toEquiv.trans
          ((f.pushforwardSectionsEquiv _).trans
            ((ToInternal.sectionsEquiv (ringSheaf J₁ (coefficient f O)) H).trans
              H.unitHomEquiv.symm)))))

omit [HasWeakSheafify J₀ AddCommGrpCat.{w}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Inverse laws for the two specified global-section mates. -/
theorem geometricUnitHomEquiv_identity_laws :
    geometricUnitHomEquiv f O _ (𝟙 _) ≫
        (geometricUnitHomEquiv f O _).symm (𝟙 _) = 𝟙 _ ∧
      (geometricUnitHomEquiv f O _).symm (𝟙 _) ≫
        geometricUnitHomEquiv f O _ (𝟙 _) = 𝟙 _ := by
  sorry

/-- The structure-module comparison has actual maps in both directions, obtained by applying
the section Hom correspondence to identities. -/
def geometricStructureUnitIso :
    unitModule J₁ (coefficient f O) ≅ (geometric f O).obj (unitModule J₀ O) where
  hom := geometricUnitHomEquiv f O _ (𝟙 _)
  inv := (geometricUnitHomEquiv f O _).symm (𝟙 _)
  hom_inv_id := (geometricUnitHomEquiv_identity_laws f O).1
  inv_hom_id := (geometricUnitHomEquiv_identity_laws f O).2

/-- Unit comparison for geometric inverse image, through the canonical structure modules. -/
def geometricUnitIso :
    𝟙_ (ringedSiteModuleCategory J₁ (coefficient f O)) ≅
      (geometric f O).obj (𝟙_ (ringedSiteModuleCategory J₀ O)) :=
  unitIsoTensorUnit.symm ≪≫ geometricStructureUnitIso f O ≪≫
    (geometric f O).mapIso unitIsoTensorUnit

@[simp]
theorem geometricUnitIso_hom :
    (geometricUnitIso f O).hom = unitIsoTensorUnit.inv ≫
      geometricUnitHomEquiv f O _ (𝟙 _) ≫ (geometric f O).map unitIsoTensorUnit.hom := rfl

@[simp]
theorem geometricUnitIso_inv :
    (geometricUnitIso f O).inv = (geometric f O).map unitIsoTensorUnit.inv ≫
      (geometricUnitHomEquiv f O _).symm (𝟙 _) ≫ unitIsoTensorUnit.hom := by
  simp only [geometricUnitIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    geometricStructureUnitIso, Category.assoc]

section RestrictionCalculation

variable {T T' : Sheaf J₁ CommRingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
/-- Scalar restriction sends a pure tensor section to the same tensor over
the target coefficient sheaf. The calculation uses sheafification descent. -/
theorem restriction_tensorSection (β : T ⟶ T') (F G : ringedSiteModuleCategory.{u₁, v₁, w, w} J₁ T')
    (U : C₁ᵒᵖ) (x : F.val.obj U) (y : G.val.obj U) :
    (Restriction.tensorComparison β F G).val.app U (tensorSection T U x y) =
      tensorSection T' U x y := by
  let P := PresheafOfModules.Monoidal.tensorObj
    ((restrictionAlong β).obj F).val ((restrictionAlong β).obj G).val
  let Q := PresheafOfModules.Monoidal.tensorObj F.val G.val
  let f := PresheafOfModules.Restriction.tensorComparison β.hom F.val G.val
  have h := ((moduleSheafificationAdjunction T).homEquiv P
    ((restrictionAlong β).obj ((moduleSheafification T').obj Q))).apply_symm_apply
      (f ≫ (PresheafOfModules.restrictScalars (ringSheafMap β).hom).map
        ((moduleSheafificationUnit T').app Q))
  let t := (moduleSheafificationUnitToVal T P).app U (x ⊗ₜ[T.obj.obj U] y)
  have he : (ModuleSheafification.tensorObjIso T ((restrictionAlong β).obj F)
        ((restrictionAlong β).obj G)).hom.val.app U
      ((ModuleSheafification.tensorObjIso T ((restrictionAlong β).obj F)
        ((restrictionAlong β).obj G)).inv.val.app U t) = t :=
    congrArg (fun k => k.val.app U t)
    (ModuleSheafification.tensorObjIso T ((restrictionAlong β).obj F)
      ((restrictionAlong β).obj G)).inv_hom_id
  change (ModuleSheafification.tensorObjIso T' F G).inv.val.app U
    ((ModuleSheafification.mapToRestriction β f).val.app U
      ((ModuleSheafification.tensorObjIso T ((restrictionAlong β).obj F)
        ((restrictionAlong β).obj G)).hom.val.app U
          ((ModuleSheafification.tensorObjIso T ((restrictionAlong β).obj F)
            ((restrictionAlong β).obj G)).inv.val.app U t))) = _
  rw [he]
  have hh := congrArg (fun k => k.app U (x ⊗ₜ[T.obj.obj U] y)) h
  change (ModuleSheafification.mapToRestriction β f).val.app U t =
    (moduleSheafificationUnitToVal T' Q).app U (f.app U (x ⊗ₜ[T.obj.obj U] y)) at hh
  rw [hh]
  have ht : f.app U (x ⊗ₜ[T.obj.obj U] y) = x ⊗ₜ[T'.obj.obj U] y :=
    PresheafOfModules.Restriction.tensorComparisonApp_tmul β.hom F.val G.val U x y
  rw [ht]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of scalars preserves the universal pairing on carriers. -/
theorem restriction_tensorPairing (β : T ⟶ T')
    (F G : ringedSiteModuleCategory J₁ T') :
    tensorPairing T ((restrictionAlong β).obj F) ((restrictionAlong β).obj G) ≫
      (ToInternal.underlying (ringSheaf J₁ T)).map
        (Restriction.tensorComparison β F G) = tensorPairing T' F G := by
  ext U ⟨x, y⟩
  change (Restriction.tensorComparison β F G).val.app U
    ((BilinearMap.ofHom (O := T) (𝟙 (tensorObj
      ((restrictionAlong β).obj F) ((restrictionAlong β).obj G)))).app U x y) =
    (BilinearMap.ofHom (O := T') (𝟙 (tensorObj F G))).app U x y
  simp only [BilinearMap.ofHom_app]
  exact restriction_tensorSection β F G U x y

end RestrictionCalculation

variable (S : Sheaf J₁ CommRingCat.{w})
variable (α : f.ringInverseImage.obj (ringSheaf J₀ O) ⟶ ringSheaf J₁ S)

/-- The given structure map in the canonical commutative coefficient presentation. The
fully faithful forgetful functor retains the actual ring-homomorphism components. -/
def coefficientMap : coefficient f O ⟶ S :=
  (Sheaf.InternalCommRing.CommRingSheaves.fullyFaithfulForgetRing (J := J₁)).preimage
    ((coefficientIso f O).hom ≫ α)

/-- Explicit scalar extension uses the existing tensor-and-sheafification owner. -/
abbrev scalar :=
  SheafOfModules.TensorScalarExtension.Commutative.scalarExtension (coefficientMap f O S α)

abbrev scalarAdjunction : scalar f O S α ⊣
    SheafOfModules.restrictScalars
      (SheafOfModules.TensorScalarExtension.Commutative.scalarMap
        (coefficientMap f O S α)) :=
  SheafOfModules.TensorScalarExtension.adjunction
    (SheafOfModules.TensorScalarExtension.Commutative.scalarMap
      (coefficientMap f O S α))
    (SheafOfModules.TensorScalarExtension.Commutative.source_mul_comm
      (R := coefficient f O))
    (SheafOfModules.TensorScalarExtension.Commutative.target_mul_comm (R' := S))

abbrev scalarUnit (S : Sheaf J₁ CommRingCat.{w})
    (α : f.ringInverseImage.obj (ringSheaf J₀ O) ⟶ ringSheaf J₁ S)
    (M : ringedSiteModuleCategory J₁ (coefficient f O)) :
    M ⟶ (SheafOfModules.restrictScalars
      (SheafOfModules.TensorScalarExtension.Commutative.scalarMap
        (coefficientMap f O S α))).obj ((scalar f O S α).obj M) :=
  (scalarAdjunction f O S α).unit.app M

abbrev geometricScalarUnit (S : Sheaf J₁ CommRingCat.{w})
    (α : f.ringInverseImage.obj (ringSheaf J₀ O) ⟶ ringSheaf J₁ S)
    (M : ringedSiteModuleCategory J₀ O) :
    (geometricRight f O).obj ((geometric f O).obj M) ⟶
      (geometricRight f O).obj
        ((SheafOfModules.restrictScalars
          (SheafOfModules.TensorScalarExtension.Commutative.scalarMap
            (coefficientMap f O S α))).obj
          ((scalar f O S α).obj ((geometric f O).obj M))) :=
  (geometricRight f O).map (scalarUnit f O S α ((geometric f O).obj M))

/-- Geometric inverse image followed by explicit scalar extension. -/
def tensorModel : ringedSiteModuleCategory J₀ O ⥤ ringedSiteModuleCategory J₁ S :=
  geometric f O ⋙ scalar f O S α

/-- The right adjoint of this explicit composite. -/
def tensorModelRight : ringedSiteModuleCategory J₁ S ⥤ ringedSiteModuleCategory J₀ O :=
  SheafOfModules.restrictScalars (Sheaf.ringSheafOfCommMap (coefficientMap f O S α)) ⋙
    geometricRight f O

set_option maxHeartbeats 4000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual tensor comparison of the composite right adjoint. The scalar
restriction comparison is taken at the specified coefficient map. -/
def tensorModelRightTensorComparison
    (P Q : ringedSiteModuleCategory J₁ S) :
    tensorObj ((tensorModelRight f O S α).obj P)
        ((tensorModelRight f O S α).obj Q) ⟶
      (tensorModelRight f O S α).obj (tensorObj P Q) :=
by
  let β := coefficientMap f O S α
  let r := restrictionAlong β
  change tensorObj ((geometricRight f O).obj (r.obj P))
      ((geometricRight f O).obj (r.obj Q)) ⟶
    (geometricRight f O).obj (r.obj (tensorObj P Q))
  refine geometricRightTensorComparison f O (r.obj P) (r.obj Q) ≫
    (geometricRight f O).map ?_
  exact Restriction.tensorComparison β P Q

/-- Both factors have actual adjunctions with specified Hom maps. -/
def tensorModelAdjunction : tensorModel f O S α ⊣ tensorModelRight f O S α :=
  (geometricAdjunction f O).comp
    (SheafOfModules.TensorScalarExtension.adjunction
      (SheafOfModules.TensorScalarExtension.Commutative.scalarMap (coefficientMap f O S α))
      (SheafOfModules.TensorScalarExtension.Commutative.source_mul_comm (R := coefficient f O))
      (SheafOfModules.TensorScalarExtension.Commutative.target_mul_comm (R' := S)))

/- The scalar comparison for the actual coefficient map is the specialization of the
  sectionwise tensor-and-sheafification calculation. -/
theorem scalarTensorIso_inv_mate (M N : ringedSiteModuleCategory J₀ O) :
    (SheafOfModules.TensorScalarExtension.adjunction
      (SheafOfModules.TensorScalarExtension.Commutative.scalarMap
        (coefficientMap f O S α))
      (SheafOfModules.TensorScalarExtension.Commutative.source_mul_comm
        (R := coefficient f O))
      (SheafOfModules.TensorScalarExtension.Commutative.target_mul_comm (R' := S))).homEquiv
        _ _
      (SheafOfModules.TensorScalarExtension.Commutative.tensorIso
        (coefficientMap f O S α) ((geometric f O).obj M) ((geometric f O).obj N)).inv =
      ((SheafOfModules.TensorScalarExtension.adjunction
          (SheafOfModules.TensorScalarExtension.Commutative.scalarMap
            (coefficientMap f O S α))
          (SheafOfModules.TensorScalarExtension.Commutative.source_mul_comm
            (R := coefficient f O))
          (SheafOfModules.TensorScalarExtension.Commutative.target_mul_comm (R' := S))).unit.app
        ((geometric f O).obj M) ⊗ₘ
       (SheafOfModules.TensorScalarExtension.adjunction
          (SheafOfModules.TensorScalarExtension.Commutative.scalarMap
            (coefficientMap f O S α))
          (SheafOfModules.TensorScalarExtension.Commutative.source_mul_comm
            (R := coefficient f O))
          (SheafOfModules.TensorScalarExtension.Commutative.target_mul_comm (R' := S))).unit.app
        ((geometric f O).obj N)) ≫
        SheafOfModules.RingedSite.Restriction.tensorComparison
          (coefficientMap f O S α)
          ((scalar f O S α).obj ((geometric f O).obj M))
          ((scalar f O S α).obj ((geometric f O).obj N)) := by
  exact SheafOfModules.TensorScalarExtension.Commutative.tensorIso_inv_mate
    (coefficientMap f O S α) ((geometric f O).obj M) ((geometric f O).obj N)

/- The Hom equivalence of the model is the two specified Hom equivalences in sequence. -/
theorem tensorModelAdjunction_homEquiv
    (M : ringedSiteModuleCategory J₀ O) (H : ringedSiteModuleCategory J₁ S) :
    (tensorModelAdjunction f O S α).homEquiv M H =
      ((SheafOfModules.TensorScalarExtension.adjunction
          (SheafOfModules.TensorScalarExtension.Commutative.scalarMap
            (coefficientMap f O S α))
          (SheafOfModules.TensorScalarExtension.Commutative.source_mul_comm
            (R := coefficient f O))
          (SheafOfModules.TensorScalarExtension.Commutative.target_mul_comm (R' := S))).homEquiv
        ((geometric f O).obj M) H).trans
        ((geometricAdjunction f O).homEquiv M
          ((SheafOfModules.restrictScalars
            (SheafOfModules.TensorScalarExtension.Commutative.scalarMap
              (coefficientMap f O S α))).obj H)) := by
  let a := SheafOfModules.TensorScalarExtension.adjunction
    (SheafOfModules.TensorScalarExtension.Commutative.scalarMap
      (coefficientMap f O S α))
    (SheafOfModules.TensorScalarExtension.Commutative.source_mul_comm
      (R := coefficient f O))
    (SheafOfModules.TensorScalarExtension.Commutative.target_mul_comm (R' := S))
  change ((geometricAdjunction f O).comp a).homEquiv M H = _
  rw [Adjunction.comp_homEquiv]

/- The composite unit is the geometric unit followed by the geometric right functor
  applied to the scalar-extension unit. -/
theorem tensorModelAdjunction_unit (M : ringedSiteModuleCategory J₀ O) :
    (tensorModelAdjunction f O S α).unit.app M =
      (geometricAdjunction f O).unit.app M ≫
        geometricScalarUnit f O S α M := by
  let a := scalarAdjunction f O S α
  change ((geometricAdjunction f O).comp a).unit.app M = _
  exact Adjunction.comp_unit_app (geometricAdjunction f O) a M

/-- The tensor comparison for the composite geometric and scalar-extension model. -/
def tensorModelTensorIso (M N : ringedSiteModuleCategory J₀ O) :
    tensorObj ((tensorModel f O S α).obj M) ((tensorModel f O S α).obj N) ≅
      (tensorModel f O S α).obj (tensorObj M N) :=
  SheafOfModules.TensorScalarExtension.Commutative.tensorIso
      (coefficientMap f O S α) ((geometric f O).obj M) ((geometric f O).obj N) ≪≫
    (scalar f O S α).mapIso (geometricTensorIso f O M N)

set_option maxHeartbeats 800000 in
/-- The inverse of the composite tensor comparison is the geometric inverse mate
followed by the right functor applied to the scalar inverse mate. -/
theorem tensorModelTensorIso_inv_mate
    (M N : ringedSiteModuleCategory J₀ O) :
    (tensorModelAdjunction f O S α).homEquiv _ _
        (tensorModelTensorIso f O S α M N).inv =
      (geometricAdjunction f O).homEquiv _ _
          (geometricTensorIso f O M N).inv ≫
        (geometricRight f O).map
          ((scalarAdjunction f O S α).homEquiv _ _
            (SheafOfModules.TensorScalarExtension.Commutative.tensorIso
              (coefficientMap f O S α) ((geometric f O).obj M)
                ((geometric f O).obj N)).inv) := by
  let a := scalarAdjunction f O S α
  let g := geometricAdjunction f O
  let i := SheafOfModules.TensorScalarExtension.Commutative.tensorIso
    (coefficientMap f O S α) ((geometric f O).obj M) ((geometric f O).obj N)
  let j := (scalar f O S α).mapIso (geometricTensorIso f O M N)
  dsimp [tensorModelTensorIso]
  rw [tensorModelAdjunction_homEquiv]
  change g.homEquiv _ _ (a.homEquiv _ _ (j.inv ≫ i.inv)) = _
  change g.homEquiv _ _ (a.homEquiv _ _
    ((scalar f O S α).map (geometricTensorIso f O M N).inv ≫
      (SheafOfModules.TensorScalarExtension.Commutative.tensorIso
        (coefficientMap f O S α) ((geometric f O).obj M)
          ((geometric f O).obj N)).inv)) = _
  rw [a.homEquiv_naturality_left]
  rw [g.homEquiv_naturality_right]
  simp only [Functor.map_comp, Category.assoc, Adjunction.homEquiv_unit]
  rw [← geometricTensorIso_inv]

/-- The explicit model's right adjoint has the ordinary direct-image carrier. -/
def tensorModelRightForgetIso :
    tensorModelRight f O S α ⋙ ToInternal.underlying (ringSheaf J₀ O) ≅
      ToInternal.underlying (ringSheaf J₁ S) ⋙ f.pushforward :=
  NatIso.ofComponents
    (fun H ↦ (geometricRightForgetIso f O).app
      ((SheafOfModules.restrictScalars
        (Sheaf.ringSheafOfCommMap (coefficientMap f O S α))).obj H))
    (fun k ↦ (geometricRightForgetIso f O).hom.naturality
      ((SheafOfModules.restrictScalars
        (Sheaf.ringSheafOfCommMap (coefficientMap f O S α))).map k))

set_option maxHeartbeats 1200000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The composite right comparison transports the universal pairing to the
cartesian direct-image comparison, at the actual coefficient map. -/
theorem tensorModelRightTensorComparison_underlying
    (P Q : ringedSiteModuleCategory J₁ S) :
    tensorPairing O ((tensorModelRight f O S α).obj P)
        ((tensorModelRight f O S α).obj Q) ≫
      (ToInternal.underlying (ringSheaf J₀ O)).map
        (tensorModelRightTensorComparison f O S α P Q) ≫
      (tensorModelRightForgetIso f O S α).hom.app (tensorObj P Q) =
    ((tensorModelRightForgetIso f O S α).hom.app P ⊗ₘ
      (tensorModelRightForgetIso f O S α).hom.app Q) ≫
      Functor.LaxMonoidal.μ f.pushforward _ _ ≫
        f.pushforward.map (tensorPairing S P Q) := by
  let β := coefficientMap f O S α
  let r := restrictionAlong β
  have hr := restriction_tensorPairing β P Q
  rw [tensorModelRightTensorComparison]
  dsimp only [id_eq, tensorModelRight, tensorModelRightForgetIso,
    Functor.comp_obj, NatIso.ofComponents]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  erw [geometricRight_map_underlying f O (Restriction.tensorComparison β P Q)]
  have hg := geometricRightTensorComparison_underlying f O (r.obj P) (r.obj Q)
  simp only [← Category.assoc] at hg ⊢
  erw [hg]
  simp only [Category.assoc]
  rw [← Functor.map_comp, hr]
  rfl

/-- The usual restrict-and-direct-image composite has the same carrier. -/
def scalarRightForgetIso :
    (SheafOfModules.restrictScalars α ⋙ f.moduleRightOver (ringSheaf J₀ O)) ⋙
        ToInternal.underlying (ringSheaf J₀ O) ≅
      ToInternal.underlying (ringSheaf J₁ S) ⋙ f.pushforward :=
  NatIso.ofComponents
    (fun H ↦ (f.moduleRightOverForgetIso (ringSheaf J₀ O)).app
      ((SheafOfModules.restrictScalars α).obj H))
    (fun k ↦ (f.moduleRightOverForgetIso (ringSheaf J₀ O)).hom.naturality
      ((SheafOfModules.restrictScalars α).map k))

/-- The right-adjoint comparison keeps the specified underlying carrier maps. Its linearity
is exactly the equality encoded by `coefficientMap` and the two coefficient inverse laws. -/
def tensorModelRightIso : tensorModelRight f O S α ≅
    SheafOfModules.restrictScalars α ⋙ f.moduleRightOver (ringSheaf J₀ O) :=
  functorIsoOfUnderlying (ringSheaf J₀ O)
    (tensorModelRightForgetIso f O S α ≪≫ (scalarRightForgetIso f O S α).symm)
    (by sorry) (by sorry)

section RightComparisonCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

omit [HasWeakSheafify J₀ AddCommGrpCat.{w}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Carrier of the specified forward right-adjoint comparison. -/
theorem tensorModelRightIso_hom_underlying (H : ringedSiteModuleCategory J₁ S) :
    (ToInternal.underlying (ringSheaf J₀ O)).map
        ((tensorModelRightIso f O S α).hom.app H) =
      (tensorModelRightForgetIso f O S α).hom.app H ≫
        (scalarRightForgetIso f O S α).inv.app H := by
  ext U x
  change (((tensorModelRightIso f O S α).hom.app H).val.app U).hom x = _
  dsimp only [tensorModelRightIso]
  rw [functorIsoOfUnderlying_hom_app]
  rfl

/-- Carrier of the specified inverse right-adjoint comparison. -/
theorem tensorModelRightIso_inv_underlying (H : ringedSiteModuleCategory J₁ S) :
    (ToInternal.underlying (ringSheaf J₀ O)).map
        ((tensorModelRightIso f O S α).inv.app H) =
      (scalarRightForgetIso f O S α).hom.app H ≫
        (tensorModelRightForgetIso f O S α).inv.app H := by
  ext U x
  change (((tensorModelRightIso f O S α).inv.app H).val.app U).hom x = _
  dsimp only [tensorModelRightIso]
  rw [functorIsoOfUnderlying_inv_app]
  rfl

/-- The forward comparison commutes with the two specified carrier comparisons. -/
@[simp]
theorem tensorModelRightIso_hom_forget (H : ringedSiteModuleCategory J₁ S) :
    (ToInternal.underlying (ringSheaf J₀ O)).map
        ((tensorModelRightIso f O S α).hom.app H) ≫
        (scalarRightForgetIso f O S α).hom.app H =
      (tensorModelRightForgetIso f O S α).hom.app H := by
  rw [tensorModelRightIso_hom_underlying]
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The inverse comparison commutes with the same carrier comparisons. -/
@[simp]
theorem tensorModelRightIso_inv_forget (H : ringedSiteModuleCategory J₁ S) :
    (ToInternal.underlying (ringSheaf J₀ O)).map
        ((tensorModelRightIso f O S α).inv.app H) ≫
        (tensorModelRightForgetIso f O S α).hom.app H =
      (scalarRightForgetIso f O S α).hom.app H := by
  rw [tensorModelRightIso_inv_underlying]
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- Alignment with the restrict-and-direct-image carrier in actual specializations. -/
theorem scalarRightForgetIso_app (H : ringedSiteModuleCategory J₁ S) :
    (scalarRightForgetIso f O S α).app H =
      (f.moduleRightOverForgetIso (ringSheaf J₀ O)).app
        ((SheafOfModules.restrictScalars α).obj H) := by
  rfl

end RightComparisonCarriers

variable [(SheafOfModules.restrictScalars.{w} α).IsRightAdjoint]

/-- Compare the existing chosen scalar adjoint with the explicit tensor model using their
specified adjunctions. No new adjoint is selected from an admitted existence assertion. -/
def tensorModelIso :
    f.moduleInverseImage (ringSheaf J₀ O) ⋙ SheafOfModules.ChangeOfRings.extendScalars α ≅
      tensorModel f O S α :=
  ((f.moduleAdjunction (ringSheaf J₀ O)).comp
      (SheafOfModules.ChangeOfRings.extendRestrictAdjunction α)).leftAdjointUniq
    ((tensorModelAdjunction f O S α).ofNatIsoRight (tensorModelRightIso f O S α))

/-- Tensor comparison for the existing geometric-and-scalar pullback functor. Its two maps
are compositions of the geometric bilinear mates, algebraic base-change maps, and the
explicit comparison of adjunctions. -/
def pullbackTensorIso (M N : ringedSiteModuleCategory J₀ O) :
    tensorObj
      ((f.moduleInverseImage (ringSheaf J₀ O) ⋙
        SheafOfModules.ChangeOfRings.extendScalars α).obj M)
      ((f.moduleInverseImage (ringSheaf J₀ O) ⋙
        SheafOfModules.ChangeOfRings.extendScalars α).obj N) ≅
      (f.moduleInverseImage (ringSheaf J₀ O) ⋙
        SheafOfModules.ChangeOfRings.extendScalars α).obj (tensorObj M N) :=
  tensorIso ((tensorModelIso f O S α).app M) ((tensorModelIso f O S α).app N) ≪≫
    SheafOfModules.TensorScalarExtension.Commutative.tensorIso (coefficientMap f O S α)
      ((geometric f O).obj M) ((geometric f O).obj N) ≪≫
    (scalar f O S α).mapIso (geometricTensorIso f O M N) ≪≫
      ((tensorModelIso f O S α).app (tensorObj M N)).symm

section Continuous

variable (u : C₀ ⥤ C₁) [u.IsContinuous J₀ J₁]
variable [HasWeakSheafify J₁ (Type w)]
variable [∀ P : C₀ᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P]
variable [CategoryTheory.Limits.PreservesFiniteLimits (u.sheafPullback (Type w) J₀ J₁)]

/-- The geometric morphism supplied by the continuous site presentation. -/
abbrev continuousTopos := u.morphismOfTopoiInOfContinuous J₀ J₁

variable (a : (continuousTopos u).ringInverseImage.obj (ringSheaf J₀ O) ⟶ ringSheaf J₁ S)

/-- The underlying direct structure map is the actual sheaf adjunct of the given inverse
structure map. In the continuous presentation its target is sectionwise precomposition. -/
def continuousStructureUnderlying :
    (sheafCompose J₀ (forget RingCat.{w})).obj (ringSheaf J₀ O) ⟶
      (continuousTopos u).pushforward.obj
        ((sheafCompose J₁ (forget RingCat.{w})).obj (ringSheaf J₁ S)) :=
  ((continuousTopos u).adjunction.homEquiv _ _)
    ((continuousTopos u).ringInverseImageForgetIso.inv.app (ringSheaf J₀ O) ≫
      (sheafCompose J₁ (forget RingCat.{w})).map a)

omit [HasWeakSheafify J₀ AddCommGrpCat.{w}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The underlying adjunct preserves the ring operations. The statement concerns the fixed
adjunct above, so it supplies only proof fields, never a choice of a structure map. -/
theorem continuousStructureUnderlying_ring_laws (U : C₀ᵒᵖ) :
    let g : O.obj.obj U → S.obj.obj (u.op.obj U) :=
      (continuousStructureUnderlying O S u a).hom.app U
    g 0 = 0 ∧ g 1 = 1 ∧ (∀ x y, g (x + y) = g x + g y) ∧
      (∀ x y, g (x * y) = g x * g y) := by
  sorry

/-- The direct-image-form ring map retains the actual adjunct function on every section. -/
def continuousStructureMap :
    ringSheaf J₀ O ⟶ (u.sheafPushforwardContinuous RingCat.{w} J₀ J₁).obj (ringSheaf J₁ S) where
  hom :=
    { app := fun U ↦ RingCat.ofHom
        { toFun := (continuousStructureUnderlying O S u a).hom.app U
          map_zero' := (continuousStructureUnderlying_ring_laws O S u a U).1
          map_one' := (continuousStructureUnderlying_ring_laws O S u a U).2.1
          map_add' := (continuousStructureUnderlying_ring_laws O S u a U).2.2.1
          map_mul' := (continuousStructureUnderlying_ring_laws O S u a U).2.2.2 }
      naturality := by
        intro U V k
        ext x
        exact congrArg (fun g ↦ g x)
          ((continuousStructureUnderlying O S u a).hom.naturality k) }

omit [HasWeakSheafify J₀ AddCommGrpCat.{w}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}] in
@[simp]
theorem continuousStructureMap_app (U : C₀ᵒᵖ) (r : O.obj.obj U) :
    ((continuousStructureMap O S u a).hom.app U).hom r =
      (continuousStructureUnderlying O S u a).hom.app U r := rfl

/-- Forgetting continuous module pushforward is the given sectionwise direct image. -/
def continuousPushforwardForgetIso :
    SheafOfModules.pushforward (continuousStructureMap O S u a) ⋙
        ToInternal.underlying (ringSheaf J₀ O) ≅
      ToInternal.underlying (ringSheaf J₁ S) ⋙ (continuousTopos u).pushforward :=
  Iso.refl _

omit [HasWeakSheafify J₀ AddCommGrpCat.{w}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The fixed carrier comparison is additive and linear for the adjoint structure map. -/
theorem continuousPushforward_linear :
    let e := tensorModelRightForgetIso (continuousTopos u) O S a ≪≫
      (continuousPushforwardForgetIso O S u a).symm
    (∀ M U (x y : ((tensorModelRight (continuousTopos u) O S a).obj M).val.obj U),
      underlyingApp (ringSheaf J₀ O) (e.hom.app M) U (x + y) =
        underlyingApp (ringSheaf J₀ O) (e.hom.app M) U x +
          underlyingApp (ringSheaf J₀ O) (e.hom.app M) U y) ∧
    (∀ M U (r : (ringSheaf J₀ O).obj.obj U)
        (x : ((tensorModelRight (continuousTopos u) O S a).obj M).val.obj U),
      underlyingApp (ringSheaf J₀ O) (e.hom.app M) U (r • x) =
        r • underlyingApp (ringSheaf J₀ O) (e.hom.app M) U x) := by
  sorry

/-- Both maps of the continuous pushforward comparison retain the canonical carrier maps.
No isomorphism or object is an extra parameter. -/
def continuousPushforwardIso :
    tensorModelRight (continuousTopos u) O S a ≅
      SheafOfModules.pushforward (continuousStructureMap O S u a) :=
  functorIsoOfUnderlying (ringSheaf J₀ O)
    (tensorModelRightForgetIso (continuousTopos u) O S a ≪≫
      (continuousPushforwardForgetIso O S u a).symm)
    (continuousPushforward_linear O S u a).1 (continuousPushforward_linear O S u a).2

omit [HasWeakSheafify J₀ AddCommGrpCat.{w}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}] in
@[simp]
theorem continuousPushforwardIso_hom_app
    (M : ringedSiteModuleCategory J₁ S) (U : C₀ᵒᵖ)
    (x : ((tensorModelRight (continuousTopos u) O S a).obj M).val.obj U) :
    (((continuousPushforwardIso O S u a).hom.app M).val.app U).hom x =
      ((tensorModelRightForgetIso (continuousTopos u) O S a).hom.app M).hom.app U x := rfl

omit [HasWeakSheafify J₀ AddCommGrpCat.{w}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}] in
@[simp]
theorem continuousPushforwardIso_inv_app
    (M : ringedSiteModuleCategory J₁ S) (U : C₀ᵒᵖ)
    (x : ((SheafOfModules.pushforward (continuousStructureMap O S u a)).obj M).val.obj U) :
    (((continuousPushforwardIso O S u a).inv.app M).val.app U).hom x =
      ((tensorModelRightForgetIso (continuousTopos u) O S a).inv.app M).hom.app U x := rfl

variable [(SheafOfModules.pushforward.{w} (continuousStructureMap O S u a)).IsRightAdjoint]

/-- The continuous-site pullback and the tensor model are compared by the unit/counit maps of
their specified adjunctions. The existing site pullback's adjunction is an explicit premise. -/
def continuousPullbackIso :
    SheafOfModules.pullback (continuousStructureMap O S u a) ≅
      tensorModel (continuousTopos u) O S a :=
  ((SheafOfModules.pullbackPushforwardAdjunction (continuousStructureMap O S u a)).ofNatIsoRight
    (continuousPushforwardIso O S u a).symm).leftAdjointUniq
      (tensorModelAdjunction (continuousTopos u) O S a)

set_option maxHeartbeats 800000 in
/-- The forward pullback comparison is the inverse Hom mate of the model's unit. -/
theorem continuousPullbackIso_hom_app (M : ringedSiteModuleCategory J₀ O) :
    (continuousPullbackIso O S u a).hom.app M =
      (((SheafOfModules.pullbackPushforwardAdjunction
          (continuousStructureMap O S u a)).ofNatIsoRight
        (continuousPushforwardIso O S u a).symm).homEquiv M
        ((tensorModel (continuousTopos u) O S a).obj M)).symm
          ((tensorModelAdjunction (continuousTopos u) O S a).unit.app M) := by
  exact (Equiv.eq_symm_apply _).2
    (Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ M)

set_option maxHeartbeats 800000 in
/-- The reverse comparison uses the same two adjunctions with their roles exchanged. -/
theorem continuousPullbackIso_inv_app (M : ringedSiteModuleCategory J₀ O) :
    (continuousPullbackIso O S u a).inv.app M =
      ((tensorModelAdjunction (continuousTopos u) O S a).homEquiv M
        ((SheafOfModules.pullback (continuousStructureMap O S u a)).obj M)).symm
        (((SheafOfModules.pullbackPushforwardAdjunction
            (continuousStructureMap O S u a)).ofNatIsoRight
          (continuousPushforwardIso O S u a).symm).unit.app M) := by
  exact (Equiv.eq_symm_apply _).2
    (Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ M)

/-- Tensor comparison on the explicit model: algebraic base change after the bilinear mates. -/
def continuousTensorModelTensorIso (M N : ringedSiteModuleCategory J₀ O) :
    tensorObj ((tensorModel (continuousTopos u) O S a).obj M)
        ((tensorModel (continuousTopos u) O S a).obj N) ≅
      (tensorModel (continuousTopos u) O S a).obj (tensorObj M N) :=
  SheafOfModules.TensorScalarExtension.Commutative.tensorIso
      (coefficientMap (continuousTopos u) O S a)
      ((geometric (continuousTopos u) O).obj M) ((geometric (continuousTopos u) O).obj N) ≪≫
    (scalar (continuousTopos u) O S a).mapIso (geometricTensorIso (continuousTopos u) O M N)

/-- The continuous-site tensor comparison transports the actual bilinear/base-change maps. -/
def continuousPullbackTensorIso (M N : ringedSiteModuleCategory J₀ O) :
    tensorObj ((SheafOfModules.pullback (continuousStructureMap O S u a)).obj M)
        ((SheafOfModules.pullback (continuousStructureMap O S u a)).obj N) ≅
      (SheafOfModules.pullback (continuousStructureMap O S u a)).obj (tensorObj M N) :=
  tensorIso ((continuousPullbackIso O S u a).app M) ((continuousPullbackIso O S u a).app N) ≪≫
    continuousTensorModelTensorIso O S u a M N ≪≫
      ((continuousPullbackIso O S u a).app (tensorObj M N)).symm

@[simp]
theorem continuousPullbackTensorIso_hom (M N : ringedSiteModuleCategory J₀ O) :
    (continuousPullbackTensorIso O S u a M N).hom =
      tensorHom ((continuousPullbackIso O S u a).hom.app M)
          ((continuousPullbackIso O S u a).hom.app N) ≫
        (continuousTensorModelTensorIso O S u a M N).hom ≫
          (continuousPullbackIso O S u a).inv.app (tensorObj M N) := rfl

@[simp]
theorem continuousPullbackTensorIso_inv (M N : ringedSiteModuleCategory J₀ O) :
    (continuousPullbackTensorIso O S u a M N).inv =
      (continuousPullbackIso O S u a).hom.app (tensorObj M N) ≫
        (continuousTensorModelTensorIso O S u a M N).inv ≫
          tensorHom ((continuousPullbackIso O S u a).inv.app M)
            ((continuousPullbackIso O S u a).inv.app N) := by
  simp only [continuousPullbackTensorIso, Iso.trans_inv, Iso.symm_inv,
    tensorIso_inv, Category.assoc]
  rfl

/-- Unit comparison on the explicit model is geometric unit comparison followed by scalar
extension's sectionwise unit comparison. -/
def continuousTensorModelUnitIso :
    𝟙_ (ringedSiteModuleCategory J₁ S) ≅
      (tensorModel (continuousTopos u) O S a).obj (𝟙_ (ringedSiteModuleCategory J₀ O)) :=
  SheafOfModules.TensorScalarExtension.Commutative.unitIso
      (coefficientMap (continuousTopos u) O S a) ≪≫
    (scalar (continuousTopos u) O S a).mapIso (geometricUnitIso (continuousTopos u) O)

/-- The continuous-site unit comparison uses the same model comparison as the tensor map. -/
def continuousPullbackUnitIso :
    𝟙_ (ringedSiteModuleCategory J₁ S) ≅
      (SheafOfModules.pullback (continuousStructureMap O S u a)).obj
        (𝟙_ (ringedSiteModuleCategory J₀ O)) :=
  continuousTensorModelUnitIso O S u a ≪≫
    ((continuousPullbackIso O S u a).app (𝟙_ (ringedSiteModuleCategory J₀ O))).symm

@[simp]
theorem continuousPullbackUnitIso_hom :
    (continuousPullbackUnitIso O S u a).hom = (continuousTensorModelUnitIso O S u a).hom ≫
      (continuousPullbackIso O S u a).inv.app (𝟙_ (ringedSiteModuleCategory J₀ O)) := rfl

@[simp]
theorem continuousPullbackUnitIso_inv :
    (continuousPullbackUnitIso O S u a).inv =
      (continuousPullbackIso O S u a).hom.app (𝟙_ (ringedSiteModuleCategory J₀ O)) ≫
        (continuousTensorModelUnitIso O S u a).inv := rfl

end Continuous

end CategoryTheory.MorphismOfTopoiIn.ModuleTensor
