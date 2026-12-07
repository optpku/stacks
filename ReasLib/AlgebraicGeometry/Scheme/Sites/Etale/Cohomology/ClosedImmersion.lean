module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.DerivedSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ClosedImmersion
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.CategoryTheory.Adjunction.FullyFaithful
public import ReasLib.CategoryTheory.Functor.Derived.Exact
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Adjunction.Unique

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.ClosedImmersion

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The inverse on morphisms is obtained by gluing the specified component maps
on base-changed étale objects. In particular it does not invert the counit. -/
noncomputable def abelianDirectImageFullyFaithful :
    (abelianDirectImage i).FullyFaithful :=
  smallEtalePushforward_closedImmersion_fullyFaithful i AddCommGrpCat.{u}

/-- The preimage is the dense-site gluing of the given morphism. -/
theorem abelianDirectImageFullyFaithful_preimage
    {F G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}}
    (f : (abelianDirectImage i).obj F ⟶ (abelianDirectImage i).obj G) :
    ((abelianDirectImageFullyFaithful i).preimage f).hom =
      Functor.IsCoverDense.sheafHom f.hom := rfl

/-- The counit with inverse given by gluing the components of the adjunction unit. -/
noncomputable def abelianAdjunctionDirectImageCounitIso :
    abelianDirectImage i ⋙ abelianInverseImage i ≅
      𝟭 (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) := by
  exact (abelianAdjunctionDirectImage i).counitIsoOfRFullyFaithful
    (abelianDirectImageFullyFaithful i)

@[simp]
theorem abelianAdjunctionDirectImageCounitIso_hom :
    (abelianAdjunctionDirectImageCounitIso i).hom =
      (abelianAdjunctionDirectImage i).counit := rfl

@[simp]
theorem abelianAdjunctionDirectImageCounitIso_inv_app
    (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :
    (abelianAdjunctionDirectImageCounitIso i).inv.app F =
      (abelianDirectImageFullyFaithful i).preimage
        ((abelianAdjunctionDirectImage i).unit.app
          ((abelianDirectImage i).obj F)) := by
  rfl

/-- A section of the inverse counit is the unique glued section whose restriction
along every `q : U ×[X] Z ⟶ V` is the corresponding unit component applied to the
restriction of the original section. -/
theorem abelianAdjunctionDirectImageCounitIso_inv_section
    (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})
    (V : Z.Etale) (U : X.Etale) (q : (Scheme.smallEtalePullback i).obj U ⟶ V)
    (s : F.1.obj (op V)) :
    ((abelianInverseImage i).obj ((abelianDirectImage i).obj F)).1.map q.op
        (((abelianAdjunctionDirectImageCounitIso i).inv.app F).hom.app (op V) s) =
      ((abelianAdjunctionDirectImage i).unit.app ((abelianDirectImage i).obj F)).hom.app
        (op U) (F.1.map q.op s) := by
  exact ConcreteCategory.congr_hom
    (smallEtalePushforward_closedImmersion_preimage_restrict i AddCommGrpCat.{u}
      ((abelianAdjunctionDirectImage i).unit.app ((abelianDirectImage i).obj F)) V U q) s

theorem abelianAdjunctionDirectImageCounitIso_inv_hom_id_app
    (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :
    (abelianAdjunctionDirectImageCounitIso i).inv.app F ≫
        (abelianAdjunctionDirectImage i).counit.app F = 𝟙 _ := by
  simpa only [abelianAdjunctionDirectImageCounitIso_hom] using
    (Iso.inv_hom_id_app (abelianAdjunctionDirectImageCounitIso i) F)

theorem abelianAdjunctionDirectImageCounitIso_hom_inv_id_app
    (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :
    (abelianAdjunctionDirectImage i).counit.app F ≫
        (abelianAdjunctionDirectImageCounitIso i).inv.app F = 𝟙 _ := by
  simpa only [abelianAdjunctionDirectImageCounitIso_hom] using
    (Iso.hom_inv_id_app (abelianAdjunctionDirectImageCounitIso i) F)

theorem abelianAdjunctionDirectImageCounitIso_inv_naturality
    {F G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}} (f : F ⟶ G) :
    (abelianAdjunctionDirectImageCounitIso i).inv.app F ≫
        (abelianDirectImage i ⋙ abelianInverseImage i).map f =
      f ≫ (abelianAdjunctionDirectImageCounitIso i).inv.app G := by
  simpa using (abelianAdjunctionDirectImageCounitIso i).inv.naturality f |>.symm

/-- The support-kernel inclusion is invertible on direct images from the closed subscheme. -/
instance directImage_sectionsWithSupportOnι_isIso :
    IsIso (Functor.whiskerLeft (abelianDirectImage i) (sectionsWithSupportOnι i)) := sorry

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The restriction unit vanishes on a direct image from the closed subscheme. -/
theorem directImage_complement_unit_eq_zero
    (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :
    (abelianAdjunction (closedImmersionComplement i).ι).unit.app
      ((abelianDirectImage i).obj F) = 0 := by
  letI : HasLimit (parallelPair (abelianAdjunction (closedImmersionComplement i).ι).unit 0) :=
    HasLimitsOfShape.has_limit _
  letI : IsIso ((sectionsWithSupportOnι i).app ((abelianDirectImage i).obj F)) :=
    NatIso.isIso_app_of_isIso
      (Functor.whiskerLeft (abelianDirectImage i) (sectionsWithSupportOnι i)) F
  letI : Epi ((sectionsWithSupportOnι i).app ((abelianDirectImage i).obj F)) :=
    IsIso.epi_of_iso _
  apply (cancel_epi ((sectionsWithSupportOnι i).app
    ((abelianDirectImage i).obj F))).1
  simpa only [NatTrans.comp_app, NatTrans.app_zero, comp_zero, sectionsWithSupportOnι] using
    congrArg (fun τ => τ.app ((abelianDirectImage i).obj F))
      (kernel.condition ((abelianAdjunction (closedImmersionComplement i).ι).unit))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A direct image maps into its supported subsheaf by the kernel universal property.
The lift uses the identity map, rather than an inverse selected from `IsIso`. -/
def directImageToSectionsWithSupportOnApp
    (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :
    (abelianDirectImage i).obj F ⟶
      (sectionsWithSupportOn i).obj ((abelianDirectImage i).obj F) := by
  letI : HasLimit (parallelPair (abelianAdjunction (closedImmersionComplement i).ι).unit 0) :=
    HasLimitsOfShape.has_limit _
  letI : PreservesLimit (parallelPair (abelianAdjunction (closedImmersionComplement i).ι).unit 0)
      ((CategoryTheory.evaluation _ _).obj ((abelianDirectImage i).obj F)) :=
    PreservesLimitsOfShape.preservesLimit
  exact (KernelFork.IsLimit.lift'
    (KernelFork.mapIsLimit _
      (kernelIsKernel ((abelianAdjunction (closedImmersionComplement i).ι).unit))
      ((CategoryTheory.evaluation _ _).obj ((abelianDirectImage i).obj F)))
    (𝟙 _) (by simpa using directImage_complement_unit_eq_zero i F)).val

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem directImageToSectionsWithSupportOnApp_ι
    (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :
    directImageToSectionsWithSupportOnApp i F ≫
      (sectionsWithSupportOnι i).app ((abelianDirectImage i).obj F) = 𝟙 _ := by
  letI : HasLimit (parallelPair (abelianAdjunction (closedImmersionComplement i).ι).unit 0) :=
    HasLimitsOfShape.has_limit _
  letI : PreservesLimit (parallelPair (abelianAdjunction (closedImmersionComplement i).ι).unit 0)
      ((CategoryTheory.evaluation _ _).obj ((abelianDirectImage i).obj F)) :=
    PreservesLimitsOfShape.preservesLimit
  exact (KernelFork.IsLimit.lift'
    (KernelFork.mapIsLimit _
      (kernelIsKernel ((abelianAdjunction (closedImmersionComplement i).ι).unit))
      ((CategoryTheory.evaluation _ _).obj ((abelianDirectImage i).obj F)))
    (𝟙 _) (by simpa using directImage_complement_unit_eq_zero i F)).property

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical factorization of direct image through sections supported on the
closed subscheme, natural in the sheaf. -/
def directImageToSectionsWithSupportOn :
    abelianDirectImage i ⟶ abelianDirectImage i ⋙ sectionsWithSupportOn i where
  app := directImageToSectionsWithSupportOnApp i
  naturality F G f := by
    letI : IsIso ((sectionsWithSupportOnι i).app ((abelianDirectImage i).obj G)) :=
      NatIso.isIso_app_of_isIso
        (Functor.whiskerLeft (abelianDirectImage i) (sectionsWithSupportOnι i)) G
    apply (cancel_mono ((sectionsWithSupportOnι i).app
      ((abelianDirectImage i).obj G))).1
    dsimp
    rw [Category.assoc, directImageToSectionsWithSupportOnApp_ι, Category.comp_id,
      Category.assoc, (sectionsWithSupportOnι i).naturality,
      ← Category.assoc, directImageToSectionsWithSupportOnApp_ι, Category.id_comp]
    rfl

/-- The actual inverse of the unit on a supported sheaf. Transpose the specified
compatible-family lift to the descended sheaf, push it forward, and read its
identity coordinate. No inverse is selected from `sectionsWithSupportOn_unit_isIso`. -/
def sectionsWithSupportOnUnitInvApp
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (abelianDirectImage i).obj ((sectionsWithSupport i).obj F) ⟶
      (sectionsWithSupportOn i).obj F :=
  (abelianDirectImage i).map
    (((abelianAdjunctionDirectImage i).homEquiv
      ((sectionsWithSupportOn i).obj F) (supportedDescentSheaf i F)).symm
        ⟨supportedDescentPresheafLift i F⟩) ≫
    ⟨supportedDescentPresheafProjection i F⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The lift followed by the identity-coordinate projection is the identity. -/
@[reassoc (attr := simp)]
theorem sectionsWithSupportOnUnit_hom_inv_id_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (abelianAdjunctionDirectImage i).unit.app ((sectionsWithSupportOn i).obj F) ≫
      sectionsWithSupportOnUnitInvApp i F = 𝟙 _ := by
  rw [sectionsWithSupportOnUnitInvApp, ← Category.assoc]
  change ((abelianAdjunctionDirectImage i).homEquiv
      ((sectionsWithSupportOn i).obj F) (supportedDescentSheaf i F))
      (((abelianAdjunctionDirectImage i).homEquiv
        ((sectionsWithSupportOn i).obj F) (supportedDescentSheaf i F)).symm
        ⟨supportedDescentPresheafLift i F⟩) ≫
      ⟨supportedDescentPresheafProjection i F⟩ = 𝟙 _
  rw [Equiv.apply_symm_apply]
  exact Sheaf.hom_ext (supportedDescentPresheafLift_projection i F)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The other inverse law follows from the retraction and the explicit
closed-immersion counit isomorphism. It does not use the old supported-unit
invertibility instance. -/
@[reassoc (attr := simp)]
theorem sectionsWithSupportOnUnit_inv_hom_id_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    sectionsWithSupportOnUnitInvApp i F ≫
      (abelianAdjunctionDirectImage i).unit.app ((sectionsWithSupportOn i).obj F) =
        𝟙 _ := by
  let adj := abelianAdjunctionDirectImage i
  let L := abelianInverseImage i
  let R := abelianDirectImage i
  let H := (sectionsWithSupportOn i).obj F
  let g := sectionsWithSupportOnUnitInvApp i F
  let ε := (abelianAdjunctionDirectImageCounitIso i).app (L.obj H)
  have hg : adj.unit.app H ≫ g = 𝟙 H :=
    sectionsWithSupportOnUnit_hom_inv_id_app i F
  have hu : adj.unit.app (R.obj (L.obj H)) = R.map (L.map (adj.unit.app H)) := by
    apply (cancel_mono (R.map ε.hom)).1
    change adj.unit.app _ ≫ R.map (adj.counit.app _) =
      R.map (L.map (adj.unit.app H)) ≫ R.map (adj.counit.app _)
    calc
      _ = 𝟙 _ := adj.right_triangle_components _
      _ = R.map (L.map (adj.unit.app H) ≫ adj.counit.app (L.obj H)) :=
        ((congrArg R.map (adj.left_triangle_components H)).trans (R.map_id _)).symm
      _ = _ := R.map_comp _ _
  calc
    _ = adj.unit.app _ ≫ R.map (L.map g) := adj.unit.naturality g
    _ = R.map (L.map (adj.unit.app H)) ≫ R.map (L.map g) :=
      congrArg (fun f => f ≫ R.map (L.map g)) hu
    _ = R.map (L.map (adj.unit.app H) ≫ L.map g) := (R.map_comp _ _).symm
    _ = R.map (L.map (adj.unit.app H ≫ g)) :=
      congrArg R.map (L.map_comp _ _).symm
    _ = R.map (L.map (𝟙 H)) := congrArg (fun f : H ⟶ H => R.map (L.map f)) hg
    _ = 𝟙 _ := (congrArg R.map (L.map_id H)).trans (R.map_id _)

/-- The supported subsheaf is isomorphic to the direct image of its inverse image.
The forward map is the original unit with the continuous-direct-image comparison;
the inverse is the specified descent transpose followed by projection. -/
def sectionsWithSupportOnUnitIso :
    sectionsWithSupportOn i ≅ sectionsWithSupport i ⋙ abelianDirectImage i :=
  NatIso.ofComponents (fun F =>
    { hom := (abelianAdjunctionDirectImage i).unit.app ((sectionsWithSupportOn i).obj F)
      inv := sectionsWithSupportOnUnitInvApp i F
      hom_inv_id := sectionsWithSupportOnUnit_hom_inv_id_app i F
      inv_hom_id := sectionsWithSupportOnUnit_inv_hom_id_app i F })
    (fun f => (abelianAdjunctionDirectImage i).unit.naturality
      ((sectionsWithSupportOn i).map f))

/-- The forward supported unit retains its original affine-presentation formula. -/
theorem sectionsWithSupportOnUnitIso_hom :
    (sectionsWithSupportOnUnitIso i).hom =
      (Functor.rightUnitor (sectionsWithSupportOn i)).inv ≫
        Functor.whiskerLeft (sectionsWithSupportOn i) (abelianAdjunction i).unit ≫
        (Functor.associator _ _ _).inv ≫
        (Functor.isoWhiskerLeft (sectionsWithSupport i) (abelianDirectImageIso i)).hom := by
  ext F
  rfl

@[simp]
theorem sectionsWithSupportOnUnitIso_inv_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (sectionsWithSupportOnUnitIso i).inv.app F = sectionsWithSupportOnUnitInvApp i F := rfl

/-- The unit for direct image and sections with support, using the inverse-image
counit and the canonical kernel lift into supported sections on direct images. -/
def sectionsWithSupportAdjunctionUnit :
    𝟭 (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) ⟶
      abelianDirectImage i ⋙ sectionsWithSupport i :=
  (abelianAdjunctionDirectImageCounitIso i).inv ≫
    Functor.whiskerRight
      ((Functor.rightUnitor (abelianDirectImage i)).inv ≫
        directImageToSectionsWithSupportOn i)
      (abelianInverseImage i) ≫
    (Functor.associator _ _ _).hom

/-- The counit for direct image and sections with support is the inverse supported
unit followed by the supported-subsheaf inclusion. -/
def sectionsWithSupportAdjunctionCounit :
    sectionsWithSupport i ⋙ abelianDirectImage i ⟶
      𝟭 (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  (sectionsWithSupportOnUnitIso i).inv ≫ sectionsWithSupportOnι i

/-- The counit uses the actual supported-unit inverse and then the kernel inclusion. -/
@[simp]
theorem sectionsWithSupportAdjunctionCounit_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (sectionsWithSupportAdjunctionCounit i).app F =
      sectionsWithSupportOnUnitInvApp i F ≫ (sectionsWithSupportOnι i).app F := rfl

/-- The support-adjunction unit and counit satisfy the left triangle identity. -/
theorem sectionsWithSupportAdjunction_left_triangle :
    Functor.whiskerRight (sectionsWithSupportAdjunctionUnit i) (abelianDirectImage i) ≫
      (Functor.associator (abelianDirectImage i) (sectionsWithSupport i)
        (abelianDirectImage i)).hom ≫
      Functor.whiskerLeft (abelianDirectImage i) (sectionsWithSupportAdjunctionCounit i) =
    𝟙 (𝟭 (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) ⋙ abelianDirectImage i) := sorry

/-- The support-adjunction unit and counit satisfy the right triangle identity. -/
theorem sectionsWithSupportAdjunction_right_triangle :
    Functor.whiskerLeft (sectionsWithSupport i) (sectionsWithSupportAdjunctionUnit i) ≫
      (Functor.associator (sectionsWithSupport i) (abelianDirectImage i)
        (sectionsWithSupport i)).inv ≫
      Functor.whiskerRight (sectionsWithSupportAdjunctionCounit i) (sectionsWithSupport i) =
    𝟙 (sectionsWithSupport i ⋙ 𝟭 (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})) := sorry

/-- Morphisms from a closed-immersion direct image correspond naturally to morphisms
into sections with support on the closed subscheme. -/
def sectionsWithSupportHomEquiv (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((abelianDirectImage i).obj F ⟶ G) ≃ (F ⟶ (sectionsWithSupport i).obj G) :=
  (Adjunction.mkOfUnitCounit {
    unit := sectionsWithSupportAdjunctionUnit i
    counit := sectionsWithSupportAdjunctionCounit i
    left_triangle := sectionsWithSupportAdjunction_left_triangle i
    right_triangle := sectionsWithSupportAdjunction_right_triangle i }).homEquiv F G

/-- In the reverse hom-set map, push forward and apply the actual inverse unit
before the kernel inclusion. -/
theorem sectionsWithSupportHomEquiv_symm_apply
    (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (f : F ⟶ (sectionsWithSupport i).obj G) :
    (sectionsWithSupportHomEquiv i F G).symm f =
      (abelianDirectImage i).map f ≫ sectionsWithSupportOnUnitInvApp i G ≫
        (sectionsWithSupportOnι i).app G := rfl

/-- Closed-immersion direct image is left adjoint to sections with support. -/
def sectionsWithSupportAdjunction : abelianDirectImage i ⊣ sectionsWithSupport i :=
  let adj := Adjunction.mkOfUnitCounit {
    unit := sectionsWithSupportAdjunctionUnit i
    counit := sectionsWithSupportAdjunctionCounit i
    left_triangle := sectionsWithSupportAdjunction_left_triangle i
    right_triangle := sectionsWithSupportAdjunction_right_triangle i }
  Adjunction.mkOfHomEquiv {
    homEquiv := sectionsWithSupportHomEquiv i
    homEquiv_naturality_left_symm := adj.homEquiv_naturality_left_symm
    homEquiv_naturality_right := adj.homEquiv_naturality_right }

/-- Sections with support on a closed subscheme are additive, by their direct-image adjunction. -/
instance sectionsWithSupport_additive : (sectionsWithSupport i).Additive :=
  (sectionsWithSupportAdjunction i).right_adjoint_additive

variable [HasDerivedCategory.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory.{u + 1} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]

/-- Exact direct image along a closed immersion is its own total right-derived model. -/
def rightDerivedModel : RightDerivedModel (abelianDirectImage i) :=
  let directImage : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u} ⥤ₑ
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
    ⟨abelianDirectImage i, directImage_exact_of_isClosedImmersion i⟩
  Functor.RightDerived.Model.of (derivedDirectImage i)
    directImage.obj.mapDerivedCategoryFactorsh.inv
    (Functor.RightDerived.Exact.isRightDerived directImage.obj)

/-- Every total right-derived model of closed-immersion direct image is isomorphic
to its exact derived action. -/
def derivedDirectImageModelIso (model : RightDerivedModel (abelianDirectImage i)) :
    model.functor ≅ derivedDirectImage i :=
  model.iso (rightDerivedModel i)

/-- The exact inverse-image/direct-image adjunction descends to derived étale categories. -/
def inverseImageAdjunction :
    (abelianInverseImage i).mapDerivedCategory ⊣ derivedDirectImage i :=
  let directImage : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u} ⥤ₑ
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
    ⟨abelianDirectImage i, directImage_exact_of_isClosedImmersion i⟩
  Adjunction.mapDerivedCategory (R := directImage.obj) (abelianAdjunctionDirectImage i)

/-- Derived inverse image restricted to supported objects is left adjoint to lifted direct image. -/
def supportedInverseImageAdjunction :
    DerivedSupported.inclusion i ⋙ (abelianInverseImage i).mapDerivedCategory ⊣
      derivedDirectImage.toSupported i :=
  (inverseImageAdjunction i).restrictFullyFaithful
    (derivedSupportedOn i).fullyFaithfulι (Functor.FullyFaithful.id _)
    (Functor.rightUnitor _).symm (derivedDirectImage.toSupportedCompιIso i).symm

/-- The inverse equivalence to closed-immersion derived direct image is restricted inverse image. -/
def supportedQuasiInverse :
    (derivedDirectImage.toSupported i).inv ≅
      DerivedSupported.inclusion i ⋙ (abelianInverseImage i).mapDerivedCategory :=
  Adjunction.leftAdjointUniq
    (derivedDirectImage.toSupported i).asEquivalence.symm.toAdjunction
    (supportedInverseImageAdjunction i)

/-- The total right-derived functor of concrete sections with support, computed by K-injectives. -/
def derivedSectionsWithSupport : Derived X ⥤ Derived Z :=
  Functor.RightDerived.KInjective.functor (sectionsWithSupport i)

/-- Lifted derived direct image is left adjoint to restricted derived sections with support. -/
def supportedSectionsAdjunction :
    derivedDirectImage.toSupported i ⊣
      DerivedSupported.inclusion i ⋙ derivedSectionsWithSupport i :=
  (Adjunction.Derived.KInjective.adjunction
    (⟨abelianDirectImage i, directImage_exact_of_isClosedImmersion i⟩ :
      Sheaf Z.smallEtaleTopology AddCommGrpCat.{u} ⥤ₑ
        Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (sectionsWithSupport i) (sectionsWithSupportAdjunction i)).restrictFullyFaithful
      (Functor.FullyFaithful.id _) (derivedSupportedOn i).fullyFaithfulι
      (derivedDirectImage.toSupportedCompιIso i).symm (Functor.rightUnitor _).symm

/-- Restricted inverse image agrees with restricted total right-derived sections with support. -/
def supportedSectionsQuasiInverseIso :
    DerivedSupported.inclusion i ⋙ (abelianInverseImage i).mapDerivedCategory ≅
      DerivedSupported.inclusion i ⋙ derivedSectionsWithSupport i :=
  (supportedQuasiInverse i).symm ≪≫
    Adjunction.rightAdjointUniq (derivedDirectImage.toSupported i).asEquivalence.toAdjunction
      (supportedSectionsAdjunction i)

end AlgebraicGeometry.Scheme.Etale.ClosedImmersion
