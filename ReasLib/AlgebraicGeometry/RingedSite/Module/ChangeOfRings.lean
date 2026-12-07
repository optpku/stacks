module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coextension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension
public import ReasLib.AlgebraicGeometry.RingedSite.Basic

/-!
# Change of rings on a ringed site

This module contains same-site change-of-rings constructions for sheaves of
modules. The site and its structure sheaves are arbitrary.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w zM z t

namespace PresheafOfModules.ChangeOfRings

namespace RestrictionAdjunction

open CategoryTheory.Limits CategoryTheory.Functor Opposite

section EqualUniverses

variable {C : Type u} [Category.{v} C] {R S : Cᵒᵖ ⥤ RingCat.{z}}

/-- A free presheaf remains corepresentable after restricting scalars: both Hom sets are
the maps from its generators to the same underlying presheaf of sets. -/
private def freeCorepresentable (α : R ⟶ S) (F : Cᵒᵖ ⥤ Type z) :
    (PresheafOfModules.restrictScalars α ⋙
      coyoneda.obj (op ((PresheafOfModules.free R).obj F))).CorepresentableBy
        ((PresheafOfModules.free S).obj F) where
  homEquiv {M} := ((PresheafOfModules.freeAdjunction S).homEquiv F M).trans
    ((PresheafOfModules.freeAdjunction R).homEquiv F
      ((PresheafOfModules.restrictScalars α).obj M)).symm
  homEquiv_comp {M N} f g := by
    change ((PresheafOfModules.freeAdjunction R).homEquiv F
      ((PresheafOfModules.restrictScalars α).obj N)).symm
        (((PresheafOfModules.freeAdjunction S).homEquiv F N) (g ≫ f)) =
      ((PresheafOfModules.freeAdjunction R).homEquiv F
        ((PresheafOfModules.restrictScalars α).obj M)).symm
          (((PresheafOfModules.freeAdjunction S).homEquiv F M) g) ≫
            (PresheafOfModules.restrictScalars α).map f
    apply ((PresheafOfModules.freeAdjunction R).homEquiv _ _).injective
    simp only [Equiv.apply_symm_apply,
      Adjunction.homEquiv_naturality_right]
    rfl

private abbrev generators (M : PresheafOfModules.{z} R) :=
  (PresheafOfModules.free R).obj (M.presheaf ⋙ forget _)

/-- The free-forgetful counit is surjective on every section. -/
private def evaluationMap (M : PresheafOfModules.{z} R) : generators M ⟶ M :=
  (PresheafOfModules.freeAdjunction R).counit.app M

private instance evaluationMap_epi (M : PresheafOfModules.{z} R) : Epi (evaluationMap M) :=
  PresheafOfModules.epi_of_surjective (fun _ m ↦
    ⟨ModuleCat.freeMk m, ModuleCat.freeDesc_apply _ m⟩)

private def relations (M : PresheafOfModules.{z} R) :
    generators (kernel (evaluationMap M)) ⟶ generators M :=
  evaluationMap (kernel (evaluationMap M)) ≫ kernel.ι _

private theorem relations_evaluationMap (M : PresheafOfModules.{z} R) :
    relations M ≫ evaluationMap M = 0 := by simp [relations]

/-- Free generators for the evaluation kernel give a cokernel presentation, without
indexing a coproduct by the objects or arrows of the site. -/
private def presentationIsColimit (M : PresheafOfModules.{z} R) :
    IsColimit (CokernelCofork.ofπ _ (relations_evaluationMap M)) := by
  let A := ShortComplex.mk _ _ (relations_evaluationMap M)
  let B := ShortComplex.mk _ _ (kernel.condition (evaluationMap M))
  let f : A ⟶ B :=
    { τ₁ := evaluationMap _
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _ }
  exact ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).2
    (B.exact_of_f_is_kernel (kernelIsKernel _))).gIsCokernel

private theorem restrictScalarsIsRightAdjointOfEqualUniverses (α : R ⟶ S) :
    (PresheafOfModules.restrictScalars.{z} α).IsRightAdjoint := by
  apply isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
  ext M
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  apply leftAdjointObjIsDefined_of_isColimit (presentationIsColimit M)
  rintro (_ | _)
  all_goals exact (freeCorepresentable α _).isCorepresentable

end EqualUniverses

namespace CoefficientResize

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [UnivLE.{w, z}]

/-- Resize only the coefficients. Every structure map uses the same decoding ring
equivalences, so no bound on a maximum of independent universes is required. -/
private def coefficients (R : Cᵒᵖ ⥤ RingCat.{w}) : Cᵒᵖ ⥤ RingCat.{z} where
  obj X := RingCat.of (Shrink.{z} (R.obj X))
  map {X Y} f := RingCat.ofHom
    ((Shrink.ringEquiv.{z} (R.obj Y)).symm.toRingHom.comp
      ((R.map f).hom.comp (Shrink.ringEquiv.{z} (R.obj X)).toRingHom))
  map_id X := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro x
    change (Shrink.ringEquiv.{z} (R.obj X)).symm
      ((R.map (𝟙 X)).hom (Shrink.ringEquiv.{z} (R.obj X) x)) = x
    rw [R.map_id]
    exact (Shrink.ringEquiv.{z} (R.obj X)).symm_apply_apply x
  map_comp {X Y Z} f g := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro x
    change (Shrink.ringEquiv.{z} (R.obj Z)).symm
      ((R.map (f ≫ g)).hom (Shrink.ringEquiv.{z} (R.obj X) x)) = _
    rw [R.map_comp]
    exact (congrArg ((Shrink.ringEquiv.{z} (R.obj Z)).symm ∘ (R.map g).hom)
      ((Shrink.ringEquiv.{z} (R.obj Y)).apply_symm_apply
        ((R.map f).hom (Shrink.ringEquiv.{z} (R.obj X) x)))).symm

private def coefficientMap {R S : Cᵒᵖ ⥤ RingCat.{w}} (α : R ⟶ S) :
    coefficients R ⟶ coefficients S where
  app X := RingCat.ofHom
    ((Shrink.ringEquiv.{z} (S.obj X)).symm.toRingHom.comp
      ((α.app X).hom.comp (Shrink.ringEquiv.{z} (R.obj X)).toRingHom))
  naturality {X Y} f := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro x
    change (Shrink.ringEquiv.{z} (S.obj Y)).symm
      ((α.app Y).hom (Shrink.ringEquiv.{z} (R.obj Y)
        ((Shrink.ringEquiv.{z} (R.obj Y)).symm
          ((R.map f).hom (Shrink.ringEquiv.{z} (R.obj X) x))))) =
      (Shrink.ringEquiv.{z} (S.obj Y)).symm
        ((S.map f).hom (Shrink.ringEquiv.{z} (S.obj X)
          ((Shrink.ringEquiv.{z} (S.obj X)).symm
            ((α.app X).hom (Shrink.ringEquiv.{z} (R.obj X) x)))))
    simp only [RingEquiv.apply_symm_apply]
    exact congrArg (Shrink.ringEquiv.{z} (S.obj Y)).symm
      (RingHom.congr_fun (congrArg RingCat.Hom.hom (α.naturality f)) _)

variable (R : Cᵒᵖ ⥤ RingCat.{w})

private def obj (M : PresheafOfModules.{t} R) : PresheafOfModules.{t} (coefficients R) where
  obj X := (ModuleCat.restrictScalars (Shrink.ringEquiv.{z} (R.obj X)).toRingHom).obj
    (M.obj X)
  map {X Y} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (Shrink.ringEquiv.{z} (R.obj X)).toRingHom).obj
      (M.obj X))
    (Y := (ModuleCat.restrictScalars ((coefficients R).map f).hom).obj
      ((ModuleCat.restrictScalars (Shrink.ringEquiv.{z} (R.obj Y)).toRingHom).obj
        (M.obj Y)))
    { toFun := M.map f
      map_add' := (M.map f).hom.map_add
      map_smul' := by
        intro a m
        change M.map f (Shrink.ringEquiv.{z} (R.obj X) a • m) =
          Shrink.ringEquiv.{z} (R.obj Y)
            ((Shrink.ringEquiv.{z} (R.obj Y)).symm
              ((R.map f).hom (Shrink.ringEquiv.{z} (R.obj X) a))) • M.map f m
        rw [RingEquiv.apply_symm_apply]
        exact M.map_smul f _ m }
  map_id X := by ext x; exact CategoryTheory.congr_fun (M.map_id X) x
  map_comp f g := by ext x; exact M.map_comp_apply f g x

private def inverseObj (M : PresheafOfModules.{t} (coefficients R)) : PresheafOfModules.{t} R where
  obj X := (ModuleCat.restrictScalars
    (Shrink.ringEquiv.{z} (R.obj X)).symm.toRingHom).obj (M.obj X)
  map {X Y} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars
      (Shrink.ringEquiv.{z} (R.obj X)).symm.toRingHom).obj (M.obj X))
    (Y := (ModuleCat.restrictScalars (R.map f).hom).obj
      ((ModuleCat.restrictScalars
        (Shrink.ringEquiv.{z} (R.obj Y)).symm.toRingHom).obj (M.obj Y)))
    { toFun := M.map f
      map_add' := (M.map f).hom.map_add
      map_smul' := by
        intro a m
        change M.map f ((Shrink.ringEquiv.{z} (R.obj X)).symm a • m) =
          (Shrink.ringEquiv.{z} (R.obj Y)).symm ((R.map f).hom a) • M.map f m
        have h := M.map_smul f ((Shrink.ringEquiv.{z} (R.obj X)).symm a) m
        change M.map f ((Shrink.ringEquiv.{z} (R.obj X)).symm a • m) =
          (Shrink.ringEquiv.{z} (R.obj Y)).symm
            ((R.map f).hom (Shrink.ringEquiv.{z} (R.obj X)
              ((Shrink.ringEquiv.{z} (R.obj X)).symm a))) • M.map f m at h
        rw [RingEquiv.apply_symm_apply] at h
        exact h }
  map_id X := by ext x; exact CategoryTheory.congr_fun (M.map_id X) x
  map_comp f g := by ext x; exact M.map_comp_apply f g x

private def functor : PresheafOfModules.{t} R ⥤ PresheafOfModules.{t} (coefficients R) where
  obj := obj R
  map f :=
    { app X := (ModuleCat.restrictScalars
        (Shrink.ringEquiv.{z} (R.obj X)).toRingHom).map (f.app X)
      naturality g := by ext x; exact PresheafOfModules.naturality_apply f g x }
  map_id M := by ext X x; rfl
  map_comp f g := by ext X x; rfl

private def inverse : PresheafOfModules.{t} (coefficients R) ⥤ PresheafOfModules.{t} R where
  obj := inverseObj R
  map f :=
    { app X := (ModuleCat.restrictScalars
        (Shrink.ringEquiv.{z} (R.obj X)).symm.toRingHom).map (f.app X)
      naturality g := by ext x; exact PresheafOfModules.naturality_apply f g x }
  map_id M := by ext X x; rfl
  map_comp f g := by ext X x; rfl

private def unitIso : 𝟭 _ ≅ functor R ⋙ inverse R :=
  NatIso.ofComponents
    (fun M ↦ PresheafOfModules.isoMk
      (fun X ↦ (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
        (Shrink.ringEquiv.{z} (R.obj X))).unitIso.app (M.obj X))
      (fun {X Y} f ↦ by ext x; rfl))
    (fun f ↦ by ext X x; rfl)

private def counitIso : inverse R ⋙ functor R ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M ↦ PresheafOfModules.isoMk
      (fun X ↦ (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
        (Shrink.ringEquiv.{z} (R.obj X))).counitIso.app (M.obj X))
      (fun {X Y} f ↦ by ext x; rfl))
    (fun f ↦ by ext X x; rfl)

/-- Coefficient transport preserves the actual section carriers and restriction functions. -/
private def equivalence : PresheafOfModules.{t} R ≌ PresheafOfModules.{t} (coefficients R) where
  functor := functor R
  inverse := inverse R
  unitIso := unitIso R
  counitIso := counitIso R
  functor_unitIso_comp M := by ext X x; rfl

/-- Restriction of scalars commutes with coefficient transport by identity maps on sections. -/
private def restrictScalarsIso {S : Cᵒᵖ ⥤ RingCat.{w}} (α : R ⟶ S) :
    PresheafOfModules.restrictScalars.{t} α ⋙ functor R ≅
      functor S ⋙ PresheafOfModules.restrictScalars (coefficientMap α) :=
  NatIso.ofComponents
    (fun M ↦ PresheafOfModules.isoMk (fun X ↦
      ModuleCat.restrictScalarsCongr
        (show (α.app X).hom.comp (Shrink.ringEquiv.{z} (R.obj X)).toRingHom =
          (Shrink.ringEquiv.{z} (S.obj X)).toRingHom.comp
            ((coefficientMap α).app X).hom from by
          ext a
          exact ((Shrink.ringEquiv.{z} (S.obj X)).apply_symm_apply _).symm) |>.app (M.obj X))
      (fun {X Y} f ↦ by ext x; rfl))
    (fun f ↦ by ext X x; rfl)


end CoefficientResize

end RestrictionAdjunction

/-- Restriction of scalars for module presheaves has a left adjoint when the coefficient
universe fits in the section universe. The site object and arrow universes are unrestricted.
The proof uses free module presheaves and their cokernel presentations; the existing pullback
owner can therefore select a left adjoint from a proved universal property. -/
theorem restrictScalars_isRightAdjoint_of_univLE
    {C : Type u} [Category.{v} C] {R S : Cᵒᵖ ⥤ RingCat.{w}}
    [UnivLE.{w, z}] (α : R ⟶ S) :
    (PresheafOfModules.restrictScalars.{z} α).IsRightAdjoint := by
  let E := RestrictionAdjunction.CoefficientResize.equivalence.{u, v, w, z, z} R
  let E' := RestrictionAdjunction.CoefficientResize.equivalence.{u, v, w, z, z} S
  letI : (PresheafOfModules.restrictScalars.{z}
      (RestrictionAdjunction.CoefficientResize.coefficientMap α)).IsRightAdjoint :=
    RestrictionAdjunction.restrictScalarsIsRightAdjointOfEqualUniverses _
  let e : PresheafOfModules.restrictScalars.{z} α ⋙ E.functor ≅
      E'.functor ⋙ PresheafOfModules.restrictScalars
        (RestrictionAdjunction.CoefficientResize.coefficientMap α) :=
    RestrictionAdjunction.CoefficientResize.restrictScalarsIso R α
  letI : (PresheafOfModules.restrictScalars.{z} α ⋙ E.functor).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso e.symm
  exact (Functor.isRightAdjoint_comp_iff_left _ E.functor).mp inferInstance

end PresheafOfModules.ChangeOfRings

namespace RingedSite.SameSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {O O' : Sheaf J RingCat.{w}}

/-- A morphism of ring sheaves on one site, written in the adjoint structure-map orientation
required by a morphism of ringed sites. -/
@[stacks 03CZ "same-site ringed-site structure map"]
abbrev structureMap (α : O ⟶ O') :
    O ⟶ ((𝟭 C).sheafPushforwardContinuous RingCat.{w} J J).obj O' :=
  α ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app O'

/-- The same-site morphism of ringed sites induced by a morphism of arbitrary ring sheaves. -/
@[stacks 03CZ "same-site morphism of ringed sites"]
abbrev hom (α : O ⟶ O') :
    RingedSite.Hom (RingedSite.ofRingSheaf J O') (RingedSite.ofRingSheaf J O) where
  base := 𝟭 C
  isMorphismOfSites := inferInstance
  structureSheafMap := structureMap α



end RingedSite.SameSite

namespace SheafOfModules.RingedSite

/-- The same-site morphism of commutative ringed sites induced by a morphism of structure sheaves
on a fixed site. -/
@[stacks 03CZ "same-site commutative ringed-site morphism"]
abbrev sameSiteHom {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    {𝒪 𝒪' : Sheaf J CommRingCat.{w}} (α : 𝒪 ⟶ 𝒪') :
    RingedSite.Hom (RingedSite.ofCommRingSheaf J 𝒪') (RingedSite.ofCommRingSheaf J 𝒪) where
  base := 𝟭 C
  isMorphismOfSites := inferInstance
  structureSheafMap := ringedSiteStructureMap α

section Extension

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O₀ O₁ O₂ : Sheaf J CommRingCat.{w}}

/-- Same-site scalar extension is pointwise tensor followed by sheafification;
its construction does not impose a small-category bound on the site. -/
def explicitExtendAlong (α : O₀ ⟶ O₁) :
    SheafOfModules.{w} (ringSheaf J O₀) ⥤ SheafOfModules.{w} (ringSheaf J O₁) := by
  let sh : PresheafOfModules.{w} (ringSheaf J O₁).obj ⥤
      SheafOfModules.{w} (ringSheaf J O₁) :=
    PresheafOfModules.sheafification (𝟙 (ringSheaf J O₁).obj)
  exact SheafOfModules.forget (ringSheaf J O₀) ⋙
    PresheafOfModules.SameSiteTensorExtension.functor α.hom ⋙ sh

/-- Tensor extension followed by sheafification has the Hom correspondence with
restriction of scalars on module sheaves. -/
private def explicitExtendRestrictHomEquiv (α : O₀ ⟶ O₁)
    (M : SheafOfModules.{w} (ringSheaf J O₀))
    (N : SheafOfModules.{w} (ringSheaf J O₁)) :
    ((explicitExtendAlong α).obj M ⟶ N) ≃
      (M ⟶ (restrictionAlong.{u, v, w, w} α).obj N) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O₁).obj)).homEquiv _ _).trans
    (((PresheafOfModules.SameSiteTensorExtension.adjunction α.hom).homEquiv M.val N.val).trans
      ((SheafOfModules.fullyFaithfulForget (ringSheaf J O₀)).homEquiv
        (Y := (restrictionAlong.{u, v, w, w} α).obj N)).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse scalar-extension Hom correspondence commutes with precomposition. -/
private theorem explicitExtendRestrictHomEquiv_naturality_left_symm (α : O₀ ⟶ O₁) :
    ∀ {M' M : SheafOfModules.{w} (ringSheaf J O₀)}
      {N : SheafOfModules.{w} (ringSheaf J O₁)}
      (f : M' ⟶ M) (g : M ⟶ (restrictionAlong.{u, v, w, w} α).obj N),
      (explicitExtendRestrictHomEquiv α M' N).symm (f ≫ g) =
        (explicitExtendAlong α).map f ≫
          (explicitExtendRestrictHomEquiv α M N).symm g := by
  intros
  dsimp [explicitExtendRestrictHomEquiv, Functor.FullyFaithful.homEquiv]
  erw [Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_naturality_left_symm]
  simp only [explicitExtendAlong, Functor.comp_map,
    Functor.map_comp, Category.assoc]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar-extension Hom correspondence commutes with postcomposition. -/
private theorem explicitExtendRestrictHomEquiv_naturality_right (α : O₀ ⟶ O₁) :
    ∀ {M : SheafOfModules.{w} (ringSheaf J O₀)}
      {N N' : SheafOfModules.{w} (ringSheaf J O₁)}
      (f : (explicitExtendAlong α).obj M ⟶ N) (g : N ⟶ N'),
      explicitExtendRestrictHomEquiv α M N' (f ≫ g) =
        explicitExtendRestrictHomEquiv α M N f ≫
          (restrictionAlong.{u, v, w, w} α).map g := by
  intros
  dsimp [explicitExtendRestrictHomEquiv, Functor.FullyFaithful.homEquiv]
  erw [Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_right]
  rfl

/-- The explicit tensor/sheafification adjunction on independently-sized sites. -/
@[no_expose] def explicitExtendRestrictAdj (α : O₀ ⟶ O₁) :
    explicitExtendAlong α ⊣ restrictionAlong.{u, v, w, w} α :=
  Adjunction.mkOfHomEquiv
    { homEquiv := explicitExtendRestrictHomEquiv α
      homEquiv_naturality_left_symm := explicitExtendRestrictHomEquiv_naturality_left_symm α
      homEquiv_naturality_right := explicitExtendRestrictHomEquiv_naturality_right α }

/-- Restriction of scalars for sheaves of modules is a right adjoint. -/
instance restrictionAlong_isRightAdjoint (α : O₀ ⟶ O₁) :
    (restrictionAlong.{u, v, w, w} α).IsRightAdjoint :=
  (explicitExtendRestrictAdj α).isRightAdjoint

/-- Same-site pushforward of module sheaves is a right adjoint. -/
instance sameSitePushforward_isRightAdjoint (α : O₀ ⟶ O₁) :
    (SheafOfModules.pushforward.{w} (ringedSiteStructureMap α)).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso (SheafOfModules.ChangeOfRings.pushforwardIso
    (ringSheafMap α)).symm

/-- Extension of scalars for module sheaves along a same-site morphism of commutative ring
sheaves. -/
@[stacks 03CZ "same-site extension of scalars"]
noncomputable abbrev extendAlong (alpha : O₀ ⟶ O₁) :
    ringedSiteModuleCategory.{u, v, w, w} J O₀ ⥤ ringedSiteModuleCategory.{u, v, w, w} J O₁ :=
  SheafOfModules.ChangeOfRings.extendScalars (ringSheafMap alpha)

/-- Same-site extension of scalars is left adjoint to restriction of scalars. -/
@[stacks 03CZ "same-site extension-restriction adjunction"]
noncomputable def extendRestrictAdj (alpha : O₀ ⟶ O₁) :
    extendAlong alpha ⊣ restrictionAlong.{u, v, w, w} alpha :=
  SheafOfModules.ChangeOfRings.extendRestrictAdjunction (ringSheafMap alpha)

/-- Pullback of module sheaves along a same-site morphism is canonically isomorphic
to extension of scalars along its structure-sheaf map. -/
@[stacks 03CZ "same-site pullback as extension of scalars"]
noncomputable def pullbackExtendIso (alpha : O₀ ⟶ O₁) :
    SheafOfModules.pullback.{w} (ringedSiteStructureMap alpha) ≅ extendAlong alpha :=
  SheafOfModules.ChangeOfRings.pullbackIso (ringSheafMap alpha)

/-- Forgetting commutativity carries a composite of commutative ring-sheaf maps to the
composite of the underlying ring-sheaf maps. -/
theorem ringSheafMap_comp (alpha : O₀ ⟶ O₁) (beta : O₁ ⟶ O₂) :
    ringSheafMap (alpha ≫ beta) = ringSheafMap alpha ≫ ringSheafMap beta := sorry

/-- Forgetting commutativity carries the identity of a commutative ring sheaf to the identity
of its underlying ring sheaf. -/
theorem ringSheafMap_id (O : Sheaf J CommRingCat.{w}) :
    ringSheafMap (𝟙 O) = 𝟙 (ringSheaf J O) := sorry

/-- Extension of scalars along the identity ring-sheaf morphism is canonically isomorphic to
the identity functor. -/
noncomputable def extendIdIso (O : Sheaf J CommRingCat.{w}) :
    extendAlong (𝟙 O) ≅ Functor.id (ringedSiteModuleCategory.{u, v, w, w} J O) :=
  Adjunction.leftAdjointUniq (extendRestrictAdj (𝟙 O))
    ((Adjunction.id :
        Functor.id (ringedSiteModuleCategory.{u, v, w, w} J O) ⊣
          Functor.id (ringedSiteModuleCategory.{u, v, w, w} J O)).ofNatIsoRight
      (SheafOfModules.Restriction.idIso' (ringSheafMap (𝟙 O)) (ringSheafMap_id O)))

/-- Successive same-site extensions of scalars are canonically isomorphic to extension along
the composite ring-sheaf morphism. -/
noncomputable def extendCompIso (alpha : O₀ ⟶ O₁) (beta : O₁ ⟶ O₂) :
    extendAlong alpha ⋙ extendAlong beta ≅ extendAlong (alpha ≫ beta) :=
  Adjunction.leftAdjointUniq
    (((extendRestrictAdj alpha).comp (extendRestrictAdj beta)).ofNatIsoRight
      (SheafOfModules.Restriction.compIso'
        (ringSheafMap alpha) (ringSheafMap beta) (ringSheafMap (alpha ≫ beta))
        (ringSheafMap_comp alpha beta)))
    (extendRestrictAdj (alpha ≫ beta))

/-- Extension of scalars on cochain complexes along a same-site morphism of commutative ring
sheaves. -/
noncomputable abbrev extendComplex (alpha : O₀ ⟶ O₁) :
    CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J O₀) ℤ ⥤
      CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J O₁) ℤ :=
  (extendAlong alpha).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Pullback of cochain complexes along a same-site morphism is canonically isomorphic
to extension of scalars along its structure-sheaf map. -/
@[stacks 03CZ "same-site pullback of complexes as extension of scalars"]
noncomputable def pullbackComplexExtendIso (alpha : O₀ ⟶ O₁) :
    (SheafOfModules.pullback.{w} (ringedSiteStructureMap alpha)).mapHomologicalComplex
        (ComplexShape.up ℤ) ≅
      extendComplex alpha :=
  NatIso.mapHomologicalComplex (pullbackExtendIso alpha) (ComplexShape.up ℤ)

/-- Successive extensions of cochain complexes are canonically isomorphic to extension along
the composite ring-sheaf morphism. -/
noncomputable def extendComplexCompIso (alpha : O₀ ⟶ O₁) (beta : O₁ ⟶ O₂) :
    extendComplex alpha ⋙ extendComplex beta ≅ extendComplex (alpha ≫ beta) :=
  Functor.mapHomologicalComplexCompIso (extendCompIso alpha beta) (ComplexShape.up ℤ)

/-- Extension of cochain complexes along the identity ring-sheaf morphism is canonically
isomorphic to the identity functor. -/
noncomputable def extendComplexIdIso (O : Sheaf J CommRingCat.{w}) :
    extendComplex (𝟙 O) ≅
      Functor.id (CochainComplex (ringedSiteModuleCategory.{u, v, w, w} J O) ℤ) :=
  NatIso.mapHomologicalComplex (extendIdIso O) (ComplexShape.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)



end Extension

section

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]

namespace Coextension

/-- The restriction–coextension Hom equivalence associated to an explicitly
supplied right adjoint of same-site restriction of scalars.  This is the choice-free categorical
core with respect to adjoint selection: the coextension functor and its adjunction are data,
rather than being recovered from an existential `Functor.IsLeftAdjoint` witness. -/
@[stacks 0932 "restriction-coextension Hom equivalence"]
def homEquiv
    {𝒪 𝒪' : Sheaf J CommRingCat.{max u v}} (α : 𝒪 ⟶ 𝒪')
    (H : ringedSiteModuleCategory J 𝒪 ⥤ ringedSiteModuleCategory J 𝒪')
    (adj : restrictionAlong α ⊣ H)
    (G : ringedSiteModuleCategory J 𝒪') (F : ringedSiteModuleCategory J 𝒪) :
    ((restrictionAlong α).obj G ⟶ F) ≃ (G ⟶ H.obj F) :=
  adj.homEquiv G F

/-- The forward restriction–coextension correspondence is composition with the adjunction unit,
followed by the coextension of the given morphism. -/
theorem homEquiv_apply
    {𝒪 𝒪' : Sheaf J CommRingCat.{max u v}} (α : 𝒪 ⟶ 𝒪')
    (H : ringedSiteModuleCategory J 𝒪 ⥤ ringedSiteModuleCategory J 𝒪')
    (adj : restrictionAlong α ⊣ H)
    (G : ringedSiteModuleCategory J 𝒪') (F : ringedSiteModuleCategory J 𝒪)
    (f : (restrictionAlong α).obj G ⟶ F) :
    homEquiv α H adj G F f = adj.unit.app G ≫ H.map f := sorry

/-- The inverse restriction–coextension correspondence restricts a coextension morphism and then
composes with the adjunction counit. -/
theorem homEquiv_symm_apply
    {𝒪 𝒪' : Sheaf J CommRingCat.{max u v}} (α : 𝒪 ⟶ 𝒪')
    (H : ringedSiteModuleCategory J 𝒪 ⥤ ringedSiteModuleCategory J 𝒪')
    (adj : restrictionAlong α ⊣ H)
    (G : ringedSiteModuleCategory J 𝒪') (F : ringedSiteModuleCategory J 𝒪)
    (g : G ⟶ H.obj F) :
    (homEquiv α H adj G F).symm g =
      (restrictionAlong α).map g ≫ adj.counit.app F := sorry

/-- The restriction–coextension Hom equivalence is contravariantly natural in the
`𝒪'`-module. -/
theorem homEquiv_naturality_source
    {𝒪 𝒪' : Sheaf J CommRingCat.{max u v}} (α : 𝒪 ⟶ 𝒪')
    (H : ringedSiteModuleCategory J 𝒪 ⥤ ringedSiteModuleCategory J 𝒪')
    (adj : restrictionAlong α ⊣ H)
    {G' G : ringedSiteModuleCategory J 𝒪'} {F : ringedSiteModuleCategory J 𝒪}
    (g : G' ⟶ G) (f : (restrictionAlong α).obj G ⟶ F) :
    homEquiv α H adj G' F ((restrictionAlong α).map g ≫ f) =
      g ≫ homEquiv α H adj G F f := sorry

/-- The restriction–coextension Hom equivalence is covariantly natural in the `𝒪`-module. -/
theorem homEquiv_naturality_target
    {𝒪 𝒪' : Sheaf J CommRingCat.{max u v}} (α : 𝒪 ⟶ 𝒪')
    (H : ringedSiteModuleCategory J 𝒪 ⥤ ringedSiteModuleCategory J 𝒪')
    (adj : restrictionAlong α ⊣ H)
    {G : ringedSiteModuleCategory J 𝒪'} {F F' : ringedSiteModuleCategory J 𝒪}
    (f : (restrictionAlong α).obj G ⟶ F) (h : F ⟶ F') :
    homEquiv α H adj G F' (f ≫ h) =
      homEquiv α H adj G F f ≫ H.map h := sorry

end Coextension

namespace coextendAlong

/-- The restriction–coextension Hom equivalence of explicit local currying and evaluation. -/
noncomputable abbrev homEquiv
    {𝒪 𝒪' : Sheaf J CommRingCat.{max u v}} (α : 𝒪 ⟶ 𝒪')
    [UnivLE.{max u v, zM}]
    (G : ringedSiteModuleCategory.{u, v, zM, max u v} J 𝒪')
    (F : ringedSiteModuleCategory.{u, v, zM, max u v} J 𝒪) :
    ((restrictionAlong α).obj G ⟶ F) ≃
      (G ⟶ (coextendAlong α).obj F) :=
  (restrictionCoextendAdj α).homEquiv G F

end coextendAlong


end

end SheafOfModules.RingedSite
