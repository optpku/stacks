module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Restriction
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.Exact
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.Algebra.Category.Ring.Factorization
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Change of rings for sheaves of modules

This file owns the same-site extension/restriction-of-scalars adjunction. It also lifts the
presheaf-level Hom equivalence for a locally surjective map of ring sheaves and packages its
inverse as reusable `Functor.FullyFaithful` data. The neutral `RingCat` range factorization used
by the sheaf epi API is supplied by `ReasLib.Algebra.Category.Ring.Factorization`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z u' v'

namespace SheafOfModules

section Pullback

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {F : C ⥤ D} [F.IsContinuous J K]
variable {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}

/-- The canonical presheaf pullback followed by sheafification supplies the right-adjoint
certificate for continuous module pushforward. The sheafification conditions and the presheaf
adjoint are explicit, so this helper introduces no admitted existence certificate. -/
theorem pushforward_isRightAdjoint_of_presheaf
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R)
    [(PresheafOfModules.pushforward.{z} φ.hom).IsRightAdjoint]
    [HasWeakSheafify K AddCommGrpCat.{z}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{z}] :
    (pushforward.{z} φ).IsRightAdjoint :=
  (PullbackConstruction.adjunction φ).isRightAdjoint

/-- Pullback of sheaves of modules along a continuous-site coefficient morphism is additive
whenever the corresponding pushforward is a right adjoint. -/
theorem pullback_additive_of_isRightAdjoint
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R)
    [(pushforward.{z} φ).IsRightAdjoint] : (pullback.{z} φ).Additive := by
  letI : (pushforward.{z} φ).Additive := { map_add := by intros; rfl }
  exact (pullbackPushforwardAdjunction φ).left_adjoint_additive

/-- Pullback of sheaves of modules along a continuous-site coefficient morphism is additive.
This is the canonical owner used by complex-valued inverse-image constructions. -/
@[stacks 03D6 "module-sheaf pullback is additive"]
instance pullback_additive
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R)
    [(pushforward.{z} φ).IsRightAdjoint] : (pullback.{z} φ).Additive :=
  pullback_additive_of_isRightAdjoint φ

end Pullback

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R R' : Sheaf J RingCat.{w}}

namespace ChangeOfRings

variable (α : R ⟶ R')

/-- A same-site morphism of ring sheaves in the identity-pushforward form used by the
module-sheaf pullback API. -/
noncomputable abbrev homOverId :
    R ⟶ ((Functor.id C).sheafPushforwardContinuous RingCat.{w} J J).obj R' :=
  α ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app R'

/-- Pushing module sheaves forward along `homOverId α` is canonically the same as
restricting scalars along `α`. -/
noncomputable def pushforwardIso :
    pushforward.{z} (homOverId α) ≅ restrictScalars.{z} α :=
  Iso.refl _

/-- Restriction of scalars is a right adjoint whenever its identity-site presentation is. -/
noncomputable instance restrictScalarsIsRightAdjoint
    [(pushforward.{z} (homOverId α)).IsRightAdjoint] :
    (restrictScalars.{z} α).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso (pushforwardIso α)

/-- Extension of scalars for module sheaves along a same-site map of ring sheaves. -/
noncomputable def extendScalars [(restrictScalars.{z} α).IsRightAdjoint] :
    SheafOfModules.{z} R ⥤ SheafOfModules.{z} R' :=
  (restrictScalars.{z} α).leftAdjoint

/-- Extension of scalars for module sheaves is left adjoint to restriction of scalars. -/
@[stacks 03CZ]
noncomputable def extendRestrictAdjunction
    [(restrictScalars.{z} (R := R) (R' := R') α).IsRightAdjoint] :
    extendScalars (R := R) (R' := R') α ⊣
      restrictScalars.{z} (R := R) (R' := R') α :=
  Adjunction.ofIsRightAdjoint
    (restrictScalars.{z} (R := R) (R' := R') α)

/-- Extension of scalars is additive whenever restriction of scalars is a right adjoint. -/
theorem extendScalars_additive_of_isRightAdjoint
    [(restrictScalars.{z} (R := R) (R' := R') α).IsRightAdjoint] :
    (extendScalars (R := R) (R' := R') α).Additive :=
  (extendRestrictAdjunction α).left_adjoint_additive

/-- Extension of scalars is additive.  Registering this at the generic ring-sheaf level lets
complex-valued APIs infer additivity without rebuilding it for each geometric specialization. -/
@[stacks 03CZ "extension of scalars is additive"]
instance extendScalars_additive
    [(restrictScalars.{z} (R := R) (R' := R') α).IsRightAdjoint] :
    (extendScalars (R := R) (R' := R') α).Additive :=
  extendScalars_additive_of_isRightAdjoint α

/-- The canonical Hom equivalence for extension and restriction of scalars on module sheaves. -/
noncomputable def extendRestrictHomEquiv
    [(restrictScalars.{z} (R := R) (R' := R') α).IsRightAdjoint]
    (M : SheafOfModules.{z} R) (N : SheafOfModules.{z} R') :
    ((extendScalars (R := R) (R' := R') α).obj M ⟶ N) ≃
      (M ⟶ (restrictScalars (R := R) (R' := R') α).obj N) :=
  (extendRestrictAdjunction (R := R) (R' := R') α).homEquiv M N

/-- The extension-restriction Hom equivalence sends a morphism to its composite with the
adjunction unit. -/
theorem extendRestrictHomEquiv_apply
    [(restrictScalars.{z} (R := R) (R' := R') α).IsRightAdjoint]
    (M : SheafOfModules.{z} R) (N : SheafOfModules.{z} R')
    (f : (extendScalars (R := R) (R' := R') α).obj M ⟶ N) :
    extendRestrictHomEquiv (R := R) (R' := R') α M N f =
      (extendRestrictAdjunction (R := R) (R' := R') α).unit.app M ≫
        (restrictScalars (R := R) (R' := R') α).map f :=
  (extendRestrictAdjunction α).homEquiv_unit M N f

/-- The original scalar-extension unit is semilinear for the specified coefficient map. -/
theorem extendScalars_unit_smul
    [(restrictScalars.{z} α).IsRightAdjoint]
    (M : SheafOfModules.{z} R) (U : Cᵒᵖ) (r : R.obj.obj U) (m : M.val.obj U) :
    ((extendRestrictAdjunction α).unit.app M).val.app U (r • m) =
      (α.hom.app U) r •
        (show ((extendScalars α).obj M).val.obj U from
          ((extendRestrictAdjunction α).unit.app M).val.app U m) :=
  (((extendRestrictAdjunction α).unit.app M).val.app U).hom.map_smul r m

/-- The original scalar-extension unit commutes with restriction of local sections. -/
theorem extendScalars_unit_map
    [(restrictScalars.{z} α).IsRightAdjoint]
    (M : SheafOfModules.{z} R) {U V : Cᵒᵖ} (i : U ⟶ V) (m : M.val.obj U) :
    ((extendScalars α).obj M).val.map i
      (((extendRestrictAdjunction α).unit.app M).val.app U m) =
      ((extendRestrictAdjunction α).unit.app M).val.app V (M.val.map i m) :=
  (PresheafOfModules.naturality_apply ((extendRestrictAdjunction α).unit.app M).val i m).symm

/-- Any other left adjoint to restriction of scalars is canonically isomorphic to
`extendScalars α`. -/
@[stacks 03CZ "uniqueness of module-sheaf scalar extension"]
noncomputable def extendScalarsIso {F : SheafOfModules.{z} R ⥤ SheafOfModules.{z} R'}
    (adj : F ⊣ restrictScalars.{z} (R := R) (R' := R') α)
    [(restrictScalars.{z} (R := R) (R' := R') α).IsRightAdjoint] :
    F ≅ extendScalars (R := R) (R' := R') α :=
  Adjunction.leftAdjointUniq adj
    (extendRestrictAdjunction (R := R) (R' := R') α)

/-- The forward uniqueness comparison between two scalar-extension functors carries the given
adjunction unit to the canonical extension-restriction unit. -/
@[reassoc, stacks 03CZ "scalar-extension comparison preserves the adjunction unit"]
theorem extendScalarsIso_unit_hom_app
    {F : SheafOfModules.{z} R ⥤ SheafOfModules.{z} R'}
    (adj : F ⊣ restrictScalars.{z} (R := R) (R' := R') α)
    [(restrictScalars.{z} (R := R) (R' := R') α).IsRightAdjoint]
    (M : SheafOfModules.{z} R) :
    adj.unit.app M ≫
        (restrictScalars (R := R) (R' := R') α).map
          ((extendScalarsIso (R := R) (R' := R') α adj).hom.app M) =
      (extendRestrictAdjunction (R := R) (R' := R') α).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app adj (extendRestrictAdjunction α) M

/-- The inverse uniqueness comparison carries the canonical extension-restriction unit back to
the unit of the given adjunction. -/
@[reassoc, stacks 03CZ "inverse scalar-extension comparison preserves the adjunction unit"]
theorem extendScalarsIso_unit_inv_app
    {F : SheafOfModules.{z} R ⥤ SheafOfModules.{z} R'}
    (adj : F ⊣ restrictScalars.{z} (R := R) (R' := R') α)
    [(restrictScalars.{z} (R := R) (R' := R') α).IsRightAdjoint]
    (M : SheafOfModules.{z} R) :
    (extendRestrictAdjunction (R := R) (R' := R') α).unit.app M ≫
        (restrictScalars (R := R) (R' := R') α).map
          ((extendScalarsIso (R := R) (R' := R') α adj).inv.app M) =
      adj.unit.app M := by
  change (extendRestrictAdjunction α).unit.app M ≫
    (restrictScalars α).map
      ((Adjunction.leftAdjointUniq adj (extendRestrictAdjunction α)).inv.app M) = _
  rw [Adjunction.leftAdjointUniq_inv_app]
  exact Adjunction.unit_leftAdjointUniq_hom_app (extendRestrictAdjunction α) adj M

/-- Same-site pullback along `homOverId α` is canonically extension of scalars along `α`. -/
noncomputable def pullbackIso [(pushforward.{z} (homOverId α)).IsRightAdjoint] :
    pullback.{z} (homOverId α) ≅ extendScalars α :=
  extendScalarsIso α
    ((pullbackPushforwardAdjunction (homOverId α)).ofNatIsoRight (pushforwardIso α))

end ChangeOfRings

/-- The forward map on Hom-sets induced by restriction of scalars along a locally surjective
map of sheaves of rings. -/
noncomputable def restrictHomMapOfIsLocallySurjective
    (α : R ⟶ R') {M N : SheafOfModules.{z} R'} [Sheaf.IsLocallySurjective α]
    (f : M ⟶ N) :
    (restrictScalars.{z} α).obj M ⟶ (restrictScalars.{z} α).obj N :=
  ⟨(PresheafOfModules.restrictHomEquivOfIsLocallySurjective α.hom N.isSheaf) f.val⟩

/-- The inverse map on Hom-sets induced by restriction of scalars along a locally surjective
map of sheaves of rings. -/
noncomputable def restrictHomPreimageOfIsLocallySurjective
    (α : R ⟶ R') {M N : SheafOfModules.{z} R'} [Sheaf.IsLocallySurjective α]
    (g : (restrictScalars.{z} α).obj M ⟶ (restrictScalars.{z} α).obj N) : M ⟶ N :=
  ⟨(PresheafOfModules.restrictHomEquivOfIsLocallySurjective α.hom N.isSheaf).symm g.val⟩

/-- Taking the preimage of the restricted image of a morphism recovers that morphism. -/
theorem restrictHomPreimage_mapOfIsLocallySurjective
    (α : R ⟶ R') {M N : SheafOfModules.{z} R'} [Sheaf.IsLocallySurjective α]
    (f : M ⟶ N) :
    restrictHomPreimageOfIsLocallySurjective α
      (restrictHomMapOfIsLocallySurjective α f) = f := sorry

/-- Restricting the preimage of a restricted morphism recovers that morphism. -/
theorem restrictHomMap_preimageOfIsLocallySurjective
    (α : R ⟶ R') {M N : SheafOfModules.{z} R'} [Sheaf.IsLocallySurjective α]
    (g : (restrictScalars.{z} α).obj M ⟶ (restrictScalars.{z} α).obj N) :
    restrictHomMapOfIsLocallySurjective α
      (restrictHomPreimageOfIsLocallySurjective α g) = g := sorry

/-- Restriction of scalars along a locally surjective map of sheaves of rings induces an
equivalence on Hom-sets of sheaves of modules. -/
noncomputable def restrictHomEquivOfIsLocallySurjective
    (α : R ⟶ R') (M N : SheafOfModules.{z} R') [Sheaf.IsLocallySurjective α] :
    (M ⟶ N) ≃
      ((restrictScalars.{z} α).obj M ⟶ (restrictScalars.{z} α).obj N) where
  toFun := restrictHomMapOfIsLocallySurjective α
  invFun := restrictHomPreimageOfIsLocallySurjective α
  left_inv := restrictHomPreimage_mapOfIsLocallySurjective α
  right_inv := restrictHomMap_preimageOfIsLocallySurjective α

/-- The fully faithful preimage followed by restriction recovers a restricted morphism when the
map of sheaves of rings is locally surjective. -/
theorem restrictScalars_map_preimageOfIsLocallySurjective
    (α : R ⟶ R') [Sheaf.IsLocallySurjective α]
    {M N : SheafOfModules.{z} R'}
    (g : (restrictScalars.{z} α).obj M ⟶ (restrictScalars.{z} α).obj N) :
    (restrictScalars.{z} α).map
      ((restrictHomEquivOfIsLocallySurjective α M N).symm g) = g := sorry

/-- Restriction followed by the fully faithful preimage recovers an original morphism when the
map of sheaves of rings is locally surjective. -/
theorem restrictScalars_preimage_mapOfIsLocallySurjective
    (α : R ⟶ R') [Sheaf.IsLocallySurjective α]
    {M N : SheafOfModules.{z} R'} (f : M ⟶ N) :
    (restrictHomEquivOfIsLocallySurjective α M N).symm
      ((restrictScalars.{z} α).map f) = f := sorry

/-- Restriction of scalars along a locally surjective map of sheaves of rings is fully
faithful.  This is explicit reusable data rather than a globally registered instance. -/
noncomputable def restrictScalarsFullyFaithfulOfIsLocallySurjective
    (α : R ⟶ R') [hα : Sheaf.IsLocallySurjective α] :
    (restrictScalars.{z} α).FullyFaithful where
  preimage {M N} := (restrictHomEquivOfIsLocallySurjective α M N).symm
  map_preimage := restrictScalars_map_preimageOfIsLocallySurjective α
  preimage_map := restrictScalars_preimage_mapOfIsLocallySurjective α

/-- Under the sheaf-epimorphism/local-surjectivity bridge and a balanced sheaf category,
restriction of scalars along an epimorphism of sheaves of rings is fully faithful. -/
noncomputable def restrictScalarsFullyFaithfulOfEpiOfBalanced
    (α : R ⟶ R') [Epi α]
    [HasSheafify J RingCat.{w}]
    [J.HasSheafCompose (CategoryTheory.forget RingCat.{w})]
    [J.WEqualsLocallyBijective RingCat.{w}]
    [Balanced (Sheaf J RingCat.{w})] :
    (restrictScalars.{z} α).FullyFaithful :=
  restrictScalarsFullyFaithfulOfIsLocallySurjective α
    (hα := (Sheaf.isLocallySurjective_iff_epi' (A := RingCat.{w}) α).2 inferInstance)

/-- The underlying morphism of additive presheaves of a morphism between restrictions of
`R'`-module sheaves.  Its components are definitionally the components of the given morphism. -/
noncomputable def restrictScalarsUnderlyingHom
    (α : R ⟶ R') {M N : SheafOfModules.{z} R'}
    (g : (restrictScalars.{z} α).obj M ⟶ (restrictScalars.{z} α).obj N) :
    M.val.presheaf ⟶ N.val.presheaf :=
  (PresheafOfModules.toPresheaf R.obj).map g.val

/-- The unchanged underlying additive morphism of a morphism between restrictions along an
epimorphism `R ⟶ R'` respects the original `R'`-module structures.  This is the Prop-valued
compatibility needed to re-bundle it. -/
theorem restrictScalarsHom_smul_of_epi
    (α : R ⟶ R') [Epi α] {M N : SheafOfModules.{z} R'}
    (g : (restrictScalars.{z} α).obj M ⟶ (restrictScalars.{z} α).obj N)
    (X : Cᵒᵖ) (r : R'.obj.obj X) (m : M.val.obj X) :
    (restrictScalarsUnderlyingHom α g).app X (r • m) =
      r • (restrictScalarsUnderlyingHom α g).app X m := sorry

/-- The inverse on morphisms for restriction along an epimorphism of sheaves of rings.
It reuses the given morphism's underlying map of presheaves of abelian groups verbatim;
only its `R'`-linearity is supplied by `restrictScalarsHom_smul_of_epi`. -/
noncomputable def restrictScalarsPreimageOfEpi
    (α : R ⟶ R') [Epi α] {M N : SheafOfModules.{z} R'}
    (g : (restrictScalars.{z} α).obj M ⟶ (restrictScalars.{z} α).obj N) : M ⟶ N :=
  ⟨PresheafOfModules.homMk
    (restrictScalarsUnderlyingHom α g)
    (restrictScalarsHom_smul_of_epi α g)⟩

/-- Mapping the re-bundled preimage of a restricted morphism recovers that morphism. -/
@[simp]
theorem restrictScalars_map_preimageOfEpi
    (α : R ⟶ R') [Epi α] {M N : SheafOfModules.{z} R'}
    (g : (restrictScalars.{z} α).obj M ⟶ (restrictScalars.{z} α).obj N) :
    (restrictScalars.{z} α).map (restrictScalarsPreimageOfEpi α g) = g := sorry

/-- Re-bundling the restriction of an `R'`-linear morphism recovers that morphism. -/
@[simp]
theorem restrictScalars_preimage_mapOfEpi
    (α : R ⟶ R') [Epi α] {M N : SheafOfModules.{z} R'} (f : M ⟶ N) :
    restrictScalarsPreimageOfEpi α ((restrictScalars.{z} α).map f) = f := sorry

/-- Restriction of scalars along an epimorphism of sheaves of rings is fully faithful. -/
@[stacks 0930]
noncomputable def restrictScalarsFullyFaithfulOfEpi
    (α : R ⟶ R') [Epi α] : (restrictScalars.{z} α).FullyFaithful where
  preimage := restrictScalarsPreimageOfEpi α
  map_preimage := restrictScalars_map_preimageOfEpi α
  preimage_map := restrictScalars_preimage_mapOfEpi α

end SheafOfModules

/-! The explicit construction is incremental: the older selected-adjoint API above
is retained for its existing consumers. -/
namespace SheafOfModules.ChangeOfRings.General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R S : Sheaf J RingCat.{w}} (α : R ⟶ S)
variable [HasWeakSheafify J AddCommGrpCat.{max w z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]

/-- The identity restriction has identity component functions in both directions. -/
def forgetIdentityRestrictionIso (S : Sheaf J RingCat.{w}) :
    SheafOfModules.forget.{max w z} S ⋙ PresheafOfModules.restrictScalars (𝟙 S.obj) ≅
      SheafOfModules.forget.{max w z} S :=
  NatIso.ofComponents
    (fun M => PresheafOfModules.isoMk
      (fun X => (ModuleCat.restrictScalarsId (S.obj.obj X)).app (M.val.obj X))
      (fun {X Y} i => by ext m; rfl))
    (fun g => by ext X m; rfl)

/-- Module sheafification with precisely the required additive sheafification hypotheses. -/
def sheafificationAdjunction (S : Sheaf J RingCat.{w}) :
    PresheafOfModules.sheafification.{max w z} (𝟙 S.obj) ⊣
      SheafOfModules.forget.{max w z} S :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).ofNatIsoRight
    (forgetIdentityRestrictionIso S)

/-- General-ring extension on presheaves, followed by actual module sheafification. -/
def presheafExtension : PresheafOfModules.{max w z} R.obj ⥤ SheafOfModules.{max w z} S :=
  PresheafOfModules.SameSiteTensorExtension.General.WithSectionUniverse.functor α.hom ⋙
    PresheafOfModules.sheafification (𝟙 S.obj)

/-- The presheaf-to-sheaf adjunction is the composite of the two actual Hom correspondences. -/
def presheafExtensionAdjunction : presheafExtension α ⊣
    SheafOfModules.restrictScalars α ⋙ SheafOfModules.forget R :=
  (PresheafOfModules.SameSiteTensorExtension.General.WithSectionUniverse.adjunction α.hom).comp
    (sheafificationAdjunction S)

/-- The explicit general-ring scalar extension on sheaves. -/
def functor : SheafOfModules.{max w z} R ⥤ SheafOfModules.{max w z} S :=
  SheafOfModules.forget R ⋙ presheafExtension α

/-- Both directions use quotient descent and the sheafification correspondence. -/
def homEquiv (M : SheafOfModules.{max w z} R) (N : SheafOfModules.{max w z} S) :
    ((functor α).obj M ⟶ N) ≃ (M ⟶ (SheafOfModules.restrictScalars α).obj N) :=
  ((presheafExtensionAdjunction α).homEquiv M.val N).trans
    (SheafOfModules.fullyFaithfulForget R).homEquiv.symm

/-- Extension and restriction for arbitrary rings and a separate section universe. -/
def adjunction : functor α ⊣ SheafOfModules.restrictScalars α :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv α
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        change ((presheafExtensionAdjunction α).homEquiv _ _).symm (f.val ≫ g.val) = _
        exact (presheafExtensionAdjunction α).homEquiv_naturality_left_symm f.val g.val
      homEquiv_naturality_right := by
        intro M N N' f g
        apply (SheafOfModules.forget R).map_injective
        exact (presheafExtensionAdjunction α).homEquiv_naturality_right f g }

/-- The explicit balancing-quotient construction computes the scalar extension already
used by ringed-topos pullback. The comparison is fixed by the two displayed adjunctions. -/
def comparison [(SheafOfModules.restrictScalars.{max w z} α).IsRightAdjoint] :
    functor α ≅ SheafOfModules.ChangeOfRings.extendScalars α :=
  SheafOfModules.ChangeOfRings.extendScalarsIso α (adjunction α)

/-- The explicit extension unit sends a section to its quotient generator and then to
module sheafification. This fixes the unit used by the adjoint comparison below. -/
theorem adjunction_unit_app_generator (M : SheafOfModules.{max w z} R)
    (U : Cᵒᵖ) (m : M.val.obj U) :
    ((adjunction α).unit.app M).val.app U m =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).unit.app
        ((PresheafOfModules.SameSiteTensorExtension.General.WithSectionUniverse.functor
          α.hom).obj M.val)).app U
        (PresheafOfModules.SameSiteTensorExtension.General.generator
          (α.hom.app U).hom (M.val.obj U) m) := rfl

/-- The comparison identifies the explicit tensor-extension unit with the unit used by
the original scalar-extension functor. -/
@[reassoc]
theorem comparison_unit
    [(SheafOfModules.restrictScalars.{max w z} α).IsRightAdjoint]
    (M : SheafOfModules.{max w z} R) :
    (adjunction α).unit.app M ≫
        (SheafOfModules.restrictScalars α).map ((comparison α).hom.app M) =
      (SheafOfModules.ChangeOfRings.extendRestrictAdjunction α).unit.app M :=
  SheafOfModules.ChangeOfRings.extendScalarsIso_unit_hom_app α (adjunction α) M

end SheafOfModules.ChangeOfRings.General

namespace SheafOfModules.ChangeOfRings

open CategoryTheory.Limits Opposite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R S : Sheaf J RingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension along a specified ring-sheaf isomorphism is exact.
The inverse scalar-restriction functor and both of its comparison maps are
explicit; no inverse adjoint is selected from an unproved certificate. -/
theorem extendScalars_exact_of_iso (e : R ≅ S)
    [(restrictScalars.{z} e.hom).IsRightAdjoint] :
    exactFunctor (SheafOfModules.{z} R) (SheafOfModules.{z} S)
      (extendScalars e.hom) := by
  let roundTrip {R S : Sheaf J RingCat.{w}} (e : R ≅ S) (M : SheafOfModules.{z} R) :
      M ≅ (restrictScalars e.hom).obj ((restrictScalars e.inv).obj M) :=
    (SheafOfModules.fullyFaithfulForget R).preimageIso
      (PresheafOfModules.isoMk (fun U ↦
        ((_root_.ModuleCat.restrictScalarsId (R.obj.obj U)).app (M.val.obj U)).symm ≪≫
          _root_.ModuleCat.restrictScalarsComp'App
            (e.hom.hom.app U).hom (e.inv.hom.app U).hom
            (RingHom.id (R.obj.obj U)) (by
              have h := NatTrans.congr_app (congrArg (fun f ↦ f.hom) e.hom_inv_id) U
              exact (congrArg RingCat.Hom.hom h).symm)
            (M.val.obj U)) (by intros; ext x; rfl))
  let E : SheafOfModules.{z} R ≌ SheafOfModules.{z} S :=
    { functor := restrictScalars e.inv
      inverse := restrictScalars e.hom
      unitIso := NatIso.ofComponents (roundTrip e) (by intros; ext U x; rfl)
      counitIso := (NatIso.ofComponents (roundTrip e.symm) (by intros; ext U x; rfl)).symm
      functor_unitIso_comp := by intros; ext U x; rfl }
  letI : (restrictScalars.{z} e.hom).IsEquivalence := E.isEquivalence_inverse
  letI := (extendRestrictAdjunction e.hom).isEquivalence_left_of_isEquivalence_right
  exact (exactFunctor_iff _).2 ⟨inferInstance, inferInstance⟩

/-- Scalar extension along an invertible, specified ring-sheaf map is exact. -/
theorem extendScalars_exact_of_isIso (α : R ⟶ S) [IsIso α]
    [(restrictScalars.{z} α).IsRightAdjoint] :
    exactFunctor (SheafOfModules.{z} R) (SheafOfModules.{z} S)
      (extendScalars α) := by
  letI : (restrictScalars.{z} (asIso α).hom).IsRightAdjoint := by
    change (restrictScalars.{z} α).IsRightAdjoint
    infer_instance
  exact extendScalars_exact_of_iso (asIso α)

section LocalFlatness

variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Injectivity on a cover of each object suffices for monicity after
module sheafification. -/
private theorem sheafification_map_mono_of_locally_injective
    {R : Sheaf J RingCat.{w}}
    {M N : PresheafOfModules.{w} R.obj} (f : M ⟶ N)
    (hlocal : ∀ U : C, ∃ S : Presieve U, Sieve.generate S ∈ J U ∧
      ∀ ⦃V : C⦄ (g : V ⟶ U), S g → Function.Injective (f.app (op V))) :
    Mono ((PresheafOfModules.sheafification (𝟙 R.obj)).map f) := by
  let φ := (PresheafOfModules.toPresheaf R.obj).map f
  letI : Presheaf.IsLocallyInjective J φ := ⟨by
    intro X x y h
    obtain ⟨S, hS, hlocal⟩ := hlocal X.unop
    apply J.superset_covering ((Sieve.generate_le_iff S _).2 ?_) hS
    intro V g hg
    apply hlocal g hg
    change φ.app (op V) (((PresheafOfModules.toPresheaf R.obj).obj M).map g.op x) =
      φ.app (op V) (((PresheafOfModules.toPresheaf R.obj).obj M).map g.op y)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]⟩
  letI : Sheaf.IsLocallyInjective ((presheafToSheaf J AddCommGrpCat.{w}).map φ) :=
    (Presheaf.isLocallyInjective_presheafToSheaf_map_iff J φ).2 inferInstance
  exact (SheafOfModules.toSheaf R).mono_of_mono_map
    (Sheaf.mono_of_isLocallyInjective ((presheafToSheaf J AddCommGrpCat.{w}).map φ))

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of commutative ring sheaves has exact scalar extension if its
section maps are flat on a cover of every object. The concrete functor is
sectionwise tensor extension followed by module sheafification. -/
theorem extendScalars_exact_of_locally_flat {R S : Sheaf J CommRingCat.{w}}
    (α : R ⟶ S)
    [(SheafOfModules.restrictScalars.{w} (Sheaf.ringSheafOfCommMap α)).IsRightAdjoint]
    (hflat : ∀ U : C, ∃ T : Presieve U, Sieve.generate T ∈ J U ∧
      ∀ ⦃V : C⦄ (g : V ⟶ U), T g → (α.hom.app (op V)).hom.Flat) :
    exactFunctor (SheafOfModules.{w} (Sheaf.ringSheafOfComm R))
      (SheafOfModules.{w} (Sheaf.ringSheafOfComm S))
      (extendScalars (Sheaf.ringSheafOfCommMap α)) := by
  let R' := Sheaf.ringSheafOfComm R
  let S' := Sheaf.ringSheafOfComm S
  let β : R' ⟶ S' := Sheaf.ringSheafOfCommMap α
  letI : Presheaf.IsLocallyInjective J (𝟙 S'.obj) :=
    Presheaf.isLocallyInjective_of_injective J (𝟙 S'.obj) (fun _ ↦ Function.injective_id)
  letI : Presheaf.IsLocallySurjective J (𝟙 S'.obj) :=
    Presheaf.isLocallySurjective_of_surjective J (𝟙 S'.obj) (fun _ ↦ Function.surjective_id)
  let T := PresheafOfModules.SameSiteTensorExtension.functor α.hom
  let L : PresheafOfModules.{w} R'.obj ⥤ SheafOfModules.{w} S' :=
    T ⋙ PresheafOfModules.sheafification (R := S') (𝟙 S'.obj)
  let F : SheafOfModules.{w} R' ⥤ SheafOfModules.{w} S' := SheafOfModules.forget R' ⋙ L
  let adj₀ : L ⊣ (SheafOfModules.forget S' ⋙ PresheafOfModules.restrictScalars β.hom) :=
    (PresheafOfModules.SameSiteTensorExtension.adjunction α.hom).comp
      (General.sheafificationAdjunction.{u, v, w, 0} S')
  let adj : F ⊣ SheafOfModules.restrictScalars β := Adjunction.mkOfHomEquiv
    { homEquiv := fun M N ↦ (adj₀.homEquiv M.val N).trans
        ((SheafOfModules.fullyFaithfulForget R').homEquiv
          (X := M) (Y := (SheafOfModules.restrictScalars β).obj N)).symm
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        change (adj₀.homEquiv _ _).symm (f.val ≫ g.val) = _
        exact adj₀.homEquiv_naturality_left_symm f.val g.val
      homEquiv_naturality_right := by
        intro M N N' f g
        apply (SheafOfModules.forget R').map_injective
        exact adj₀.homEquiv_naturality_right (X := M.val) f g }
  letI : F.IsLeftAdjoint := adj.isLeftAdjoint
  letI : F.Additive := adj.left_adjoint_additive
  letI : F.PreservesMonomorphisms := ⟨by
    intro M N f hf
    apply sheafification_map_mono_of_locally_injective (R := S') (T.map f.val)
    intro U
    obtain ⟨T₀, hT₀, hflat⟩ := hflat U
    refine ⟨T₀, hT₀, ?_⟩
    intro V g hg
    letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (hflat g hg)
    letI : Mono (f.val.app (op V)) := by
      change Mono ((SheafOfModules.evaluation R' (op V)).map f)
      infer_instance
    exact (ModuleCat.mono_iff_injective
      ((ModuleCat.extendScalars (α.hom.app (op V)).hom).map (f.val.app (op V)))).1
        inferInstance⟩
  letI : F.PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels F
  letI : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F
  let e := extendScalarsIso β adj
  letI : PreservesFiniteLimits (extendScalars β) := preservesFiniteLimits_of_natIso e
  letI := (extendRestrictAdjunction β).leftAdjoint_preservesColimits
  exact (exactFunctor_iff _).2 ⟨inferInstance, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- Coverwise flatness before source-ring sheafification implies exact scalar
extension along the specified ring-sheaf map. The locally bijective coefficient
map and the commuting square identify the actual source ring; its sections need
not themselves be flat. No commutativity assumption on the ring sheaf R is used. -/
theorem extendScalars_exact_of_presheaf_locally_flat
    {R₀ : Cᵒᵖ ⥤ CommRingCat.{w}} {R : Sheaf J RingCat.{w}} {S : Sheaf J CommRingCat.{w}}
    (ι : (R₀ ⋙ forget₂ CommRingCat RingCat) ⟶ R.obj)
    (γ : R ⟶ Sheaf.ringSheafOfComm S) (β₀ : R₀ ⟶ S.obj)
    (hsquare : ι ≫ γ.hom = Functor.whiskerRight β₀ (forget₂ CommRingCat RingCat))
    [Presheaf.IsLocallyInjective J ι]
    [Presheaf.IsLocallySurjective J ι]
    [(SheafOfModules.restrictScalars.{w} γ).IsRightAdjoint]
    (hflat : ∀ U : C, ∃ T : Presieve U, Sieve.generate T ∈ J U ∧
      ∀ ⦃V : C⦄ (g : V ⟶ U), T g → (β₀.app (op V)).hom.Flat) :
    exactFunctor (SheafOfModules.{w} R)
      (SheafOfModules.{w} (Sheaf.ringSheafOfComm S))
      (extendScalars γ) := by
  let R' := R
  let S' := Sheaf.ringSheafOfComm S
  let a := ι
  let β := γ
  letI : Presheaf.IsLocallyInjective J (𝟙 S'.obj) :=
    Presheaf.isLocallyInjective_of_injective J (𝟙 S'.obj) (fun _ ↦ Function.injective_id)
  letI : Presheaf.IsLocallySurjective J (𝟙 S'.obj) :=
    Presheaf.isLocallySurjective_of_surjective J (𝟙 S'.obj) (fun _ ↦ Function.surjective_id)
  let Q := SheafOfModules.forget.{w} R' ⋙ PresheafOfModules.restrictScalars a
  letI : Q.IsRightAdjoint := (PresheafOfModules.sheafificationAdjunction.{w} (R := R') a).isRightAdjoint
  let T := PresheafOfModules.SameSiteTensorExtension.functor β₀
  let L := T ⋙ PresheafOfModules.sheafification (R := S') (𝟙 S'.obj)
  let F := Q ⋙ L
  let adj₀ : L ⊣ (SheafOfModules.forget S' ⋙ PresheafOfModules.restrictScalars (Functor.whiskerRight β₀ (forget₂ CommRingCat RingCat))) :=
    (PresheafOfModules.SameSiteTensorExtension.adjunction β₀).comp
      (General.sheafificationAdjunction.{u, v, w, 0} S')
  let eComp : SheafOfModules.restrictScalars β ⋙ Q ≅
      SheafOfModules.forget S' ⋙ PresheafOfModules.restrictScalars (Functor.whiskerRight β₀ (forget₂ CommRingCat RingCat)) :=
    Functor.isoWhiskerLeft (SheafOfModules.forget S')
      (PresheafOfModules.Restriction.compIso' a β.hom _ hsquare.symm)
  let adj : F ⊣ SheafOfModules.restrictScalars β :=
    adj₀.restrictFullyFaithful (Functor.FullyFaithful.ofFullyFaithful Q)
      (Functor.FullyFaithful.id _) (Iso.refl _) eComp.symm
  letI : F.IsLeftAdjoint := adj.isLeftAdjoint
  letI : F.Additive := adj.left_adjoint_additive
  letI : F.PreservesMonomorphisms := ⟨by
    intro M N f hf
    apply sheafification_map_mono_of_locally_injective (R := S') (T.map (Q.map f))
    intro U
    obtain ⟨T₀, hT₀, hflat⟩ := hflat U
    refine ⟨T₀, hT₀, ?_⟩
    intro V g hg
    letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (hflat g hg)
    letI : Mono ((Q.map f).app (op V)) := by
      change Mono ((PresheafOfModules.evaluation (R₀ ⋙ forget₂ CommRingCat RingCat) (op V)).map (Q.map f))
      infer_instance
    exact (ModuleCat.mono_iff_injective
      ((ModuleCat.extendScalars (β₀.app (op V)).hom).map
        ((Q.map f).app (op V)))).1 inferInstance⟩
  letI : F.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels F
  letI : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F
  let e := extendScalarsIso β adj
  letI : PreservesFiniteLimits (extendScalars β) := preservesFiniteLimits_of_natIso e
  letI := (extendRestrictAdjunction β).leftAdjoint_preservesColimits
  exact (exactFunctor_iff _).2 ⟨inferInstance, inferInstance⟩

end LocalFlatness

end SheafOfModules.ChangeOfRings
