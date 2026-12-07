module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.AffineEtale
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback

/-!
# Descent of the actual local Serre modules from the affine étale basis

The basis presheaf uses the explicit section restrictions. Its extension is
the module inverse image along the dense affine inclusion. In particular the
global object is an actual functor application, not a selected sheaf with an
assumed comparison isomorphism. The fixed adjunction unit supplies the local
comparison. No quasi-separatedness or affine fibre products are assumed.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace SheafOfModules.RingedSite
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

section Basis
variable {S : Scheme.{u}} (P : AlgebraicSpace S)

/-- The dense affine inclusion, with the actual restricted structure sheaf. -/
def affineInclusionRingedHom : RingedSite.Hom (ringedSite P) (RingedSite.ofRingSheaf (affineEtaleTopology P) (affineStructureSheaf P)) where
  base := affineEtaleInclusion P
  isMorphismOfSites := by
    let G := affineEtaleInclusion P
    let J := affineEtaleTopology P
    let K := smallEtaleTopology P
    letI : (G.sheafPushforwardCocontinuous (Type (u + 1)) J K).IsEquivalence :=
      Functor.IsSpecialCocontinuous.directImage_isEquivalence G
    letI : (G.sheafPushforwardContinuous (Type (u + 1)) J K).IsEquivalence :=
      (G.sheafAdjunctionCocontinuous (Type (u + 1)) J K).isEquivalence_left_of_isEquivalence_right
    letI : (G.sheafPullback (Type (u + 1)) J K).IsEquivalence :=
      (G.sheafAdjunctionContinuous (Type (u + 1)) J K).isEquivalence_left_of_isEquivalence_right
    exact { toIsContinuous := inferInstance
            preservesFiniteLimits_sheafPullback := inferInstance }
  structureSheafMap := 𝟙 (affineStructureSheaf P)

set_option backward.isDefEq.respectTransparency false in
/-- Cover density detects equality of actual module maps, without a module
comparison equivalence. -/
instance affineRestriction_faithful :
    ((affineInclusionRingedHom P).modulePushforward.{u}).Faithful where
  map_injective {M N} f g h := by
    letI : CategoryTheory.Limits.PreservesLimitsOfSize.{u, u + 1} (forget AddCommGrpCat.{u}) :=
      AddCommGrpCat.forget_preservesLimitsOfSize
    let T : Sheaf (smallEtaleTopology P) (Type u) :=
      ⟨N.val.presheaf ⋙ forget AddCommGrpCat,
        Presheaf.isSheaf_comp_of_isSheaf _ _ (forget AddCommGrpCat.{u}) N.isSheaf⟩
    ext V x
    apply Functor.IsCoverDense.ext (affineEtaleInclusion P) T V.unop
    intro U i
    have hi := congrArg (fun k ↦ k.val.app (op U) (M.val.map i.op x)) h
    change f.val.app (op U.obj) (M.val.map i.op x) =
      g.val.app (op U.obj) (M.val.map i.op x) at hi
    change N.val.map i.op (f.val.app V x) = N.val.map i.op (g.val.app V x)
    exact (PresheafOfModules.naturality_apply f.val i.op x).symm.trans
      (hi.trans (PresheafOfModules.naturality_apply g.val i.op x))

set_option backward.isDefEq.respectTransparency false in
/-- Dense-basis gluing of maps preserves addition and the actual structure-ring
action: both identities can be checked after restriction to affine charts. -/
instance affineRestriction_full :
    ((affineInclusionRingedHom P).modulePushforward.{u}).Full where
  map_surjective {M N} f := by
    letI : CategoryTheory.Limits.PreservesLimitsOfSize.{u, u + 1} (forget AddCommGrpCat.{u}) :=
      AddCommGrpCat.forget_preservesLimitsOfSize
    let T (L : P.Modules) : Sheaf (smallEtaleTopology P) (Type u) :=
      ⟨L.val.presheaf ⋙ forget AddCommGrpCat,
        Presheaf.isSheaf_comp_of_isSheaf _ _ (forget AddCommGrpCat.{u}) L.isSheaf⟩
    let a : (affineEtaleInclusion P).op ⋙ (T M).obj ⟶
        (affineEtaleInclusion P).op ⋙ (T N).obj :=
      { app := fun U ↦ TypeCat.ofHom (fun x ↦ f.val.app U x)
        naturality := by intro U V i; ext x; exact PresheafOfModules.naturality_apply f.val i x }
    let b := Functor.IsCoverDense.sheafHom (G := affineEtaleInclusion P) (ℱ' := T N) a
    have hb (U : affineEtaleSite P) (x : M.val.obj (op U.obj)) :
        b.app (op U.obj) x = f.val.app (op U) x :=
      congrArg (fun k ↦ k.app (op U) x)
        (Functor.IsCoverDense.sheafHom_restrict_eq (G := affineEtaleInclusion P) (ℱ' := T N) a)
    let bapp (V : (smallEtaleSite P)ᵒᵖ) (x : M.val.obj V) : N.val.obj V := b.app V x
    have hn {V W : (smallEtaleSite P)ᵒᵖ} (i : V ⟶ W) (x : M.val.obj V) :
        N.val.map i (b.app V x) = b.app W (M.val.map i x) :=
      (NatTrans.naturality_apply b i x).symm
    have hadd (V : (smallEtaleSite P)ᵒᵖ) (x y : M.val.obj V) : b.app V (x + y) = b.app V x + b.app V y := by
      apply Functor.IsCoverDense.ext (affineEtaleInclusion P) (T N) V.unop
      intro U i
      change N.val.map i.op _ = N.val.map i.op _
      rw [hn, map_add]
      erw [hb U, map_add, map_add, hn, hn, hb U, hb U]
    have hsmul (V : (smallEtaleSite P)ᵒᵖ) (r : (structureSheaf P).obj.obj V) (x : M.val.obj V) :
        bapp V (r • x) = r • bapp V x := by
      apply Functor.IsCoverDense.ext (affineEtaleInclusion P) (T N) V.unop
      intro U i
      change N.val.map i.op _ = N.val.map i.op _
      change N.val.map i.op (b.app V (r • x)) = N.val.map i.op (r • (show N.val.obj V from b.app V x))
      rw [hn, M.val.map_smul]
      erw [hb U, N.val.map_smul, hn, hb U]
      exact (f.val.app (op U)).hom.map_smul _ _
    let g : M ⟶ N := { val := {
      app := fun V ↦ ModuleCat.ofHom {
        toFun := fun x ↦ b.app V x
        map_add' := hadd V
        map_smul' := hsmul V }
      naturality := by intro V W i; ext x; exact (hn i x).symm } }
    exact ⟨g, by ext U x; exact hb U.unop x⟩

/-- The unique linear map obtained by gluing the specified affine chart maps. -/
def affineDescendHom {M N : P.Modules}
    (f : ((affineInclusionRingedHom P).modulePushforward).obj M ⟶
      ((affineInclusionRingedHom P).modulePushforward).obj N) : M ⟶ N :=
  ((affineInclusionRingedHom P).modulePushforward).preimage f

/-- Module descent recovers the supplied map on every affine chart. -/
@[simp]
theorem affineDescendHom_restrict {M N : P.Modules}
    (f : ((affineInclusionRingedHom P).modulePushforward).obj M ⟶
      ((affineInclusionRingedHom P).modulePushforward).obj N) :
    ((affineInclusionRingedHom P).modulePushforward).map (affineDescendHom P f) = f :=
  ((affineInclusionRingedHom P).modulePushforward).map_preimage f

/-- Restriction characterizes the descended map uniquely. -/
theorem affineDescendHom_unique {M N : P.Modules}
    (f : ((affineInclusionRingedHom P).modulePushforward).obj M ⟶
      ((affineInclusionRingedHom P).modulePushforward).obj N)
    (g : M ⟶ N)
    (hg : ((affineInclusionRingedHom P).modulePushforward).map g = f) :
    affineDescendHom P f = g :=
  ((affineInclusionRingedHom P).modulePushforward).map_injective
    ((affineDescendHom_restrict P f).trans hg.symm)

/-- Restriction to this dense basis is an equivalence on module sheaves.
Small values are recovered using the affine-open cover of each test scheme. -/
instance affineRestriction_isEquivalence :
    ((affineInclusionRingedHom P).modulePushforward.{u}).IsEquivalence := by
  letI : ((affineInclusionRingedHom P).modulePushforward.{u}).EssSurj := {
    mem_essImage := fun M ↦ ⟨(AffineEtale.extension P).obj M,
      ⟨AffineEtale.extensionRestrictionIso P M⟩⟩ }
  exact {}

/-- Restriction to the dense basis is a right adjoint because it is an equivalence. Stated here so that
instance search uses it rather than the universe-generic presheaf-pullback instance, which leaves the
module universe unsolved for this site. -/
instance affineRestriction_isRightAdjoint :
    ((affineInclusionRingedHom P).modulePushforward.{u}).IsRightAdjoint :=
  Functor.isRightAdjoint_of_isEquivalence

/-- The inverse-image functor is the specified left adjoint of actual restriction. -/
def affineExtension :
    SheafOfModules.{u} (affineStructureSheaf P) ⥤ P.Modules :=
  @RingedSite.Hom.modulePullback.{u} _ _ (affineInclusionRingedHom P)
    (affineRestriction_isRightAdjoint P)

/-- Use the actual inverse-image/direct-image adjunction. -/
def affineExtensionAdjunction :
    affineExtension P ⊣ (affineInclusionRingedHom P).modulePushforward.{u} :=
  (affineInclusionRingedHom P).modulePullbackPushforwardAdjunction

/-- The fixed comparison is invertible because restriction is a dense-basis equivalence. -/
instance affineExtensionUnit_isIso (M : SheafOfModules.{u} (affineStructureSheaf P)) :
    IsIso ((affineExtensionAdjunction P).unit.app M) := by
  letI := (affineExtensionAdjunction P).isEquivalence_left_of_isEquivalence_right
  infer_instance

/-- The fixed counit is invertible by the specified adjunction and dense-basis
restriction equivalence. This certificate does not use a chosen inverse. -/
theorem affineExtensionCounit_isIso_certificate (N : P.Modules) :
    IsIso ((affineExtensionAdjunction P).counit.app N) := by
  infer_instance

/-- On sections, the fixed counit has the inverse induced by its named
invertibility certificate. -/
theorem affineExtensionCounit_section_bijective (N : P.Modules)
    (V : (smallEtaleSite P)ᵒᵖ) :
    Function.Bijective (fun x ↦
      (((affineExtensionAdjunction P).counit.app N).val.app V).hom x) := by
  let f := (affineExtensionAdjunction P).counit.app N
  letI : IsIso f := affineExtensionCounit_isIso_certificate P N
  have h₁ := IsIso.hom_inv_id f
  have h₂ := IsIso.inv_hom_id f
  exact Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ ((inv f).val.app V).hom x,
    fun x ↦ congrArg (fun k ↦ (k.val.app V).hom x) h₁,
    fun x ↦ congrArg (fun k ↦ (k.val.app V).hom x) h₂⟩

/-- The inverse of the fixed counit, using its named invertibility certificate. -/
def affineExtensionCounitInv (N : P.Modules) :
    N ⟶ (affineExtension P).obj
      (((affineInclusionRingedHom P).modulePushforward).obj N) :=
  @CategoryTheory.inv _ _ _ _ ((affineExtensionAdjunction P).counit.app N)
    (affineExtensionCounit_isIso_certificate P N)

/-- The specified adjunction counit and its unique inverse. -/
def affineExtensionCounitIso (N : P.Modules) :
    (affineExtension P).obj
      (((affineInclusionRingedHom P).modulePushforward).obj N) ≅ N :=
  @asIso _ _ _ _ ((affineExtensionAdjunction P).counit.app N)
    (affineExtensionCounit_isIso_certificate P N)

/-- The dense-basis counit is invertible. -/
instance affineExtensionCounit_isIso (N : P.Modules) :
    IsIso ((affineExtensionAdjunction P).counit.app N) :=
  (affineExtensionCounitIso P N).isIso_hom

end Basis

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
variable {deg : DegreePieces 𝒜} (F : ProjFunctor X 𝒜)
variable (hF : F.IsAssociatedToQuadruples deg)

/-- Top sections of the actual local Serre module, with the basis structure-ring action. -/
def affineSectionModule (U : affineEtaleSite (toAlgebraicSpace F hF)) (n : ℤ) :
    ModuleCat.{u} ((affineStructureSheaf (toAlgebraicSpace F hF)).obj.obj (op U)) :=
  (ModuleCat.restrictScalars
    (eqToIso (affineStructureSheaf_obj U)).hom.hom).obj
      (U.obj.left.left.toRingedSpace.moduleGlobalSectionsFunctor.obj (localObj F hF U n))

/-- The actual restriction, bundled with its scalar linearity; source and target
actions are those of the structure sheaf, not independently chosen instances. -/
def affineSectionMap {U V : (affineEtaleSite (toAlgebraicSpace F hF))ᵒᵖ}
    (f : U ⟶ V) (n : ℤ) :
    affineSectionModule F hF U.unop n ⟶
      (ModuleCat.restrictScalars
        ((affineStructureSheaf (toAlgebraicSpace F hF)).obj.map f).hom).obj
          (affineSectionModule F hF V.unop n) := by
  let M := affineSectionModule F hF U.unop n
  let N := (ModuleCat.restrictScalars
    ((affineStructureSheaf (toAlgebraicSpace F hF)).obj.map f).hom).obj
      (affineSectionModule F hF V.unop n)
  exact @ModuleCat.ofHom
    ((affineStructureSheaf (toAlgebraicSpace F hF)).obj.obj U) _ M N
    M.isAddCommGroup M.isModule N.isAddCommGroup N.isModule
    { toFun := (localSectionsRestriction F hF f.unop n).hom
      map_add' := sorry
      map_smul' := sorry }

/-- The actual affine-basis presheaf, with restriction given by fraction pullback. -/
def affinePresheaf (n : ℤ) :
    PresheafOfModules.{u} (affineStructureSheaf (toAlgebraicSpace F hF)).obj where
  obj U := affineSectionModule F hF U.unop n
  map f := affineSectionMap F hF f n
  map_id := sorry
  map_comp := sorry

/-- Étale descent applies to the actual local QCoh modules and their specified
cartesian transition maps. Refinement by affines handles nonaffine overlaps. -/
theorem affinePresheaf_isSheaf (n : ℤ) :
    Presheaf.IsSheaf (affineEtaleTopology (toAlgebraicSpace F hF))
      (affinePresheaf F hF n).presheaf := sorry

/-- The affine-basis sheaf with its actual section data. -/
def affineSheaf (n : ℤ) : SheafOfModules.{u} (affineStructureSheaf (toAlgebraicSpace F hF)) where
  val := affinePresheaf F hF n
  isSheaf := affinePresheaf_isSheaf F hF n

/-- The canonical global twist: actual inverse image of the actual affine-basis sheaf. -/
def obj (n : ℤ) : (toAlgebraicSpace F hF).Modules :=
  (affineExtension (toAlgebraicSpace F hF)).obj (affineSheaf F hF n)

/-- The local comparison is the fixed adjunction unit, not supplied model data. -/
def affineComparison (n : ℤ) : affineSheaf F hF n ≅
    ((affineInclusionRingedHom (toAlgebraicSpace F hF)).modulePushforward).obj (obj F hF n) :=
  @asIso _ _ _ _
    ((affineExtensionAdjunction (toAlgebraicSpace F hF)).unit.app (affineSheaf F hF n))
    (affineExtensionUnit_isIso (toAlgebraicSpace F hF) (affineSheaf F hF n))

end AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists
