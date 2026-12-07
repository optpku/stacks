module

public import Mathlib.Algebra.Category.Grp.Zero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport.Compactification
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.OpenImmersion

/-!
# Compactification of underived étale lower shriek

For an open immersion into a scheme proper over the base, compact-support
pushforward is canonically isomorphic to extension by zero followed by
pushforward along the proper structure morphism.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

set_option backward.isDefEq.respectTransparency false

variable {X Xbar Y : Scheme.{u}} (j : X ⟶ Xbar) (fbar : Xbar ⟶ Y)
variable [IsOpenImmersion j] [IsProper fbar]
variable [∀ F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [HasWeakSheafify Xbar.smallEtaleTopology AddCommGrpCat.{u}]

/-- The canonical comparison `f_! ⟶ f̄_! ∘ j_!` of underived compact-support
pushforwards along an open immersion `j : X ⟶ X̄` into a proper `Y`-scheme,
obtained by whiskering the extension-by-zero unit and then applying
`etaleLowerShriekOpenImmersion` to `j_!`. -/
def etaleLowerShriekCompactify :
    etaleLowerShriek (j ≫ fbar) ⟶
      abelianExtensionByZero j ⋙ etaleLowerShriek fbar :=
  whiskerRight (abelianExtensionByZero_adjunction j).unit
      (etaleLowerShriek (j ≫ fbar)) ≫
    whiskerLeft (abelianExtensionByZero j)
      (etaleLowerShriekOpenImmersion j fbar)

/-- The compactification comparison at an abelian étale sheaf `F`. -/
def etaleLowerShriekCompactify_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleLowerShriek (j ≫ fbar)).obj F ⟶
      (etaleLowerShriek fbar).obj ((abelianExtensionByZero j).obj F) :=
  (etaleLowerShriekCompactify j fbar).app F

/-- The sheaf-level component of `etaleLowerShriekCompactify` is its
natural-transformation component. -/
theorem etaleLowerShriekCompactify_app_def
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleLowerShriekCompactify_app j fbar F =
      (etaleLowerShriekCompactify j fbar).app F :=
  rfl

/-- The compactification comparison is the whiskered unit followed by
covariance along the open immersion. -/
theorem etaleLowerShriekCompactify_hom :
    etaleLowerShriekCompactify j fbar =
      whiskerRight (abelianExtensionByZero_adjunction j).unit
          (etaleLowerShriek (j ≫ fbar)) ≫
        whiskerLeft (abelianExtensionByZero j)
          (etaleLowerShriekOpenImmersion j fbar) :=
  rfl

/-- On each base object the compactification comparison is the unit followed
by the actual supported extension along the open immersion. -/
theorem etaleLowerShriekCompactify_app_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : compactSupportSections (j ≫ fbar) F V) :
    ((etaleLowerShriekCompactify j fbar).app F).hom.app (op V) σ =
      compactSupportSectionsOpenImmersion j fbar ((abelianExtensionByZero j).obj F) V
        (compactSupportSectionsSheafHom (j ≫ fbar)
          ((abelianExtensionByZero_adjunction j).unit.app F) V σ) := rfl

/-- Restricting a compactification section recovers the original section
transported by the extension-by-zero unit. -/
theorem etaleLowerShriekCompactify_restrict
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : compactSupportSections (j ≫ fbar) F V) :
    ((etaleAbelianPushforwardRestrict j fbar).app ((abelianExtensionByZero j).obj F)).hom.app
        (op V) (((etaleLowerShriekCompactify j fbar).app F).hom.app (op V) σ).val =
      (((abelianExtensionByZero_adjunction j).unit.app F).hom.app
        (op ((smallEtalePullback (j ≫ fbar)).obj V))) σ.val := by
  rw [etaleLowerShriekCompactify_app_apply]
  exact compactSupportSectionsOpenImmersion_restrict j fbar
    ((abelianExtensionByZero j).obj F) V
    (compactSupportSectionsSheafHom (j ≫ fbar)
      ((abelianExtensionByZero_adjunction j).unit.app F) V σ)

/-- Restriction to the open, followed by the inverse of the canonical unit.
No inverse to the compactification comparison is used in this construction. -/
def etaleLowerShriekCompactifyRestriction
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    ((abelianExtensionByZero j).obj F).obj.obj (op ((smallEtalePullback fbar).obj V)) →+
      F.obj.obj (op ((smallEtalePullback (j ≫ fbar)).obj V)) :=
  (((asIso ((abelianExtensionByZero_adjunction j).unit.app F)).inv.hom.app
      (op ((smallEtalePullback (j ≫ fbar)).obj V))).hom).comp
    ((((abelianExtensionByZero j).obj F).obj.map
      ((openImmersionPullback j fbar).app V).op).hom)

/-- The restriction operation is a left inverse on underlying sections. -/
theorem etaleLowerShriekCompactifyRestriction_compactify
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : compactSupportSections (j ≫ fbar) F V) :
    etaleLowerShriekCompactifyRestriction j fbar F V
      (((etaleLowerShriekCompactify j fbar).app F).hom.app (op V) σ).val = σ.val := by
  let e := asIso ((abelianExtensionByZero_adjunction j).unit.app F)
  change (e.inv.hom.app (op ((smallEtalePullback (j ≫ fbar)).obj V)))
    (((etaleAbelianPushforwardRestrict j fbar).app ((abelianExtensionByZero j).obj F)).hom.app
      (op V) (((etaleLowerShriekCompactify j fbar).app F).hom.app (op V) σ).val) = _
  rw [etaleLowerShriekCompactify_restrict]
  exact ConcreteCategory.congr_hom
    (congrArg (fun a : F ⟶ F => a.hom.app
      (op ((smallEtalePullback (j ≫ fbar)).obj V))) e.hom_inv_id) σ.val

/-- Every section of extension by zero on `X̄_V` is supported in `X_V`.
Only zero stalks outside the open are used, not lower-shriek stalk comparison. -/
theorem etaleLowerShriekCompactify_support_subset
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : ((abelianExtensionByZero j).obj F).obj.obj
      (op ((smallEtalePullback fbar).obj V))) :
    (abelianSheafSectionSupport ((abelianExtensionByZero j).obj F)
      ((smallEtalePullback fbar).obj V) σ : Set ((smallEtalePullback fbar).obj V).left) ⊆
      Set.range ((openImmersionPullback j fbar).app V).left := by
  intro x hx
  by_contra hn
  let U := (smallEtalePullback fbar).obj V
  let Ω := AlgebraicClosure (U.left.residueField x)
  let a := (Scheme.SpecToEquivOfField Ω U.left).symm
    ⟨x, CommRingCat.ofHom (algebraMap (U.left.residueField x) Ω)⟩
  let xbar : GeometricPoint U.left := GeometricPoint.of Ω a
  let ybar : GeometricPoint Xbar := GeometricPoint.of Ω (a ≫ U.hom)
  letI := xbar.field
  letI := xbar.isAlgClosed
  have himage : xbar.image = x := by
    change a default = x
    simp [a]
  have hy : ybar.image ∉ j.opensRange := by
    change (a ≫ U.hom) default ∉ (j.opensRange : Set Xbar)
    rw [Scheme.Hom.comp_apply]
    change U.hom xbar.image ∉ _
    rw [himage, Scheme.Hom.coe_opensRange]
    intro h
    have hmono : Mono (𝟙 Y) :=
      ⟨fun g h w => (Category.comp_id g).symm.trans (w.trans (Category.comp_id h))⟩
    have hr := @Scheme.Pullback.range_map V.left X Y V.hom (j ≫ fbar)
      V.left Xbar Y V.hom fbar (𝟙 V.left) j (𝟙 Y)
      ((Category.comp_id V.hom).trans (Category.id_comp V.hom).symm)
      (Category.comp_id (j ≫ fbar)) hmono
    exact hn (hr.ge ⟨⟨pullback.fst V.hom fbar x, rfl⟩, h⟩)
  have hz := abelianExtensionByZero_stalk_isZero_of_not_mem_opensRange j F ybar hy
  haveI : Subsingleton (((geometricStalkPoint U xbar).presheafFiber :
      (Xbar.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u}).obj
      ((abelianExtensionByZero j).obj F).obj) :=
    AddCommGrpCat.subsingleton_of_isZero hz
  exact ((mem_abelianSheafSectionSupport_iff _ _ σ xbar).mp (himage.symm ▸ hx))
    (Subsingleton.elim _ _)

/-- A closed subset contained in the open chart remains proper there. -/
private theorem compactify_isProperOver_preimage_relative
    (V : Y.Etale) (Z : TopologicalSpace.Closeds ((smallEtalePullback fbar).obj V).left)
    (hZ : (Z : Set ((smallEtalePullback fbar).obj V).left) ⊆
      Set.range ((openImmersionPullback j fbar).app V).left) :
    ClosedSubset.IsProperOver (pullback.fst V.hom (j ≫ fbar))
      (Z.preimage ((openImmersionPullback j fbar).app V).left.continuous) := by
  let φ := ((openImmersionPullback j fbar).app V).left
  letI : IsOpenImmersion φ := isOpenImmersion_openImmersionPullback_app j fbar V
  let T := ClosedSubschemeStructure.reduced Z
  haveI : IsIso (pullback.snd φ T.ι) := by
    apply (isIso_iff_isOpenImmersion_and_surjective _).mpr
    refine ⟨inferInstance, ⟨?_⟩⟩
    intro z
    apply (IsOpenImmersion.range_pullbackSnd φ T.ι).ge
    exact hZ ((Scheme.IdealSheafData.range_vanishingIdeal_subschemeι Z).le ⟨z, rfl⟩)
  have he : φ ≫ pullback.fst V.hom fbar = pullback.fst V.hom (j ≫ fbar) := by
    simp [φ, openImmersionPullback]
  have hproj : pullback.fst φ T.ι ≫ pullback.fst V.hom (j ≫ fbar) =
      pullback.snd φ T.ι ≫ T.ι ≫ pullback.fst V.hom fbar := by
    rw [← he, ← Category.assoc, pullback.condition, Category.assoc]
  haveI : IsProper ((T.comap φ).ι ≫ pullback.fst V.hom (j ≫ fbar)) := by
    rw [← T.comapIso_hom_fst φ, Category.assoc, hproj]
    infer_instance
  have h : ∃ T' : ClosedSubschemeStructure (Z.preimage φ.continuous),
      IsProper (T'.ι ≫ pullback.fst V.hom (j ≫ fbar)) := ⟨T.comap φ, inferInstance⟩
  exact ((ClosedSubset.isProperOver_tfae _ _).out 1 0).mp h

/-- The restriction operation has proper support; inverse-unit transport can
only decrease the inverse image of the original support. -/
theorem hasProperSupport_etaleLowerShriekCompactifyRestriction
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : ((abelianExtensionByZero j).obj F).obj.obj
      (op ((smallEtalePullback fbar).obj V))) :
    HasProperSupport (j ≫ fbar) F V
      (etaleLowerShriekCompactifyRestriction j fbar F V σ) := by
  let G := (abelianExtensionByZero j).obj F
  let e := asIso ((abelianExtensionByZero_adjunction j).unit.app F)
  let Z := abelianSheafSectionSupport G ((smallEtalePullback fbar).obj V) σ
  let φ := ((openImmersionPullback j fbar).app V).left
  letI := compactify_isProperOver_preimage_relative j fbar V Z
    (etaleLowerShriekCompactify_support_subset j fbar F V σ)
  apply ClosedSubset.IsProperOver.mono (Z := Z.preimage φ.continuous)
  intro x hx
  have hm := (abelianSheafSectionSupport_map_subset e.inv
    ((smallEtalePullback (j ≫ fbar)).obj V) _) hx
  have hb : x ∈ abelianSheafSectionSupport G
      ((etaleRestriction j).obj ((smallEtalePullback (j ≫ fbar)).obj V))
      (G.obj.map ((openImmersionPullback j fbar).app V).op σ) := hm
  exact abelianSheafSectionSupport_restrict_subset G
    ((openImmersionPullback j fbar).app V) σ hb

/-- A sectionwise inverse, computed by restriction and the inverse unit. -/
def etaleLowerShriekCompactifyInverse
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    compactSupportSections fbar ((abelianExtensionByZero j).obj F) V →+
      compactSupportSections (j ≫ fbar) F V :=
  ((etaleLowerShriekCompactifyRestriction j fbar F V).comp
    (compactSupportSections fbar ((abelianExtensionByZero j).obj F) V).subtype).codRestrict
      (compactSupportSections (j ≫ fbar) F V)
      (fun σ => hasProperSupport_etaleLowerShriekCompactifyRestriction j fbar F V σ.val)

/-- The constructed inverse recovers a section on the open. -/
theorem etaleLowerShriekCompactify_leftInverse
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    Function.LeftInverse (etaleLowerShriekCompactifyInverse j fbar F V)
      (((etaleLowerShriekCompactify j fbar).app F).hom.app (op V)) := by
  intro σ
  exact Subtype.ext (etaleLowerShriekCompactifyRestriction_compactify j fbar F V σ)

/-- Re-extension recovers a section of `j_! F`, since both sections are
supported in the open chart and have the same restriction there. -/
theorem etaleLowerShriekCompactify_rightInverse
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    Function.RightInverse (etaleLowerShriekCompactifyInverse j fbar F V)
      (((etaleLowerShriekCompactify j fbar).app F).hom.app (op V)) := by
  intro σ
  apply Subtype.ext
  let G := (abelianExtensionByZero j).obj F
  let e := asIso ((abelianExtensionByZero_adjunction j).unit.app F)
  letI := isOpenImmersion_openImmersionPullback_app j fbar V
  apply supportedSection_ext_of_isOpenImmersion G ((openImmersionPullback j fbar).app V)
  · exact (mem_abelianSheafSectionsSupportedIn_iff G _ _ _).mpr
      (etaleLowerShriekCompactify_support_subset j fbar F V _)
  · exact (mem_abelianSheafSectionsSupportedIn_iff G _ _ _).mpr
      (etaleLowerShriekCompactify_support_subset j fbar F V _)
  change ((etaleAbelianPushforwardRestrict j fbar).app G).hom.app (op V)
    (((etaleLowerShriekCompactify j fbar).app F).hom.app (op V)
      (etaleLowerShriekCompactifyInverse j fbar F V σ)).val = _
  rw [etaleLowerShriekCompactify_restrict]
  change (e.hom.hom.app (op ((smallEtalePullback (j ≫ fbar)).obj V)))
    ((e.inv.hom.app (op ((smallEtalePullback (j ≫ fbar)).obj V)))
      (G.obj.map ((openImmersionPullback j fbar).app V).op σ.val)) = _
  exact ConcreteCategory.congr_hom
    (congrArg (fun a => a.hom.app (op ((smallEtalePullback (j ≫ fbar)).obj V)))
      e.inv_hom_id) _

/-- The compactification comparison `etaleLowerShriekCompactify` is an
isomorphism. -/
instance etaleLowerShriekCompactify_isIso :
    IsIso (etaleLowerShriekCompactify j fbar) := by
  haveI (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
      IsIso ((etaleLowerShriekCompactify j fbar).app F) := by
    apply (isIso_iff_of_reflects_iso _
      (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u})).mp
    change IsIso ((etaleLowerShriekCompactify j fbar).app F).hom
    haveI (V : Y.Etaleᵒᵖ) :
        IsIso (((etaleLowerShriekCompactify j fbar).app F).hom.app V) := by
      refine ⟨⟨AddCommGrpCat.ofHom (etaleLowerShriekCompactifyInverse j fbar F V.unop),
        ?_, ?_⟩⟩
      · apply ConcreteCategory.hom_ext
        exact etaleLowerShriekCompactify_leftInverse j fbar F V.unop
      · apply ConcreteCategory.hom_ext
        exact etaleLowerShriekCompactify_rightInverse j fbar F V.unop
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Compact-support pushforward along an equal structure morphism `f = j ≫ f̄`
is identified with `f̄_! ∘ j_!` via `etaleLowerShriekCongr`. -/
def etaleLowerShriekCompactifyIso_eq (f : X ⟶ Y)
    [IsSeparated f] [LocallyOfFiniteType f] (hf : j ≫ fbar = f) :
    etaleLowerShriek f ≅
      abelianExtensionByZero j ⋙ etaleLowerShriek fbar :=
  etaleLowerShriekCongr hf.symm ≪≫ asIso (etaleLowerShriekCompactify j fbar)

/-- The forward map of `etaleLowerShriekCompactifyIso_eq` is congruence
followed by the compactification comparison. -/
theorem etaleLowerShriekCompactifyIso_eq_hom (f : X ⟶ Y)
    [IsSeparated f] [LocallyOfFiniteType f] (hf : j ≫ fbar = f) :
    (etaleLowerShriekCompactifyIso_eq j fbar f hf).hom =
      (etaleLowerShriekCongr hf.symm).hom ≫
        etaleLowerShriekCompactify j fbar :=
  rfl


/-- Compact-support pushforward along an open immersion into a proper scheme
is canonically isomorphic to extension by zero followed by compact-support
pushforward along the proper structure morphism. -/
def etaleLowerShriekCompactifyIso :
    etaleLowerShriek (j ≫ fbar) ≅
      abelianExtensionByZero j ⋙ etaleLowerShriek fbar :=
  asIso (etaleLowerShriekCompactify j fbar)

/-- The categorical inverse computes by the constructed section restriction. -/
theorem etaleLowerShriekCompactifyIso_inv_app_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : compactSupportSections fbar ((abelianExtensionByZero j).obj F) V) :
    (((etaleLowerShriekCompactifyIso j fbar).inv.app F).hom.app (op V)) σ =
      etaleLowerShriekCompactifyInverse j fbar F V σ := by
  apply (etaleLowerShriekCompactify_leftInverse j fbar F V).injective
  rw [etaleLowerShriekCompactify_rightInverse j fbar F V σ]
  exact ConcreteCategory.congr_hom
    (congrArg (fun a : (abelianExtensionByZero j ⋙ etaleLowerShriek fbar) ⟶
        (abelianExtensionByZero j ⋙ etaleLowerShriek fbar) => (a.app F).hom.app (op V))
      (etaleLowerShriekCompactifyIso j fbar).inv_hom_id) σ

/-- The constructed section inverse commutes with restriction on the base. -/
theorem etaleLowerShriekCompactifyInverse_naturality
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V W : Y.Etaleᵒᵖ} (g : V ⟶ W) :
    (etaleLowerShriekPresheaf fbar ((abelianExtensionByZero j).obj F)).map g ≫
        AddCommGrpCat.ofHom (etaleLowerShriekCompactifyInverse j fbar F W.unop) =
      AddCommGrpCat.ofHom (etaleLowerShriekCompactifyInverse j fbar F V.unop) ≫
        (etaleLowerShriekPresheaf (j ≫ fbar) F).map g := by
  apply ConcreteCategory.hom_ext
  intro σ
  change etaleLowerShriekCompactifyInverse j fbar F W.unop
      ((etaleLowerShriekPresheaf fbar ((abelianExtensionByZero j).obj F)).map g σ) =
    (etaleLowerShriekPresheaf (j ≫ fbar) F).map g
      (etaleLowerShriekCompactifyInverse j fbar F V.unop σ)
  rw [← etaleLowerShriekCompactifyIso_inv_app_apply,
    ← etaleLowerShriekCompactifyIso_inv_app_apply]
  exact ConcreteCategory.congr_hom
    (((etaleLowerShriekCompactifyIso j fbar).inv.app F).hom.naturality g) σ

/-- The compactification comparison isomorphism at an abelian étale sheaf `F`. -/
def etaleLowerShriekCompactifyIso_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleLowerShriek (j ≫ fbar)).obj F ≅
      (etaleLowerShriek fbar).obj ((abelianExtensionByZero j).obj F) :=
  (etaleLowerShriekCompactifyIso j fbar).app F

/-- The objectwise identification is the component of
`etaleLowerShriekCompactifyIso`. -/
theorem etaleLowerShriekCompactifyIso_app_eq
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleLowerShriekCompactifyIso_app j fbar F =
      (etaleLowerShriekCompactifyIso j fbar).app F :=
  rfl

/-- The forward map of `etaleLowerShriekCompactifyIso` is the compactification
comparison natural transformation. -/
theorem etaleLowerShriekCompactifyIso_hom :
    (etaleLowerShriekCompactifyIso j fbar).hom =
      etaleLowerShriekCompactify j fbar :=
  rfl

/-- Compact-support pushforward along an open immersion into a proper scheme
is canonically isomorphic to extension by zero followed by ordinary
small-étale pushforward along the proper structure morphism. -/
def etaleLowerShriekCompactifyPushforwardIso :
    etaleLowerShriek (j ≫ fbar) ≅
      abelianExtensionByZero j ⋙ etaleAbelianPushforward fbar :=
  etaleLowerShriekCompactifyIso j fbar ≪≫
    isoWhiskerLeft (abelianExtensionByZero j) (etaleLowerShriekIso fbar)

/-- The pushforward form of the compactification comparison at an abelian étale sheaf `F`. -/
def etaleLowerShriekCompactifyPushforwardIso_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleLowerShriek (j ≫ fbar)).obj F ≅
      (etaleAbelianPushforward fbar).obj ((abelianExtensionByZero j).obj F) :=
  (etaleLowerShriekCompactifyPushforwardIso j fbar).app F

/-- The objectwise identification is the component of
`etaleLowerShriekCompactifyPushforwardIso`. -/
theorem etaleLowerShriekCompactifyPushforwardIso_app_eq
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleLowerShriekCompactifyPushforwardIso_app j fbar F =
      (etaleLowerShriekCompactifyPushforwardIso j fbar).app F :=
  rfl

/-- The forward map of `etaleLowerShriekCompactifyPushforwardIso` is the
compactification isomorphism whiskered with `etaleLowerShriekIso`. -/
theorem etaleLowerShriekCompactifyPushforwardIso_hom :
    (etaleLowerShriekCompactifyPushforwardIso j fbar).hom =
      (etaleLowerShriekCompactifyIso j fbar).hom ≫
        whiskerLeft (abelianExtensionByZero j) (etaleLowerShriekIso fbar).hom :=
  rfl


/-- A properly supported section supported in a source open is the extension
of its actual restriction. No properness of the ambient source is assumed. -/
theorem compactSupportSectionsOpenImmersion_exists_of_support_subset
    {A B S : Scheme.{u}} (i : A ⟶ B) (g : B ⟶ S)
    [IsOpenImmersion i] [IsSeparated g] [LocallyOfFiniteType g]
    (G : Sheaf B.smallEtaleTopology AddCommGrpCat.{u}) (V : S.Etale)
    (σ : compactSupportSections g G V)
    (hσ : (abelianSheafSectionSupport G ((smallEtalePullback g).obj V) σ.val :
      Set ((smallEtalePullback g).obj V).left) ⊆
        Set.range ((openImmersionPullback i g).app V).left) :
    ∃ τ, compactSupportSectionsOpenImmersion i g G V τ = σ := by
  let φ := ((openImmersionPullback i g).app V).left
  letI : IsOpenImmersion φ := isOpenImmersion_openImmersionPullback_app i g V
  let Z := abelianSheafSectionSupport G ((smallEtalePullback g).obj V) σ.val
  letI : ClosedSubset.IsProperOver (CategoryTheory.Limits.pullback.fst V.hom g) Z :=
    σ.property
  have he : φ ≫ CategoryTheory.Limits.pullback.fst V.hom g =
      CategoryTheory.Limits.pullback.fst V.hom (i ≫ g) := by
    simp [φ, openImmersionPullback]
  letI := isProperOver_preimage_open_of_support_subset φ
    (CategoryTheory.Limits.pullback.fst V.hom (i ≫ g))
    (CategoryTheory.Limits.pullback.fst V.hom g) he Z hσ
  have hs : HasProperSupport (i ≫ g)
      ((etaleRestrictionSheaf i AddCommGrpCat.{u}).obj G) V
      (G.obj.map ((openImmersionPullback i g).app V).op σ.val) := by
    apply ClosedSubset.IsProperOver.mono (Z := Z.preimage φ.continuous)
    exact abelianSheafSectionSupport_restrict_subset G
      ((openImmersionPullback i g).app V) σ.val
  let τ : compactSupportSections (i ≫ g)
      ((etaleRestrictionSheaf i AddCommGrpCat.{u}).obj G) V :=
    ⟨G.obj.map ((openImmersionPullback i g).app V).op σ.val, hs⟩
  refine ⟨τ, Subtype.ext ?_⟩
  apply supportedSection_ext_of_isOpenImmersion G ((openImmersionPullback i g).app V)
  · rw [mem_abelianSheafSectionsSupportedIn_iff,
      compactSupportSectionsOpenImmersion_support]
    exact Set.image_subset_range _ _
  · exact (mem_abelianSheafSectionsSupportedIn_iff G _ _ _).mpr hσ
  exact compactSupportSectionsOpenImmersion_restrict i g G V τ

end AlgebraicGeometry.Scheme.Etale

end
