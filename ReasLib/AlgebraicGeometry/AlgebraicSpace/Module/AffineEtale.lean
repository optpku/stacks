module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Atlas
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.AffineCriterion
public import Mathlib.Data.List.TFAE
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Colimits
public import ReasLib.CategoryTheory.Sites.Over.Continuity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Localization
public import Mathlib.CategoryTheory.EssentialImage
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.BaseChange
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AffineStructureSheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-coherent modules on the affine étale site of an algebraic space

This module packages the commutative structure presheaf, affine restriction, and
quasi-coherent comparison functors used to relate module presheaves on
`X_affine,étale` with quasi-coherent modules on an algebraic space `X`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Presheaf Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineEtale

/-- The specified small atlas factors through the full subcategory of affine charts. -/
def atlasInclusion {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Modules.Atlas.Site X ⥤ affineEtaleSite X :=
  AffineAtlas.inclusion (AtlasInput.scheme X) (AtlasInput.map X)

@[simp] theorem atlasInclusion_comp {S : Scheme.{u}} (X : AlgebraicSpace S) :
    atlasInclusion X ⋙ affineEtaleInclusion X = Modules.Atlas.inclusion X := rfl

instance atlasInclusion_full {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (atlasInclusion X).Full where
  map_surjective f := ⟨⟨f.hom⟩, rfl⟩

instance atlasInclusion_faithful {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (atlasInclusion X).Faithful where
  map_injective h := InducedCategory.hom_ext (congrArg (fun f ↦ f.hom) h)

instance atlasInclusion_coverDense {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (atlasInclusion X).IsCoverDense (affineEtaleTopology X) :=
  AffineAtlas.inclusion_coverDense (AtlasInput.scheme X) (AtlasInput.map X)
    (AtlasInput.locallySurjective X)

instance atlasInclusion_dense {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (atlasInclusion X).IsDenseSubsite (Modules.Atlas.topology X) (affineEtaleTopology X) where
  functorPushforward_mem_iff {V} {R} := by
    have reflect (T : Sieve ((atlasInclusion X).obj V)) :
        T ∈ affineEtaleTopology X _ ↔
          T.functorPushforward (affineEtaleInclusion X) ∈ smallEtaleTopology X _ := by
      constructor
      · exact (affineEtaleInclusion_coverPreserving X).cover_preserve
      · intro h
        simpa only [Sieve.functorPullback_functorPushforward_eq] using
          (affineEtaleInclusion X).cover_lift (affineEtaleTopology X) (smallEtaleTopology X) h
    rw [reflect, ← Sieve.functorPushforward_comp]
    exact Functor.IsDenseSubsite.functorPushforward_mem_iff
      (G := Modules.Atlas.inclusion X) (J := Modules.Atlas.topology X)
      (K := smallEtaleTopology X)

instance atlasInclusion_continuous {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (atlasInclusion X).IsContinuous (Modules.Atlas.topology X) (affineEtaleTopology X) :=
  Functor.IsCoverDense.isContinuous _ _ _
    (Functor.IsDenseSubsite.coverPreserving _ _ _)

/-- Restrict the actual affine module sheaf to the specified small atlas. -/
def atlasRestriction {S : Scheme.{u}} (X : AlgebraicSpace S) :
    SheafOfModules.{u} (affineStructureSheaf X) ⥤
      SheafOfModules.{u} (Modules.Atlas.structureSheaf X) :=
  SheafOfModules.pushforward (F := atlasInclusion X) (𝟙 (Modules.Atlas.structureSheaf X))

section AtlasMaps
variable {S : Scheme.{u}} (X : AlgebraicSpace S)

set_option backward.isDefEq.respectTransparency false in
/-- Cover density detects equality of actual module maps, without a module
comparison equivalence. -/
instance atlasRestriction_faithful :
    (atlasRestriction X).Faithful where
  map_injective {M N} f g h := by
    letI : CategoryTheory.Limits.PreservesLimitsOfSize.{u, u + 1} (forget AddCommGrpCat.{u}) :=
      AddCommGrpCat.forget_preservesLimitsOfSize
    let T : Sheaf (affineEtaleTopology X) (Type u) :=
      ⟨N.val.presheaf ⋙ forget AddCommGrpCat,
        Presheaf.isSheaf_comp_of_isSheaf _ _ (forget AddCommGrpCat.{u}) N.isSheaf⟩
    ext V x
    apply Functor.IsCoverDense.ext (atlasInclusion X) T V.unop
    intro U i
    have hi := congrArg (fun k ↦ k.val.app (op U) (M.val.map i.op x)) h
    change f.val.app (op ((atlasInclusion X).obj U)) (M.val.map i.op x) =
      g.val.app (op ((atlasInclusion X).obj U)) (M.val.map i.op x) at hi
    change N.val.map i.op (f.val.app V x) = N.val.map i.op (g.val.app V x)
    exact (PresheafOfModules.naturality_apply f.val i.op x).symm.trans
      (hi.trans (PresheafOfModules.naturality_apply g.val i.op x))

set_option backward.isDefEq.respectTransparency false in
/-- Dense-basis gluing of maps preserves addition and the actual structure-ring
action: both identities can be checked after restriction to affine charts. -/
instance atlasRestriction_full :
    (atlasRestriction X).Full where
  map_surjective {M N} f := by
    letI : CategoryTheory.Limits.PreservesLimitsOfSize.{u, u + 1} (forget AddCommGrpCat.{u}) :=
      AddCommGrpCat.forget_preservesLimitsOfSize
    let T (L : SheafOfModules.{u} (affineStructureSheaf X)) : Sheaf (affineEtaleTopology X) (Type u) :=
      ⟨L.val.presheaf ⋙ forget AddCommGrpCat,
        Presheaf.isSheaf_comp_of_isSheaf _ _ (forget AddCommGrpCat.{u}) L.isSheaf⟩
    let a : (atlasInclusion X).op ⋙ (T M).obj ⟶
        (atlasInclusion X).op ⋙ (T N).obj :=
      { app := fun U ↦ TypeCat.ofHom (fun x ↦ f.val.app U x)
        naturality := by intro U V i; ext x; exact PresheafOfModules.naturality_apply f.val i x }
    let b := Functor.IsCoverDense.sheafHom (G := atlasInclusion X) (ℱ' := T N) a
    have hb (U : Modules.Atlas.Site X) (x : M.val.obj (op ((atlasInclusion X).obj U))) :
        b.app (op ((atlasInclusion X).obj U)) x = f.val.app (op U) x :=
      congrArg (fun k ↦ k.app (op U) x)
        (Functor.IsCoverDense.sheafHom_restrict_eq (G := atlasInclusion X) (ℱ' := T N) a)
    let bapp (V : (affineEtaleSite X)ᵒᵖ) (x : M.val.obj V) : N.val.obj V := b.app V x
    have hn {V W : (affineEtaleSite X)ᵒᵖ} (i : V ⟶ W) (x : M.val.obj V) :
        N.val.map i (b.app V x) = b.app W (M.val.map i x) :=
      (NatTrans.naturality_apply b i x).symm
    have hadd (V : (affineEtaleSite X)ᵒᵖ) (x y : M.val.obj V) : b.app V (x + y) = b.app V x + b.app V y := by
      apply Functor.IsCoverDense.ext (atlasInclusion X) (T N) V.unop
      intro U i
      change N.val.map i.op _ = N.val.map i.op _
      rw [hn, map_add]
      erw [hb U, map_add, map_add, hn, hn, hb U, hb U]
    have hsmul (V : (affineEtaleSite X)ᵒᵖ) (r : (affineStructureSheaf X).obj.obj V) (x : M.val.obj V) :
        bapp V (r • x) = r • bapp V x := by
      apply Functor.IsCoverDense.ext (atlasInclusion X) (T N) V.unop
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

end AtlasMaps

/-- Extend using the actual small atlas construction, without selecting an object
from an essential-surjectivity assertion. -/
def extension {S : Scheme.{u}} (X : AlgebraicSpace S) :
    SheafOfModules.{u} (affineStructureSheaf X) ⥤ Modules X :=
  atlasRestriction X ⋙ Modules.Atlas.extension X

/-- The canonical structure-ring map used to restrict module sheaves from
`X_étale` to `X_affine,étale`. Its underlying presheaf map is the identity. -/
def restrictionStructureMap {S : Scheme.{u}} (X : AlgebraicSpace S) :
    affineStructureSheaf X ⟶
      ((affineEtaleInclusion X).sheafPushforwardContinuous RingCat.{u}
        (affineEtaleTopology X) (smallEtaleTopology X)).obj (structureSheaf X) :=
  𝟙 _

/-- The affine restriction structure map is the identity on the restricted
structure sheaf. -/
theorem restrictionStructureMap_def {S : Scheme.{u}} (X : AlgebraicSpace S) :
    restrictionStructureMap X = 𝟙 _ :=
  by rfl

/-- Restriction of module sheaves from the small étale site of `X` to its affine
étale subsite. -/
def restriction {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Modules X ⥤ SheafOfModules (affineStructureSheaf X) :=
  SheafOfModules.pushforward (restrictionStructureMap X)

/-- The actual affine extension recovers the supplied object: its comparison
is the unique lift of the specified atlas counit. -/
def extensionRestrictionIso {S : Scheme.{u}} (X : AlgebraicSpace S)
    (M : SheafOfModules.{u} (affineStructureSheaf X)) :
    (restriction X).obj ((extension X).obj M) ≅ M :=
  (atlasRestriction X).preimageIso
    ((Modules.Atlas.equivalence X).counitIso.app ((atlasRestriction X).obj M))

/-- The object comparison restricts to the fixed atlas counit. -/
@[simp]
theorem extensionRestrictionIso_atlas {S : Scheme.{u}} (X : AlgebraicSpace S)
    (M : SheafOfModules.{u} (affineStructureSheaf X)) :
    (atlasRestriction X).map (extensionRestrictionIso X M).hom =
      ((Modules.Atlas.equivalence X).counitIso.app ((atlasRestriction X).obj M)).hom :=
  (atlasRestriction X).map_preimage _

/-- The underlying module presheaf of affine restriction is the canonical
pushforward along the identity structure map. -/
theorem restriction_obj_val {S : Scheme.{u}} {X : AlgebraicSpace S}
    (M : Modules X) :
    ((restriction X).obj M).val =
      (PresheafOfModules.pushforward (restrictionStructureMap X).hom).obj M.val :=
  by rfl

section BasisModules

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Restriction to affine charts and then to the specified atlas is the original atlas restriction. -/
def restrictionCompAtlasIso : restriction X ⋙ atlasRestriction X ≅ Modules.Atlas.restriction X :=
  Iso.refl _

/-- The actual affine restriction detects module morphisms on the small atlas. -/
instance restriction_faithful : (restriction X).Faithful := by
  letI : (Modules.Atlas.restriction X).Faithful :=
    (Modules.Atlas.equivalence X).fullyFaithfulFunctor.faithful
  exact Functor.Faithful.of_comp_iso (restrictionCompAtlasIso X)

/-- Every morphism on the affine basis lifts uniquely through the specified atlas restriction. -/
instance restriction_full : (restriction X).Full := by
  letI : (Modules.Atlas.restriction X).Full :=
    (Modules.Atlas.equivalence X).fullyFaithfulFunctor.full
  exact Functor.Full.of_comp_faithful_iso (restrictionCompAtlasIso X)

/-- The actual affine extension supplies a preimage, with the specified atlas-counit comparison. -/
instance restriction_essSurj : (restriction X).EssSurj where
  mem_essImage M := ⟨(extension X).obj M, ⟨extensionRestrictionIso X M⟩⟩

/-- Affine restriction is an equivalence of the full module categories; no quasi-coherence certificate is needed. -/
instance restriction_isEquivalence : (restriction X).IsEquivalence where

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The specified atlas counit lifts naturally to the affine basis. -/
def extensionRestrictionNatIso : extension X ⋙ restriction X ≅ 𝟭 _ :=
  NatIso.ofComponents (extensionRestrictionIso X) (by
    intro M N f
    apply (atlasRestriction X).map_injective
    simp only [Functor.map_comp]
    have hmap : (atlasRestriction X).map ((extension X ⋙ restriction X).map f) =
        (Modules.Atlas.equivalence X).functor.map
          ((Modules.Atlas.equivalence X).inverse.map ((atlasRestriction X).map f)) := by
      rfl
    exact (congrArg₂ (fun a b ↦ a ≫ b) hmap (extensionRestrictionIso_atlas X N)).trans
      (((Modules.Atlas.equivalence X).counitIso.hom.naturality ((atlasRestriction X).map f)).trans
        (congrArg (fun a ↦ a ≫ (atlasRestriction X).map f)
          (extensionRestrictionIso_atlas X M).symm)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The unique lift of the inverse atlas-counit component, for the actual extension functor. -/
def moduleUnitIso : 𝟭 (Modules X) ≅ restriction X ⋙ extension X :=
  ((Functor.whiskeringRight _ _ _).obj (restriction X)).preimageIso
    (Functor.isoWhiskerLeft (restriction X) (extensionRestrictionNatIso X).symm)

/-- The affine-basis module equivalence with the existing extension as its specified inverse. Its data and certificates do not use the admitted quasi-coherent equivalence. -/
def moduleEquivalence : Modules X ≌ SheafOfModules.{u} (affineStructureSheaf X) :=
  CategoryTheory.Equivalence.mk (restriction X) (extension X) (moduleUnitIso X) (extensionRestrictionNatIso X)

/-- Left exact additive sheafification on the affine site, obtained from the existing small dense atlas constructor. -/
theorem hasSheafify_addCommGrp : HasSheafify (affineEtaleTopology X) AddCommGrpCat.{u} := by
  let U := AtlasInput.scheme X
  let a := AtlasInput.map X
  letI : AlgebraicSpace.Etale a := AtlasInput.etale X
  let G := AffineAtlas.inclusion U a
  letI : G.IsCoverDense (affineEtaleTopology X) :=
    AffineAtlas.inclusion_coverDense U a (AtlasInput.locallySurjective X)
  exact (CategoryTheory.additiveSheafification_of_small_coverDense G (affineEtaleTopology X)).1

/-- Transport a supplied global presentation through the actual module extension. The presentation is an input, not selected from a deferred existence statement. -/
def extensionPresentation (M : SheafOfModules.{u} (affineStructureSheaf X))
    (P : M.Presentation) : ((extension X).obj M).Presentation := by
  letI : HasSheafify (affineEtaleTopology X) AddCommGrpCat.{u} := hasSheafify_addCommGrp X
  letI : (extension X).IsLeftAdjoint := (moduleEquivalence X).symm.toAdjunction.isLeftAdjoint
  let η : SheafOfModules.unit (structureSheaf X) ≅
      (extension X).obj (SheafOfModules.unit (affineStructureSheaf X)) :=
    (moduleUnitIso X).app (SheafOfModules.unit (structureSheaf X))
  exact P.map (extension X) η

/-- A supplied global presentation yields quasi-coherence after extension whenever the source site has binary products. -/
theorem extension_isQuasicoherent_of_presentation [CategoryTheory.Limits.HasBinaryProducts (smallEtaleSite X)] (M : SheafOfModules.{u} (affineStructureSheaf X))
    (P : M.Presentation) : ((extension X).obj M).IsQuasicoherent := by
  letI : HasSheafify (affineEtaleTopology X) AddCommGrpCat.{u} := hasSheafify_addCommGrp X
  exact (extensionPresentation X M P).isQuasicoherent


end BasisModules


section FreeSections

universe v w

variable {C : Type v} [Category.{w} C]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a free section acts on every coefficient by the structure-ring map. -/
theorem freeConst_map_coeff (R : Cᵒᵖ ⥤ RingCat.{u}) (I : Type u)
    {U V : Cᵒᵖ} (f : U ⟶ V) (m : I →₀ R.obj U) (j : I) :
    (show I →₀ R.obj V from
      (PresheafOfModules.freeObj (R := R) ((Functor.const Cᵒᵖ).obj I)).map f m) j =
      (R.map f).hom (m j) := by
  classical
  let P := PresheafOfModules.freeObj (R := R) ((Functor.const Cᵒᵖ).obj I)
  let L : (I →₀ R.obj U) →+ (I →₀ R.obj V) := (P.map f).hom.toAddMonoidHom
  change L m j = (R.map f).hom (m j)
  induction m using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply]
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply, map_add, hx, hy]
  | single i r =>
    change (show I →₀ R.obj V from (P.map f).hom (Finsupp.single i r)) j = _
    rw [← Finsupp.smul_single_one i r, map_smul]
    have hmk : (P.map f).hom (Finsupp.single i 1) =
        (Finsupp.single i 1 : I →₀ R.obj V) :=
      ModuleCat.freeDesc_apply _ i
    change ((R.map f).hom r • (show I →₀ R.obj V from (P.map f).hom (Finsupp.single i 1))) j = _
    rw [hmk]
    by_cases h : i = j <;> simp [h]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On a site with finite covering refinements, the pointwise free module on any constant index type is already a sheaf. A finite cover bounds the union of the local supports. -/
theorem freeConst_isSheaf
    (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u}) (I : Type u)
    [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
    (hfin : ∀ (U : C) (T : Sieve U), T ∈ J U →
      ∃ (n : ℕ) (V : Fin n → C) (f : ∀ i, V i ⟶ U),
        Sieve.generate (Presieve.ofArrows V f) ∈ J U ∧ ∀ i, T (f i)) :
    Presheaf.IsSheaf J
      (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).presheaf := by
  classical
  let P := (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).presheaf
  let Q := R.obj ⋙ forget RingCat.{u}
  have hQ : Presieve.IsSheaf J Q := by
    apply (isSheaf_iff_isSheaf_of_type J Q).mp
    let A := ((sheafCompose J (forget₂ RingCat.{u} AddCommGrpCat.{u})).obj R)
    letI : CategoryTheory.Limits.PreservesLimitsOfSize.{w, max w v}
        (forget AddCommGrpCat.{u}) := AddCommGrpCat.forget_preservesLimitsOfSize
    change Presheaf.IsSheaf J (A.obj ⋙ forget AddCommGrpCat.{u})
    exact Presheaf.isSheaf_comp_of_isSheaf J A.obj (forget AddCommGrpCat.{u}) A.property
  change Presheaf.IsSheaf J P
  apply addGrp_isSheaf_of_elements
  intro U T hT s hs
  let coeff (j : I) : T.arrows.FamilyOfElements Q := fun W f hf ↦ (show I →₀ R.obj.obj (op W) from s f hf) j
  have hc (j : I) : (coeff j).Compatible := by
    intro V W Z g k f l hf hl e
    have hh := congrArg (fun z : I →₀ R.obj.obj (op Z) ↦ z j) (hs g k hf hl e)
    change (show I →₀ R.obj.obj (op Z) from
        (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).map g.op (s f hf)) j =
      (show I →₀ R.obj.obj (op Z) from
        (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).map k.op (s l hl)) j at hh
    change (R.obj.map g.op).hom ((show I →₀ R.obj.obj (op V) from s f hf) j) =
      (R.obj.map k.op).hom ((show I →₀ R.obj.obj (op W) from s l hl) j)
    simpa only [freeConst_map_coeff] using hh
  let a (j : I) : R.obj.obj (op U) := (hQ T hT).amalgamate (coeff j) (hc j)
  have ha (j : I) {V : C} (f : V ⟶ U) (hf : T f) :
      (R.obj.map f.op).hom (a j) = (show I →₀ R.obj.obj (op V) from s f hf) j := (hQ T hT).valid_glue (hc j) f hf
  obtain ⟨n, V, f, hcover, hf⟩ := hfin U T hT
  let S : Finset I := Finset.univ.biUnion (fun i : Fin n ↦ (show I →₀ R.obj.obj (op (V i)) from s (f i) (hf i)).support)
  have hfiniteSheaf : Presieve.IsSheafFor Q (Presieve.ofArrows V f) :=
    (Presieve.isSheafFor_iff_generate _).mpr (hQ _ hcover)
  have hzero (j : I) (hj : j ∉ S) : a j = 0 := by
    apply hfiniteSheaf.isSeparatedFor.ext
    intro W g hg
    cases hg with
    | mk i =>
      change (R.obj.map (f i).op).hom (a j) = (R.obj.map (f i).op).hom 0
      rw [ha j (f i) (hf i), map_zero]
      apply Finsupp.notMem_support_iff.mp
      intro hmem
      exact hj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hmem⟩)
  let z : I →₀ R.obj.obj (op U) := Finsupp.onFinset S a
    (fun j hj ↦ by by_contra h; exact hj (hzero j h))
  refine ⟨z, ?_, ?_⟩
  · intro V g hg
    apply Finsupp.ext
    intro j
    change (show I →₀ R.obj.obj (op V) from
      (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).map g.op z) j =
        (show I →₀ R.obj.obj (op V) from s g hg) j
    rw [freeConst_map_coeff]
    exact ha j g hg
  · intro y hy
    apply Finsupp.ext
    intro j
    apply (hQ T hT).isSeparatedFor.ext
    intro V g hg
    change (R.obj.map g.op).hom ((show I →₀ R.obj.obj (op U) from y) j) = (R.obj.map g.op).hom (z j)
    have hh := congrArg (fun v : I →₀ R.obj.obj (op V) ↦ v j) (hy g hg)
    change (show I →₀ R.obj.obj (op V) from
      (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).map g.op y) j =
        (show I →₀ R.obj.obj (op V) from s g hg) j at hh
    rw [freeConst_map_coeff] at hh
    exact hh.trans (ha j g hg).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every covering sieve of an affine chart contains a finite covering family of affine charts. -/
theorem affineCover_finite_refinement {S : AlgebraicGeometry.Scheme.{u}}
    {X : AlgebraicGeometry.AlgebraicSpace S} (U : affineEtaleSite X)
    (T : Sieve U) (hT : T ∈ affineEtaleTopology X U) :
    ∃ (n : ℕ) (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U),
      Sieve.generate (Presieve.ofArrows V f) ∈ affineEtaleTopology X U ∧ ∀ i, T (f i) := by
  classical
  let G := affineEtaleInclusion X
  have hp : T.functorPushforward G ∈ smallEtaleTopology X (G.obj U) :=
    (affineEtaleInclusion_coverPreserving X).cover_preserve hT
  let A := Σ V : affineEtaleSite X, {f : V ⟶ U // AlgebraicGeometry.Etale f.hom.left.left ∧ T f}
  let W (i : A) := i.1
  let g (i : A) : W i ⟶ U := i.2.1
  have he (i : A) : AlgebraicGeometry.Etale (g i).hom.left.left := i.2.property.1
  have hits (x : U.obj.left.left) : ∃ i : A, x ∈ Set.range (g i).hom.left.left := by
    obtain ⟨V, f, hf, hTf, y, hy⟩ := affineEtaleInclusion_covering_point hp U (𝟙 _) x
    have hfT : (T.functorPushforward G).functorPullback G f := by
      change (T.functorPushforward G) f.hom
      simpa only [Category.comp_id] using hTf
    rw [Sieve.functorPullback_functorPushforward_eq] at hfT
    exact ⟨⟨V, f, hf, hfT⟩, y, hy⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i : A ↦ Set.range (g i).hom.left.left)
    (fun i ↦ by
      letI := he i
      exact (AlgebraicGeometry.Scheme.Hom.isOpenMap (g i).hom.left.left).isOpen_range)
    (by intro x _; simpa only [Set.mem_iUnion] using hits x)
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin s
  let e : Fin n ≃ s := e₀.symm
  let V : Fin n → affineEtaleSite X := fun i ↦ W (e i).val
  let f : ∀ i, V i ⟶ U := fun i ↦ g (e i).val
  refine ⟨n, V, f, ?_, fun i ↦ (e i).val.2.property.2⟩
  apply affineEtaleSite.finiteFamily_mem_topology V f (fun i ↦ he (e i).val)
  intro x
  have hx := hs (Set.mem_univ x)
  simp only [Set.mem_iUnion, Set.mem_range] at hx
  obtain ⟨i, hi, y, hy⟩ := hx
  refine ⟨e.symm ⟨i, hi⟩, ?_⟩
  change x ∈ Set.range (g (e (e.symm ⟨i, hi⟩)).val).hom.left.left
  rw [Equiv.apply_symm_apply]
  exact ⟨y, hy⟩

/-- Arbitrary-rank pointwise free modules are sheaves on the affine étale site. -/
theorem affineFreeConst_isSheaf {S : AlgebraicGeometry.Scheme.{u}}
    (X : AlgebraicGeometry.AlgebraicSpace S) (I : Type u) :
    Presheaf.IsSheaf (affineEtaleTopology X)
      (PresheafOfModules.freeObj (R := (affineStructureSheaf X).obj)
        ((Functor.const (affineEtaleSite X)ᵒᵖ).obj I)).presheaf :=
  freeConst_isSheaf (affineEtaleTopology X) (affineStructureSheaf X) I
    (affineCover_finite_refinement)


/-! Compatibility names for the general presheaf base-change API. -/
export PresheafOfModules.BaseChange
  (freeConst
    freeConstBaseChangeInv
    freeConstBaseChangeInv_basis
    freeConstBaseChangeInv_restriction
    freeConstBaseChange_hom_inv_id
    freeConstBaseChange_inv_hom_id
    freeConstBaseChangeIso
    freeConstBaseChangeInv_smul_restriction
    freeConstBaseChangeInv_naturality
    presentedBaseChangeInv_relation
    presentedBaseChangeInv
    presentedBaseChangeInv_fac
    presentedBaseChange_inv_hom_id
    presentedBaseChange_hom_inv_id
    presentedBaseChangeInv_generator
    presentedBaseChangeInv_smul_restriction
    presentedBaseChangeIso
    freeConstBaseChange_hom_inv_id_assoc
    freeConstBaseChange_inv_hom_id_assoc
    freeConstBaseChangeInv_naturality_assoc
    presentedBaseChangeInv_fac_assoc
    presentedBaseChange_inv_hom_id_assoc
    presentedBaseChange_hom_inv_id_assoc
    presentationEvaluation_preservesZeroMorphisms
    presentationEvaluation_preservesParallelPairs)

end FreeSections

/-- The pointwise free affine module, bundled with its proved sheaf condition. -/
def affineFreeSheaf {S : Scheme.{u}} (X : AlgebraicSpace S) (I : Type u) :
    SheafOfModules.{u} (affineStructureSheaf X) :=
  ⟨freeConst (commStructurePresheaf X) I, affineFreeConst_isSheaf X I⟩


section NativeFreeSections

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

local instance affineFree_hasSheafify : HasSheafify (affineEtaleTopology X) AddCommGrpCat.{u} := hasSheafify_addCommGrp X
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The standard basis as a compatible family of sections of the pointwise free sheaf. -/
def affineFreeBasisSection (I : Type u) (i : I) : (affineFreeSheaf X I).sections :=
  PresheafOfModules.sectionsMk (fun _ ↦ Finsupp.single i 1) (by
    intro V W f
    change (show I →₀ (affineStructureSheaf X).obj.obj W from
      (affineFreeSheaf X I).val.map f (Finsupp.single i 1)) = Finsupp.single i 1
    apply Finsupp.ext
    intro j
    apply (freeConst_map_coeff (affineStructureSheaf X).obj I f (Finsupp.single i 1) j).trans
    classical
    by_cases h : i = j <;> simp [Finsupp.single_apply, h])

/-- The map from the native affine free sheaf specified by the standard basis sections. -/
def affineFreeToPointwise (I : Type u) :
    SheafOfModules.free (R := affineStructureSheaf X) I ⟶ affineFreeSheaf X I :=
  (SheafOfModules.freeHomEquiv _).symm (affineFreeBasisSection X I)

/-- The inverse map, defined pointwise by the free-module universal property. -/
def affineFreeFromPointwise (I : Type u) :
    affineFreeSheaf X I ⟶ SheafOfModules.free (R := affineStructureSheaf X) I :=
  ⟨PresheafOfModules.freeObjDesc {
    app := fun V ↦ ↾fun i ↦ (SheafOfModules.freeSection (R := affineStructureSheaf X) i).val V
    naturality := by
      intro V W f
      ext i
      exact (PresheafOfModules.sections_property (SheafOfModules.freeSection i) f).symm }⟩

/-- The native affine free sheaf is the pointwise free sheaf: both inverse laws are proved on generators. -/
def affineFreePointwiseIso (I : Type u) :
    SheafOfModules.free (R := affineStructureSheaf X) I ≅ affineFreeSheaf X I where
  hom := affineFreeToPointwise X I
  inv := affineFreeFromPointwise X I
  hom_inv_id := by
    apply (SheafOfModules.freeHomEquiv _).injective
    funext i
    rw [SheafOfModules.freeHomEquiv_comp_apply]
    change SheafOfModules.sectionsMap (affineFreeFromPointwise X I)
      ((SheafOfModules.freeHomEquiv _) ((SheafOfModules.freeHomEquiv _).symm (affineFreeBasisSection X I)) i) = _
    rw [Equiv.apply_symm_apply]
    apply PresheafOfModules.sections_ext
    intro V
    change ModuleCat.freeDesc _ (ModuleCat.freeMk i) = _
    simp
  inv_hom_id := by
    apply (SheafOfModules.forget _).map_injective
    ext1 V
    apply ModuleCat.free_hom_ext
    intro i
    change (affineFreeToPointwise X I).val.app V
      (ModuleCat.freeDesc _ (ModuleCat.freeMk i)) = ModuleCat.freeMk i
    erw [ModuleCat.freeDesc_apply]
    exact congrArg (fun t ↦ t.val V)
      (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection (affineFreeBasisSection X I) i)

/-- Restriction of the native small étale free sheaf, identified with the pointwise free sheaf. Preservation of coproducts comes from the full module equivalence, not quasi-coherence. -/
def nativeFreeRestrictionIso (I : Type u) :
    (restriction X).obj (SheafOfModules.free (R := structureSheaf X) I) ≅
      affineFreeSheaf X I := by
  letI : (restriction X).IsLeftAdjoint := (moduleEquivalence X).toAdjunction.isLeftAdjoint
  exact (SheafOfModules.mapFreeIso (restriction X) I (Iso.refl _)).symm ≪≫ affineFreePointwiseIso X I

/-- Canonical coordinates of native free-sheaf sections on a specified affine chart. The rank is arbitrary, including the empty type. -/
def nativeFreeSectionsEquiv (I : Type u) (V : affineEtaleSite X) :
    (SheafOfModules.free (R := structureSheaf X) I).val.obj
        (op ((affineEtaleInclusion X).obj V)) ≃ₗ[Γ(V.obj.left.left, ⊤)]
      (I →₀ Γ(V.obj.left.left, ⊤)) :=
  ((SheafOfModules.evaluation (affineStructureSheaf X) (op V)).mapIso
    (nativeFreeRestrictionIso X I)).toLinearEquiv

/-- The actual native standard basis section has its usual finitely supported coordinates. -/
theorem nativeFreeSectionsEquiv_basis (I : Type u) (V : affineEtaleSite X) (i : I) :
    nativeFreeSectionsEquiv X I V ((SheafOfModules.freeSection (R := structureSheaf X) i).val
      (op ((affineEtaleInclusion X).obj V))) = Finsupp.single i 1 := by
  letI : (restriction X).IsLeftAdjoint := (moduleEquivalence X).toAdjunction.isLeftAdjoint
  have h := SheafOfModules.map_ιFree_mapFreeIso_inv (restriction X) I (Iso.refl _) i
  have hh := congrArg (fun k ↦ k.val.app (op V) (1 : Γ(V.obj.left.left, ⊤))) h
  change (affineFreePointwiseIso X I).hom.val.app (op V)
    (((SheafOfModules.mapFreeIso (restriction X) I (Iso.refl _)).inv.val.app (op V))
      ((SheafOfModules.freeSection (R := structureSheaf X) i).val
        (op ((affineEtaleInclusion X).obj V)))) = _
  change (SheafOfModules.mapFreeIso (restriction X) I (Iso.refl _)).inv.val.app (op V)
    ((SheafOfModules.freeSection (R := structureSheaf X) i).val
      (op ((affineEtaleInclusion X).obj V))) =
      (SheafOfModules.freeSection (R := affineStructureSheaf X) i).val (op V) at hh
  rw [hh]
  change (SheafOfModules.sectionsMap (affineFreeToPointwise X I) (SheafOfModules.freeSection i)).val (op V) = _
  exact congrArg (fun t ↦ t.val (op V))
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection (affineFreeBasisSection X I) i)

/-- Every affine étale restriction applies the structure-ring map coefficientwise. This includes any further affine open restriction. -/
theorem nativeFreeSectionsEquiv_restriction (I : Type u) {V W : affineEtaleSite X} (f : W ⟶ V)
    (m : (SheafOfModules.free (R := structureSheaf X) I).val.obj
      (op ((affineEtaleInclusion X).obj V))) (i : I) :
    nativeFreeSectionsEquiv X I W ((SheafOfModules.free (R := structureSheaf X) I).val.map
      ((affineEtaleInclusion X).map f).op m) i =
    ((affineStructureSheaf X).obj.map f.op).hom (nativeFreeSectionsEquiv X I V m i) := by
  have h := PresheafOfModules.naturality_apply (nativeFreeRestrictionIso X I).hom.val f.op m
  have hi := congrArg (fun z : (affineFreeSheaf X I).val.obj (op W) ↦
    (show I →₀ Γ(W.obj.left.left, ⊤) from z) i) h
  exact hi.trans (freeConst_map_coeff (affineStructureSheaf X).obj I f.op _ i)

/-- Scalar restriction in canonical free coordinates. -/
theorem nativeFreeSectionsEquiv_smul_restriction (I : Type u) {V W : affineEtaleSite X} (f : W ⟶ V)
    (r : Γ(V.obj.left.left, ⊤))
    (m : (SheafOfModules.free (R := structureSheaf X) I).val.obj
      (op ((affineEtaleInclusion X).obj V))) (i : I) :
    nativeFreeSectionsEquiv X I W ((SheafOfModules.free (R := structureSheaf X) I).val.map
      ((affineEtaleInclusion X).map f).op (r • m)) i =
    ((affineStructureSheaf X).obj.map f.op).hom r *
      ((affineStructureSheaf X).obj.map f.op).hom (nativeFreeSectionsEquiv X I V m i) := by
  calc
    _ = ((affineStructureSheaf X).obj.map f.op).hom (nativeFreeSectionsEquiv X I V (r • m) i) :=
      nativeFreeSectionsEquiv_restriction X I f (r • m) i
    _ = ((affineStructureSheaf X).obj.map f.op).hom
        (r * nativeFreeSectionsEquiv X I V m i) := by
      exact congrArg ((affineStructureSheaf X).obj.map f.op).hom
        (congrArg (fun z : I →₀ Γ(V.obj.left.left, ⊤) ↦ z i)
          ((nativeFreeSectionsEquiv X I V).map_smul r m))
    _ = _ := map_mul _ _ _

/-- The relation matrix of any native free-sheaf morphism acts by finite linear combination of its columns. No exactness of sections is assumed. -/
theorem nativeFreeSectionsEquiv_relation {I K : Type u}
    (a : SheafOfModules.free (R := structureSheaf X) K ⟶ SheafOfModules.free I)
    (V : affineEtaleSite X)
    (m : (SheafOfModules.free (R := structureSheaf X) K).val.obj
      (op ((affineEtaleInclusion X).obj V))) :
    nativeFreeSectionsEquiv X I V (a.val.app (op ((affineEtaleInclusion X).obj V)) m) =
    (nativeFreeSectionsEquiv X K V m).sum (fun k r ↦ r • nativeFreeSectionsEquiv X I V
      (a.val.app (op ((affineEtaleInclusion X).obj V))
        ((SheafOfModules.freeSection (R := structureSheaf X) k).val
          (op ((affineEtaleInclusion X).obj V))))) := by
  let L := ((nativeFreeSectionsEquiv X I V).toLinearMap.comp
    (a.val.app (op ((affineEtaleInclusion X).obj V))).hom).comp
      (nativeFreeSectionsEquiv X K V).symm.toLinearMap
  have hb (k : K) : (nativeFreeSectionsEquiv X K V).symm (Finsupp.single k 1) =
      (SheafOfModules.freeSection (R := structureSheaf X) k).val
        (op ((affineEtaleInclusion X).obj V)) := by
    apply (nativeFreeSectionsEquiv X K V).injective
    exact ((nativeFreeSectionsEquiv X K V).apply_symm_apply _).trans (nativeFreeSectionsEquiv_basis X K V k).symm
  have h := congrArg (fun l ↦ l (nativeFreeSectionsEquiv X K V m))
    ((Finsupp.lift _ Γ(V.obj.left.left, ⊤) K).apply_symm_apply L)
  have hL (k : K) : L (Finsupp.single k 1) = nativeFreeSectionsEquiv X I V
      (a.val.app (op ((affineEtaleInclusion X).obj V))
        ((SheafOfModules.freeSection (R := structureSheaf X) k).val
          (op ((affineEtaleInclusion X).obj V)))) := by
    change nativeFreeSectionsEquiv X I V (a.val.app _
      ((nativeFreeSectionsEquiv X K V).symm (Finsupp.single k 1))) = _
    exact congrArg (fun z ↦ nativeFreeSectionsEquiv X I V (a.val.app _ z)) (hb k)
  calc
    _ = L (nativeFreeSectionsEquiv X K V m) := by simp [L]
    _ = (nativeFreeSectionsEquiv X K V m).sum (fun k r ↦ r • L (Finsupp.single k 1)) := by
      simpa only [Finsupp.lift_apply, Finsupp.lift_symm_apply] using h.symm
    _ = _ := by simp only [hL]

end NativeFreeSections

/-- Affine restriction preserves quasi-coherence. -/
theorem restriction_mapsTo {S : Scheme.{u}} (X : AlgebraicSpace S) :
    SheafOfModules.isQuasicoherent (structureSheaf X) ≤
      (SheafOfModules.isQuasicoherent (affineStructureSheaf X)).inverseImage
        (restriction X) :=
  by
    intro M hM
    letI := hM
    letI : ∀ U : affineEtaleSite X,
        (Over.post (X := U) (affineEtaleInclusion X)).IsContinuous
          ((affineEtaleTopology X).over U)
          ((smallEtaleTopology X).over ((affineEtaleInclusion X).obj U)) :=
      fun U ↦ Functor.IsContinuous.overPost_of_coverDense (affineEtaleInclusion X)
        (affineEtaleTopology X) (smallEtaleTopology X) U
    apply SheafOfModules.isQuasicoherent_pushforward
      (affineEtaleInclusion X) (restrictionStructureMap X) (Iso.refl _)
    intro U V f
    let G := Over.post (X := U) (affineEtaleInclusion X) ⋙ Over.map f
    letI : G.IsContinuous ((affineEtaleTopology X).over U)
        ((smallEtaleTopology X).over V) := inferInstance
    let hpost : (Over.post (X := U) (affineEtaleInclusion X)).IsCocontinuous
        ((affineEtaleTopology X).over U)
        ((smallEtaleTopology X).over ((affineEtaleInclusion X).obj U)) := inferInstance
    let hmap : (Over.map f).IsCocontinuous
        ((smallEtaleTopology X).over ((affineEtaleInclusion X).obj U))
        ((smallEtaleTopology X).over V) := inferInstance
    letI : G.IsCocontinuous ((affineEtaleTopology X).over U)
        ((smallEtaleTopology X).over V) :=
      @CategoryTheory.isCocontinuous_comp _ _ _ _ _ _
        (Over.post (X := U) (affineEtaleInclusion X)) (Over.map f)
        ((affineEtaleTopology X).over U)
        ((smallEtaleTopology X).over ((affineEtaleInclusion X).obj U))
        ((smallEtaleTopology X).over V) hpost hmap
    let ψ : (affineStructureSheaf X).over U ⟶
        (G.sheafPushforwardContinuous RingCat.{u} ((affineEtaleTopology X).over U)
          ((smallEtaleTopology X).over V)).obj ((structureSheaf X).over V) :=
      ((Over.forget U).sheafPushforwardContinuous RingCat.{u}
        ((affineEtaleTopology X).over U) (affineEtaleTopology X)).map
          (restrictionStructureMap X)
    exact SheafOfModules.ContinuousColimits.preservesColimitsOfSize_of_locallyBijective G
      ψ

namespace restriction

/-- The restriction of a quasi-coherent module sheaf on `X` remains
quasi-coherent on the affine étale site. -/
instance objIsQuasicoherent {S : Scheme.{u}} {X : AlgebraicSpace S} (M : QCoh X) :
    ((restriction X).obj M.obj).IsQuasicoherent :=
  restriction_mapsTo X M.obj M.property

end restriction

/-- Restriction from quasi-coherent modules on `X` to quasi-coherent modules on
the affine étale site. -/
def qcRestriction {S : Scheme.{u}} (X : AlgebraicSpace S) :
    QCoh X ⥤ (SheafOfModules.isQuasicoherent (affineStructureSheaf X)).FullSubcategory :=
  ObjectProperty.FullSubcategory.restrict (restriction X) (restriction_mapsTo X)

/-- The object underlying affine quasi-coherent restriction is ordinary
module-sheaf restriction. -/
theorem qcRestriction_obj {S : Scheme.{u}} {X : AlgebraicSpace S} (M : QCoh X) :
    ((qcRestriction X).obj M).obj = (restriction X).obj M.obj :=
  by rfl

namespace qcRestriction

/-- Restriction along the affine étale comparison is an equivalence on
quasi-coherent module sheaves. -/
instance isEquivalence {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (qcRestriction X).IsEquivalence :=
  sorry

end qcRestriction

/-- Objectwise base-change compatibility for a module presheaf on the affine
étale site: each adjoint transpose `F(U') ⊗_{𝒪_X(U')} 𝒪_X(U) ⟶ F(U)` is an
isomorphism. -/
abbrev baseChangeCompatible {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X))) : Prop :=
  PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F

/-- Base-change compatibility is the pointwise isomorphism condition on
`PresheafOfModules.BaseChange.map` along morphisms of the affine étale site. -/
theorem baseChangeCompatible_iff {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X))) :
    baseChangeCompatible F ↔
      ∀ {U U' : affineEtaleSite X} (f : U ⟶ U'),
        IsIso (PresheafOfModules.BaseChange.map (commStructurePresheaf X) F f.op) :=
  by
    constructor
    · intro h U U' f
      exact h f.op
    · intro h U U' f
      exact h f.unop

/-- Quasi-coherence of a module presheaf on the ringed site
`(X_affine,étale, 𝒪_X)` in the sense of `SheafOfModules.IsQuasicoherent`. -/
def isQuasicoherent {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X))) : Prop :=
  ∃ hF : Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf,
    (asSheaf F hF).IsQuasicoherent

/-- Quasi-coherence on the affine étale ringed site is sheafhood together with
`SheafOfModules.IsQuasicoherent`. -/
theorem isQuasicoherent_iff {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X))) :
    isQuasicoherent F ↔
      ∃ hF : Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf,
        (asSheaf F hF).IsQuasicoherent :=
  by rfl

/-- Correspondence of an affine étale module presheaf with a quasi-coherent
module on `X` via the restriction functor `qcRestriction X`. -/
def correspondsToQuasiCoherent {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X))) : Prop :=
  ∃ (hF : Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf)
      (hqc : (asSheaf F hF).IsQuasicoherent),
    (qcRestriction X).essImage ⟨asSheaf F hF, hqc⟩

/-- Correspondence via the affine étale comparison is essential-image membership
for `qcRestriction`. -/
theorem correspondsToQuasiCoherent_iff {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X))) :
    correspondsToQuasiCoherent F ↔
      ∃ (hF : Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf)
          (hqc : (asSheaf F hF).IsQuasicoherent),
        (qcRestriction X).essImage ⟨asSheaf F hF, hqc⟩ :=
  by rfl

/-- Let `S` be a scheme, let `X` be an algebraic space over `S`, and
let `F` be a presheaf of `𝒪_X`-modules on `X_affine,étale`. The following are
equivalent: for every morphism `U ⟶ U'` of `X_affine,étale` the map
`F(U') ⊗_{𝒪_X(U')} 𝒪_X(U) ⟶ F(U)` is an isomorphism; `F` is a quasi-coherent
module on the ringed site `(X_affine,étale, 𝒪_X)` in the sense of
`SheafOfModules.IsQuasicoherent`; and `F` corresponds to a quasi-coherent module
on `X` via the restriction functor `qcRestriction X`. -/
@[stacks 0H04]
theorem quasicoherent_tfae {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X))) :
    List.TFAE [baseChangeCompatible F, isQuasicoherent F, correspondsToQuasiCoherent F] :=
  sorry

/-- Objectwise base-change compatibility is equivalent to quasi-coherence on the
affine étale ringed site. -/
theorem baseChangeCompatible_iff_isQuasicoherent {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X))) :
    baseChangeCompatible F ↔ isQuasicoherent F :=
  sorry

/-- Quasi-coherence on the affine étale ringed site is equivalent to correspondence
with a quasi-coherent module on `X`. -/
theorem isQuasicoherent_iff_correspondsToQuasiCoherent {S : Scheme.{u}}
    {X : AlgebraicSpace S}
    (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X))) :
    isQuasicoherent F ↔ correspondsToQuasiCoherent F :=
  sorry

/-- Objectwise base-change compatibility is equivalent to correspondence with a
quasi-coherent module on `X`. -/
theorem baseChangeCompatible_iff_correspondsToQuasiCoherent {S : Scheme.{u}}
    {X : AlgebraicSpace S}
    (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X))) :
    baseChangeCompatible F ↔ correspondsToQuasiCoherent F :=
  sorry

end AlgebraicGeometry.AlgebraicSpace.AffineEtale
