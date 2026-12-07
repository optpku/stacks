module

public import Mathlib.CategoryTheory.Subobject.FactorThru
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Abelian
public import ReasLib.AlgebraicGeometry.RingedSite.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections

/-!
# Base change for direct image with compact support

The ordinary base-change mate restricts to a comparison on compactly supported
sections. This comparison is invertible for a cartesian square of schemes with
separated, locally finite-type vertical morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

open AlgebraicGeometry.Scheme.GeometricPoint
open CategoryTheory.GrothendieckTopology.Point

section SectionPullbackComparison

attribute [local instance 3000] locallySmall_self
attribute [local instance 3000] hasLimitOfHasLimitsOfShape

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Successive section pullbacks use the specified inverse-image composition
comparison and the corresponding comparison of the pullback charts. -/
theorem abelianSheafSectionPullback_comp {A B C : Scheme.{u}}
    (g : B ⟶ A) (h : C ⟶ B) (d : C ⟶ A) (hd : h ≫ g = d)
    (F : Sheaf A.smallEtaleTopology AddCommGrpCat.{u})
    (U : A.Etale) (V : B.Etale) (W : C.Etale)
    (a : V ⟶ (smallEtalePullback g).obj U)
    (b : W ⟶ (smallEtalePullback h).obj V) :
    abelianSheafSectionPullback g F U V a ≫
        abelianSheafSectionPullback h (abelianPullbackAlong g F) V W b ≫
        ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app (op W) ≫
        ((eqToIso (congrArg (fun m => etaleAbelianSheafPullback m) hd)).hom.app F).hom.app
          (op W) =
      abelianSheafSectionPullback d F U W
        (b ≫ (smallEtalePullback h).map a ≫
          (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) h g d hd.symm).inv.app U) := by
  subst d
  let adjg := (smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
    A.smallEtaleTopology B.smallEtaleTopology
  let adjh := (smallEtalePullback h).sheafAdjunctionContinuous AddCommGrpCat.{u}
    B.smallEtaleTopology C.smallEtaleTopology
  let adjd := (smallEtalePullback (h ≫ g)).sheafAdjunctionContinuous AddCommGrpCat.{u}
    A.smallEtaleTopology C.smallEtaleTopology
  let siteIso : smallEtalePullback g ⋙ smallEtalePullback h ≅
      smallEtalePullback (h ≫ g) :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) h g).symm
  have hu := unit_conjugateEquiv_symm adjd (adjg.comp adjh)
    (Functor.sheafPushforwardContinuousComp' siteIso
      AddCommGrpCat.{u} A.smallEtaleTopology B.smallEtaleTopology C.smallEtaleTopology).inv F
  rw [Adjunction.comp_unit_app] at hu
  have hc := congrArg (fun t => t.hom.app (op U)) hu
  change (adjd.unit.app F).hom.app (op U) ≫
      (abelianPullbackAlong (h ≫ g) F).obj.map
        ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) h g).inv.app U).op =
    (adjg.unit.app F).hom.app (op U) ≫
      (adjh.unit.app (abelianPullbackAlong g F)).hom.app
        (op ((smallEtalePullback g).obj U)) ≫
      ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app
        (op ((smallEtalePullback h).obj ((smallEtalePullback g).obj U))) at hc
  have hn := (adjh.unit.app (abelianPullbackAlong g F)).hom.naturality a.op
  have hib := (((etaleAbelianSheafPullback_comp g h).app F).hom).hom.naturality b.op
  have hia := (((etaleAbelianSheafPullback_comp g h).app F).hom).hom.naturality
    ((smallEtalePullback h).map a).op
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    ObjectProperty.FullSubcategory.id_hom, Category.comp_id,
    abelianSheafSectionPullback, Category.assoc]
  change (adjg.unit.app F).hom.app (op U) ≫
      (abelianPullbackAlong g F).obj.map a.op ≫
      (adjh.unit.app (abelianPullbackAlong g F)).hom.app (op V) ≫
      (abelianPullbackAlong h (abelianPullbackAlong g F)).obj.map b.op ≫
      ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app (op W) =
    (adjd.unit.app F).hom.app (op U) ≫
      (abelianPullbackAlong (h ≫ g) F).obj.map
        (b ≫ (smallEtalePullback h).map a ≫
          (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) h g).inv.app U).op
  change (abelianPullbackAlong h (abelianPullbackAlong g F)).obj.map b.op ≫
      ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app (op W) =
    ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app
        (op ((smallEtalePullback h).obj V)) ≫
      (abelianPullbackAlong (h ≫ g) F).obj.map b.op at hib
  change (abelianPullbackAlong h (abelianPullbackAlong g F)).obj.map
      ((smallEtalePullback h).map a).op ≫
      ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app
        (op ((smallEtalePullback h).obj V)) =
    ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app
        (op ((smallEtalePullback h).obj ((smallEtalePullback g).obj U))) ≫
      (abelianPullbackAlong (h ≫ g) F).obj.map ((smallEtalePullback h).map a).op at hia
  change (abelianPullbackAlong g F).obj.map a.op ≫
      (adjh.unit.app (abelianPullbackAlong g F)).hom.app (op V) =
    (adjh.unit.app (abelianPullbackAlong g F)).hom.app (op ((smallEtalePullback g).obj U)) ≫
      (abelianPullbackAlong h (abelianPullbackAlong g F)).obj.map
        ((smallEtalePullback h).map a).op at hn
  rw [reassoc_of% hn, hib, reassoc_of% hia, ← reassoc_of% hc]
  simp only [op_comp, Functor.map_comp, Category.assoc]

section GeometricFiberSectionComparison

variable {X Y X' Y' : Scheme.{u}}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) (ybar' : GeometricPoint Y')

local notation "ef" => Hom.geometricFiberBaseChangeIso f g f' g' h_cart ybar'
local notation "pf" => Hom.geometricFiberToX f (GeometricPoint.map ybar' g)
local notation "qf" => Hom.geometricFiberToX f' ybar'
local notation "Vf" => globalEtale (Hom.geometricFiber f (GeometricPoint.map ybar' g))
local notation "Wf" => globalEtale (Hom.geometricFiber f' ybar')
local notation "bf" => Iso.inv (globalEtalePullbackIso (Iso.hom ef))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified fibre coefficient comparison identifies the two successive
section pullbacks whenever their canonical pullback charts agree. -/
theorem geometricFiberBaseChangeSheafIso_sectionPullback
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (a : (Vf) ⟶ (smallEtalePullback (pf)).obj ((smallEtalePullback f).obj U))
    (d : (Wf) ⟶ (smallEtalePullback (qf)).obj
      ((smallEtalePullback f').obj ((smallEtalePullback g).obj U)))
    (hc : (bf) ≫ (smallEtalePullback (ef).hom).map a ≫
        (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
          (ef).hom (pf) ((qf) ≫ g')
          (Hom.geometricFiberBaseChangeIso_hom_toX f g f' g' h_cart ybar').symm).inv.app
            ((smallEtalePullback f).obj U) =
      d ≫ (smallEtalePullback (qf)).map
        ((smallEtalePullbackSquare f g f' g' h_cart).hom.app U) ≫
        (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) (qf) g').inv.app
          ((smallEtalePullback f).obj U)) :
    abelianSheafSectionPullback (pf) F ((smallEtalePullback f).obj U) (Vf) a ≫
        abelianSheafSectionPullback (ef).hom (abelianPullbackAlong (pf) F) (Vf) (Wf) (bf) ≫
        (geometricFiberBaseChangeSheafIso f g f' g' h_cart ybar' F).hom.hom.app (op (Wf)) =
      abelianSheafSectionPullback g' F ((smallEtalePullback f).obj U)
        ((smallEtalePullback f').obj ((smallEtalePullback g).obj U))
        ((smallEtalePullbackSquare f g f' g' h_cart).hom.app U) ≫
      abelianSheafSectionPullback (qf) (abelianPullbackAlong g' F)
        ((smallEtalePullback f').obj ((smallEtalePullback g).obj U)) (Wf) d := by
  let e := ef
  let p := pf
  let q := qf
  let V := Vf
  let W := Wf
  let b := bf
  let c := (smallEtalePullbackSquare f g f' g' h_cart).hom.app U
  have he : e.hom ≫ p = q ≫ g' :=
    Hom.geometricFiberBaseChangeIso_hom_toX f g f' g' h_cart ybar'
  have hchart : b ≫ (smallEtalePullback e.hom).map a ≫
      (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
        e.hom p (q ≫ g') he.symm).inv.app ((smallEtalePullback f).obj U) =
    d ≫ (smallEtalePullback q).map c ≫
      (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) q g').inv.app
        ((smallEtalePullback f).obj U) := hc
  have h₁ := abelianSheafSectionPullback_comp p e.hom (q ≫ g') he F
    ((smallEtalePullback f).obj U) V W a b
  have h₂ := abelianSheafSectionPullback_comp g' q (q ≫ g') rfl F
    ((smallEtalePullback f).obj U)
    ((smallEtalePullback f').obj ((smallEtalePullback g).obj U)) W c d
  rw [hchart] at h₁
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    ObjectProperty.FullSubcategory.id_hom, Category.comp_id] at h₂
  let C₁ := (etaleAbelianSheafPullback_comp p e.hom).app F
  let C₂ := (etaleAbelianSheafPullback_comp g' q).app F
  let E := eqToIso (congrArg (fun t => (etaleAbelianSheafPullback t).obj F) he)
  have hf : (geometricFiberBaseChangeSheafIso f g f' g' h_cart ybar' F).hom ≫
      C₂.hom = C₁.hom ≫ E.hom := by
    change (C₁.hom ≫ E.hom ≫ C₂.inv) ≫ C₂.hom = _
    rw [Category.assoc, Category.assoc, C₂.inv_hom_id, Category.comp_id]
  have hfc := congrArg (fun t => t.hom.app (op W)) hf
  change (geometricFiberBaseChangeSheafIso f g f' g' h_cart ybar' F).hom.hom.app
      (op W) ≫ C₂.hom.hom.app (op W) =
    C₁.hom.hom.app (op W) ≫ E.hom.hom.app (op W) at hfc
  have ht : ((eqToIso (congrArg (fun m => etaleAbelianSheafPullback m) he)).hom.app F) =
      E.hom := by
    change (eqToHom (congrArg (fun m => etaleAbelianSheafPullback m) he)).app F =
      eqToHom (congrArg (fun m => (etaleAbelianSheafPullback m).obj F) he)
    exact eqToHom_app (congrArg (fun m => etaleAbelianSheafPullback m) he) F
  rw [ht] at h₁
  apply (Iso.cancel_iso_hom_right _ _
    (((sheafToPresheaf _ AddCommGrpCat.{u}).mapIso C₂).app (op W))).mp
  change (abelianSheafSectionPullback p F ((smallEtalePullback f).obj U) V a ≫
    (abelianSheafSectionPullback e.hom (abelianPullbackAlong p F) V W b ≫
      (geometricFiberBaseChangeSheafIso f g f' g' h_cart ybar' F).hom.hom.app
        (op W))) ≫ C₂.hom.hom.app (op W) =
    (abelianSheafSectionPullback g' F ((smallEtalePullback f).obj U)
        ((smallEtalePullback f').obj ((smallEtalePullback g).obj U)) c ≫
      abelianSheafSectionPullback q (abelianPullbackAlong g' F)
        ((smallEtalePullback f').obj ((smallEtalePullback g).obj U)) W d) ≫
      C₂.hom.hom.app (op W)
  simp only [Category.assoc]
  rw [hfc]
  exact h₁.trans h₂.symm

end GeometricFiberSectionComparison

end SectionPullbackComparison

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified inverse-image stalk comparison sends an old germ to the
inverse-image unit section on its actual pulled-back neighbourhood. -/
theorem pullbackSheafFiberIso_hom_germ
    {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (ybar' : GeometricPoint Y')
    (A : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    (U : Y.Etale) (x : (toSmallEtalePoint (ybar'.map g)).fiber.obj U) :
    (toSmallEtalePoint (ybar'.map g)).toPresheafFiber U x A.obj ≫
        (pullbackSheafFiberIso g ybar' A).hom =
      abelianSheafSectionPullback g A U ((smallEtalePullback g).obj U) (𝟙 _) ≫
        (toSmallEtalePoint ybar').toPresheafFiber ((smallEtalePullback g).obj U)
          ((smallEtaleInverseImage_comapFiberInv g ybar').app U x)
          ((etaleAbelianSheafPullback g).obj A).obj := by
  let p := toSmallEtalePoint ybar'
  letI : InitiallySmall.{u} ((smallEtalePullback g ⋙ p.fiber).Elements) :=
    smallEtalePullback_fiberElements_initiallySmall g ybar'.K ybar'.hom
  let q := p.comapOfMorphismOfSites (J := Y.smallEtaleTopology) (smallEtalePullback g)
  let z := (smallEtaleInverseImage_comapFiberInv g ybar').app U x
  have hp : (toSmallEtalePoint (ybar'.map g)).toPresheafFiber U x A.obj ≫
      (Hom.sheafFiber ⟨smallEtaleInverseImage_comapFiberInv g ybar'⟩).app A =
      q.toPresheafFiber U z A.obj := by
    exact (toSmallEtalePoint (ybar'.map g)).toPresheafFiber_presheafFiberDesc
      (P := A.obj) _ _ U x
  have h := p.sheafFiberComapIso_hom_germ (J := Y.smallEtaleTopology)
    (F := smallEtalePullback g) (M := A)
    (N := (etaleAbelianSheafPullback g).obj A) (g := 𝟙 _) U z
  rw [Adjunction.homEquiv_id] at h
  rw [p.sheafFiber.map_id] at h
  rw [pullbackSheafFiberIso_hom, ← Category.assoc, hp]
  unfold abelianSheafSectionPullback
  erw [((etaleAbelianSheafPullback g).obj A).obj.map_id]
  exact h

set_option maxHeartbeats 800000 in
private theorem lowerShriekBaseChange_localRepresentative
    {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (A : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (V : Y'.Etale)
    (σ : ((etaleAbelianSheafPullback g).obj A).obj.obj (op V))
    (ybar : GeometricPoint Y') (x : ybar.toSmallEtalePoint.fiber.obj V) :
    ∃ (U : Y.Etale) (y : ybar.toSmallEtalePoint.fiber.obj ((smallEtalePullback g).obj U))
      (τ : A.obj.obj (op U)) (W : Y'.Etale)
      (d : ybar.toSmallEtalePoint.fiber.obj W)
      (i : W ⟶ V) (j : W ⟶ (smallEtalePullback g).obj U),
      ybar.toSmallEtalePoint.fiber.map i d = x ∧
      ybar.toSmallEtalePoint.fiber.map j d = y ∧
      (((etaleAbelianSheafPullback g).obj A).obj.map i.op) σ =
        ((etaleAbelianSheafPullback g).obj A).obj.map j.op
          (abelianSheafSectionPullback g A U ((smallEtalePullback g).obj U) (𝟙 _) τ) := by
  letI : LocallySmall.{u} Y.Etale := locallySmall_self _
  letI : LocallySmall.{u} Y'.Etale := locallySmall_self _
  letI : InitiallySmall ((smallEtalePullback g ⋙ ybar.toSmallEtalePoint.fiber).Elements) :=
    smallEtalePullback_fiberElements_initiallySmall g ybar.K ybar.hom
  let p := ybar.toSmallEtalePoint
  let q := p.comapOfMorphismOfSites (J := Y.smallEtaleTopology) (smallEtalePullback g)
  let A' := (etaleAbelianSheafPullback g).obj A
  let e := p.sheafFiberComapIsoOfMorphismOfSites (J := Y.smallEtaleTopology) (smallEtalePullback g) AddCommGrpCat.{u}
  let sx := p.toPresheafFiber V x A'.obj σ
  obtain ⟨U, y, τ, hs⟩ := q.toPresheafFiber_jointly_surjective (P := A.obj)
    (e.inv.app A sx)
  let adj := (smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
    Y.smallEtaleTopology Y'.smallEtaleTopology
  have he0 := p.sheafFiberComapIso_hom_germ (J := Y.smallEtaleTopology) (F := smallEtalePullback g)
      (M := A) (N := A')
      (g := 𝟙 A') U y
  rw [adj.homEquiv_id] at he0
  have he := he0
  let y' : p.fiber.obj ((smallEtalePullback g).obj U) := y
  have hs' : (e.hom.app A) ((q.toPresheafFiber U y A.obj) τ) = sx := by
    rw [hs]
    simp
  have hh := congrArg (fun z => z τ) he
  have hleft :
      ((q.toPresheafFiber U y A.obj ≫ e.hom.app A ≫ p.sheafFiber.map (𝟙 A')) τ) = sx := by
    change (p.sheafFiber.map (𝟙 A')) ((e.hom.app A) ((q.toPresheafFiber U y A.obj) τ)) = sx
    rw [hs']
    simp [sx]
  have hg0 :
      (p.toPresheafFiber ((smallEtalePullback g).obj U) y' A'.obj)
          ((adj.unit.app A).hom.app (op U) τ) =
        (p.toPresheafFiber V x A'.obj) σ := by
    have ht := hh.symm.trans hleft
    change (p.toPresheafFiber ((smallEtalePullback g).obj U) y' A'.obj)
      ((adj.unit.app A).hom.app (op U) τ) =
      (p.toPresheafFiber V x A'.obj) σ at ht
    exact ht
  have hg : (p.toPresheafFiber ((smallEtalePullback g).obj U) y' A'.obj)
      (abelianSheafSectionPullback g A U ((smallEtalePullback g).obj U) (𝟙 _) τ) =
      p.toPresheafFiber V x A'.obj σ := by
    change (p.toPresheafFiber ((smallEtalePullback g).obj U) y' A'.obj)
      (A'.obj.map (𝟙 _).op ((adj.unit.app A).hom.app (op U) τ)) = _
    simpa using hg0
  obtain ⟨⟨W, d⟩, ⟨i, hi⟩, ⟨j, hj⟩, _⟩ :=
    IsCofilteredOrEmpty.cone_objs (C := p.fiber.Elements) ⟨V, x⟩
      ⟨(smallEtalePullback g).obj U, y'⟩
  have heq : (p.toPresheafFiber W d A'.obj)
      (A'.obj.map i.op σ) =
      (p.toPresheafFiber W d A'.obj)
        (A'.obj.map j.op
          (abelianSheafSectionPullback g A U ((smallEtalePullback g).obj U) (𝟙 _) τ)) := by
    rw [p.toPresheafFiber_w_apply, p.toPresheafFiber_w_apply, hi, hj]
    exact hg.symm
  obtain ⟨Z, k, z, hk, heq'⟩ :=
    (p.toPresheafFiber_eq_iff' W d
      (A'.obj.map i.op σ)
      (A'.obj.map j.op
        (abelianSheafSectionPullback g A U ((smallEtalePullback g).obj U) (𝟙 _) τ))).mp heq
  refine ⟨U, y, τ, Z, z, k ≫ i, k ≫ j, ?_, ?_, ?_⟩
  · change p.fiber.map (k ≫ i) z = x
    rw [Functor.map_comp, ConcreteCategory.comp_apply, hk]
    exact hi
  · change p.fiber.map (k ≫ j) z = y
    rw [Functor.map_comp, ConcreteCategory.comp_apply, hk]
    exact hj
  · simpa [Functor.map_comp] using heq'

variable {X Y X' Y' : Scheme.{u}}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (h_cart : IsPullback g' f' f g)
variable [IsSeparated f] [LocallyOfFiniteType f]

/-- The ordinary base-change mate composed with inverse image of the
compact-support inclusion. -/
def etaleLowerShriekBaseChangeToPushforward :
    etaleLowerShriek f ⋙ etaleAbelianSheafPullback g ⟶
      etaleAbelianSheafPullback g' ⋙ abelianPushforwardAlong f' :=
  whiskerRight (etaleLowerShriekι f) (etaleAbelianSheafPullback g) ≫
    AlgebraicGeometry.Scheme.Hom.underivedBaseChange f g f' g' h_cart

section

variable [IsSeparated f'] [LocallyOfFiniteType f']

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On a specified inverse-image unit representative, the actual mate is the
pullback of the same properly supported section along the cartesian chart.
This is the representative calculation underlying `locally_pullback`. -/
theorem etaleLowerShriekBaseChangeToPushforward_unit_section
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (W : Y'.Etale) (j : W ⟶ (smallEtalePullback g).obj U)
    (τ : compactSupportSections f F U) :
    (((etaleLowerShriekBaseChangeToPushforward f g f' g' h_cart).app F).hom.app
        (op W))
      (abelianSheafSectionPullback g ((etaleLowerShriek f).obj F) U W j τ) =
    abelianSheafSectionPullback g' F ((smallEtalePullback f).obj U)
      ((smallEtalePullback f').obj W)
      ((smallEtalePullback f').map j ≫
        (smallEtalePullbackSquare f g f' g' h_cart).hom.app U) τ.val := by
  let α := (etaleLowerShriekι f).app F
  let adj := (smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
    Y.smallEtaleTopology Y'.smallEtaleTopology
  have hn := congrArg (fun k => k.hom.app (op U)) (adj.unit.naturality α)
  change α.hom.app (op U) ≫
      (adj.unit.app ((abelianPushforwardAlong f).obj F)).hom.app (op U) =
    (adj.unit.app ((etaleLowerShriek f).obj F)).hom.app (op U) ≫
      ((etaleAbelianSheafPullback g).map α).hom.app
        (op ((smallEtalePullback g).obj U)) at hn
  have hm : abelianSheafSectionPullback g ((etaleLowerShriek f).obj F) U W j ≫
      ((etaleAbelianSheafPullback g).map α).hom.app (op W) =
      α.hom.app (op U) ≫
        abelianSheafSectionPullback g ((abelianPushforwardAlong f).obj F) U W j := by
    dsimp only [abelianSheafSectionPullback]
    rw [Category.assoc, (((etaleAbelianSheafPullback g).map α).hom.naturality j.op),
      ← Category.assoc, ← hn, Category.assoc]
  have hv := ConcreteCategory.congr_hom hm τ
  change (((etaleAbelianSheafPullback g).map α).hom.app (op W))
      (abelianSheafSectionPullback g ((etaleLowerShriek f).obj F) U W j τ) =
    abelianSheafSectionPullback g ((abelianPushforwardAlong f).obj F) U W j τ.val at hv
  change (((underivedBaseChange f g f' g' h_cart).app F).hom.app (op W))
    ((((etaleAbelianSheafPullback g).map α).hom.app (op W))
      (abelianSheafSectionPullback g ((etaleLowerShriek f).obj F) U W j τ)) = _
  rw [hv]
  exact underivedBaseChange_unit_section f g f' g' h_cart F U W j τ.val



set_option maxHeartbeats 1600000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Locally on the new base, the ordinary mate on inverse image of `f_! F`
is pullback of an actual properly supported section. The witnesses live only in
this proposition; no representative or covering is chosen to define the mate. -/
theorem etaleLowerShriekBaseChangeToPushforward_locally_pullback
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y'.Etale)
    (σ : ((etaleAbelianSheafPullback g).obj ((etaleLowerShriek f).obj F)).obj.obj
      (op V)) :
    Sieve.generate (fun (W : Y'.Etale) (c : W ⟶ V) =>
      ∃ (U : Y.Etale) (τ : compactSupportSections f F U)
        (a : (smallEtalePullback f').obj W ⟶
          (smallEtalePullback g').obj ((smallEtalePullback f).obj U))
        (b : W.left ⟶ U.left),
        IsPullback
          (a.left ≫ pullback.fst ((smallEtalePullback f).obj U).hom g')
          (pullback.fst W.hom f') (pullback.fst U.hom f) b ∧
        (((etaleAbelianSheafPullback g').obj F).obj.map
          ((smallEtalePullback f').map c).op)
          ((((etaleLowerShriekBaseChangeToPushforward f g f' g' h_cart).app F).hom.app
            (op V)) σ) = abelianSheafSectionPullback g' F _ _ a τ.val) ∈
      Y'.smallEtaleTopology V := by
  letI : LocallySmall.{u} Y'.Etale := locallySmall_self _
  let R : Sieve V := Sieve.generate (fun (W : Y'.Etale) (c : W ⟶ V) =>
    ∃ (U : Y.Etale) (τ : compactSupportSections f F U)
      (a : (smallEtalePullback f').obj W ⟶
        (smallEtalePullback g').obj ((smallEtalePullback f).obj U))
      (b : W.left ⟶ U.left),
      IsPullback
        (a.left ≫ pullback.fst ((smallEtalePullback f).obj U).hom g')
        (pullback.fst W.hom f') (pullback.fst U.hom f) b ∧
      (((etaleAbelianSheafPullback g').obj F).obj.map
        ((smallEtalePullback f').map c).op)
        ((((etaleLowerShriekBaseChangeToPushforward f g f' g' h_cart).app F).hom.app
          (op V)) σ) = abelianSheafSectionPullback g' F _ _ a τ.val)
  have hlocal (ybar : GeometricPoint Y') (x : ybar.toSmallEtalePoint.fiber.obj V) :
      ∃ (W : Y'.Etale) (c : W ⟶ V), R c ∧
        ∃ d : ybar.toSmallEtalePoint.fiber.obj W,
          ybar.toSmallEtalePoint.fiber.map c d = x := by
    obtain ⟨U, y, τ, W, d, c, j, hc, hj, heq⟩ :=
      lowerShriekBaseChange_localRepresentative g ((etaleLowerShriek f).obj F) V σ ybar x
    refine ⟨W, c, Sieve.le_generate _ _ _ ?_, d, hc⟩
    refine ⟨U, τ, (smallEtalePullback f').map j ≫
      (smallEtalePullbackSquare f g f' g' h_cart).hom.app U,
      j.left ≫ pullback.fst U.hom g,
      smallEtalePullbackSquare_isPullback_map f g f' g' h_cart U W j, ?_⟩
    let α := (etaleLowerShriekι f).app F
    have hσ : ((etaleAbelianSheafPullback g).obj ((abelianPushforwardAlong f).obj F)).obj.map
        c.op (((etaleAbelianSheafPullback g).map α).hom.app (op V) σ) =
        abelianSheafSectionPullback g ((abelianPushforwardAlong f).obj F) U W j τ.val := by
      rw [← AddCommGrpCat.comp_apply, ← ((etaleAbelianSheafPullback g).map α).hom.naturality,
        AddCommGrpCat.comp_apply, heq]
      -- Evaluate unit naturality at U, then restrict along the common refinement.
      have hn' := congrArg (fun k ↦ k.hom.app (op U))
        (((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology Y'.smallEtaleTopology).unit.naturality α)
      have hr := congrArg (fun k ↦ k τ) hn'
      change
        ((((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
          Y.smallEtaleTopology Y'.smallEtaleTopology).unit.app
            ((abelianPushforwardAlong f).obj F)).hom.app (op U) τ.val) =
        (((etaleAbelianSheafPullback g).map α).hom.app
          (op ((smallEtalePullback g).obj U)))
          ((((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
            Y.smallEtaleTopology Y'.smallEtaleTopology).unit.app
              ((etaleLowerShriek f).obj F)).hom.app (op U) τ) at hr
      simp only [abelianSheafSectionPullback_apply, op_id]
      rw [← AddCommGrpCat.comp_apply,
        ((etaleAbelianSheafPullback g).map α).hom.naturality, AddCommGrpCat.comp_apply]
      have hresult := congrArg (fun t ↦ ((etaleAbelianSheafPullback g).obj
        ((abelianPushforwardAlong f).obj F)).obj.map j.op t) hr.symm
      rw [((etaleAbelianSheafPullback g).obj ((etaleLowerShriek f).obj F)).obj.map_id]
      exact hresult
    exact underivedBaseChange_section_restrict f g f' g' h_cart F V W c
      (((etaleAbelianSheafPullback g).map α).hom.app (op V) σ) U j τ.val hσ
  let point (s : Y') : GeometricPoint Y' :=
    GeometricPoint.of (AlgebraicClosure (Y'.residueField s))
      ((Scheme.SpecToEquivOfField (AlgebraicClosure (Y'.residueField s)) Y').symm
        ⟨s, CommRingCat.ofHom (algebraMap (Y'.residueField s) _)⟩)
  have hP : (ObjectProperty.ofObj (fun s : Y' ↦
      (point s).toSmallEtalePoint)).IsConservativeFamilyOfPoints := by
    letI : ∀ s : Y', Field (point s).K := fun s ↦ (point s).field
    letI : ∀ s : Y', IsSepClosed (point s).K := fun s ↦
      @IsSepClosed.of_isAlgClosed (point s).K (point s).field (point s).isAlgClosed
    apply Scheme.isConservative_pointSmallEtale (fun s : Y' ↦ (point s).hom)
    ext s
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    refine ⟨s, default, ?_⟩
    change ((Scheme.SpecToEquivOfField (AlgebraicClosure (Y'.residueField s)) Y').symm
      ⟨s, CommRingCat.ofHom (algebraMap (Y'.residueField s) _)⟩) default = s
    simp [Scheme.SpecToEquivOfField]
  obtain ⟨ι, T, c, hR⟩ := R.exists_eq_ofArrows
  change R ∈ Y'.smallEtaleTopology V
  rw [hR, hP.jointly_reflect_ofArrows_mem_of_small]
  rintro ⟨p, ⟨s⟩⟩ x
  obtain ⟨W, a, ha, d, hd⟩ := hlocal (point s) x
  rw [hR] at ha
  obtain ⟨Z, b, _, ⟨i⟩, h⟩ := ha
  refine ⟨i, (point s).toSmallEtalePoint.fiber.map b d, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, h]
  exact hd

/-- The ordinary base-change image of an inverse-image compact-support section
has proper support over the new base. -/
theorem etaleLowerShriekBaseChange_mem
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y'.Etale)
    (σ : ((etaleAbelianSheafPullback g).obj ((etaleLowerShriek f).obj F)).obj.obj
      (op V)) :
    (((etaleLowerShriekBaseChangeToPushforward f g f' g' h_cart).app F).hom.app
      (op V)) σ ∈ compactSupportSections f' ((etaleAbelianSheafPullback g').obj F) V :=
  by
    let t := (((etaleLowerShriekBaseChangeToPushforward f g f' g' h_cart).app F).hom.app
      (op V)) σ
    change HasProperSupport f' ((etaleAbelianSheafPullback g').obj F) V t
    apply HasProperSupport.of_cover f' ((etaleAbelianSheafPullback g').obj F) V t
      ((properSupportSubfunctor f' ((etaleAbelianSheafPullback g').obj F)).sieveOfSection t)
    · apply Y'.smallEtaleTopology.superset_covering _
        (etaleLowerShriekBaseChangeToPushforward_locally_pullback f g f' g' h_cart F V σ)
      apply (Sieve.generate_le_iff _ _).mpr
      rintro W c ⟨U, τ, a, b, sq, heq⟩
      change HasProperSupport f' ((etaleAbelianSheafPullback g').obj F) W
        (((etaleAbelianSheafPullback g').obj F).obj.map
          ((smallEtalePullback f').map c).op t)
      exact Eq.mpr
        (congrArg (HasProperSupport f' ((etaleAbelianSheafPullback g').obj F) W) heq)
        (HasProperSupport.pullback f F g' f' U W a b sq τ.property)
    · intro W c hc
      exact hc

/-- Base change on sections, with its image restricted to the subgroup of
sections with proper support over the new base. -/
def etaleLowerShriekBaseChangeSectionMap
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y'.Etale) :
    ((etaleAbelianSheafPullback g).obj ((etaleLowerShriek f).obj F)).obj.obj (op V) →+
      compactSupportSections f' ((etaleAbelianSheafPullback g').obj F) V :=
  ((((etaleLowerShriekBaseChangeToPushforward f g f' g' h_cart).app F).hom.app
    (op V)).hom).codRestrict
      (compactSupportSections f' ((etaleAbelianSheafPullback g').obj F) V)
      (etaleLowerShriekBaseChange_mem f g f' g' h_cart F V)

/-- The compact-support base-change section maps commute with restriction on
the small étale site of the new base. -/
theorem etaleLowerShriekBaseChange_sections_naturality
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V W : Y'.Etaleᵒᵖ} (a : V ⟶ W) :
    ((etaleAbelianSheafPullback g).obj ((etaleLowerShriek f).obj F)).obj.map a ≫
        AddCommGrpCat.ofHom
          (etaleLowerShriekBaseChangeSectionMap f g f' g' h_cart F W.unop) =
      AddCommGrpCat.ofHom
          (etaleLowerShriekBaseChangeSectionMap f g f' g' h_cart F V.unop) ≫
        (etaleLowerShriekPresheaf f' ((etaleAbelianSheafPullback g').obj F)).map a :=
  sorry

/-- The compact-support base-change morphism at an abelian étale sheaf. -/
def etaleLowerShriekBaseChange_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleAbelianSheafPullback g).obj ((etaleLowerShriek f).obj F) ⟶
      (etaleLowerShriek f').obj ((etaleAbelianSheafPullback g').obj F) :=
  ObjectProperty.homMk
    { app := fun V ↦ AddCommGrpCat.ofHom
        (etaleLowerShriekBaseChangeSectionMap f g f' g' h_cart F V.unop)
      naturality := fun _ _ a ↦
        etaleLowerShriekBaseChange_sections_naturality f g f' g' h_cart F a }

/-- Compact-support base change is natural in the abelian coefficient sheaf. -/
theorem etaleLowerShriekBaseChange_naturality
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (α : F ⟶ G) :
    (etaleLowerShriek f ⋙ etaleAbelianSheafPullback g).map α ≫
        etaleLowerShriekBaseChange_app f g f' g' h_cart G =
      etaleLowerShriekBaseChange_app f g f' g' h_cart F ≫
        (etaleAbelianSheafPullback g' ⋙ etaleLowerShriek f').map α :=
  sorry

/-- The canonical comparison from inverse image of compact-support direct
image to compact-support direct image of inverse image. -/
def etaleLowerShriekBaseChange :
    etaleLowerShriek f ⋙ etaleAbelianSheafPullback g ⟶
      etaleAbelianSheafPullback g' ⋙ etaleLowerShriek f' where
  app := etaleLowerShriekBaseChange_app f g f' g' h_cart
  naturality := fun _ _ α ↦ etaleLowerShriekBaseChange_naturality f g f' g' h_cart α

/-- Whiskering the compact-support inclusion by inverse image on its source
preserves its monicity. -/
instance etaleLowerShriekι_whiskerLeft_mono :
    Mono (whiskerLeft (etaleAbelianSheafPullback g') (etaleLowerShriekι f')) :=
  sorry

/-- The compact-support comparison followed by the compact-support inclusion
is ordinary base change restricted to inverse image of compact-support direct image. -/
theorem etaleLowerShriekBaseChange_ι :
    etaleLowerShriekBaseChange f g f' g' h_cart ≫
        whiskerLeft (etaleAbelianSheafPullback g') (etaleLowerShriekι f') =
      etaleLowerShriekBaseChangeToPushforward f g f' g' h_cart :=
  sorry

/-- Ordinary base change on inverse image of compact-support direct image
factors through compact-support direct image on the new base. -/
theorem etaleLowerShriekBaseChange_factors :
    MonoOver.Factors
      (MonoOver.mk
        (whiskerLeft (etaleAbelianSheafPullback g') (etaleLowerShriekι f')))
      (etaleLowerShriekBaseChangeToPushforward f g f' g' h_cart) :=
  ⟨etaleLowerShriekBaseChange f g f' g' h_cart,
    etaleLowerShriekBaseChange_ι f g f' g' h_cart⟩

/-- A morphism whose composite with the compact-support inclusion is the
restricted ordinary base-change mate equals the compact-support comparison. -/
theorem etaleLowerShriekBaseChange_lift_unique
    (α : etaleLowerShriek f ⋙ etaleAbelianSheafPullback g ⟶
      etaleAbelianSheafPullback g' ⋙ etaleLowerShriek f')
    (hα : α ≫ whiskerLeft (etaleAbelianSheafPullback g') (etaleLowerShriekι f') =
      etaleLowerShriekBaseChangeToPushforward f g f' g' h_cart) :
    α = etaleLowerShriekBaseChange f g f' g' h_cart :=
  sorry

/-- The compact-support base-change comparison for a cartesian square is invertible. -/
instance etaleLowerShriekBaseChange_isIso :
    IsIso (etaleLowerShriekBaseChange f g f' g' h_cart) :=
  sorry

end

/-- In a cartesian square with separated locally finite-type vertical morphism,
inverse image commutes with direct image with compact support. -/
theorem etaleLowerShriekBaseChange_isIso_of_isPullback :
    -- Local instance justification (proof-local temporary data): the explicit cartesian square derives this property of f' from f; it is not an additional assumption.
    letI : IsSeparated f' :=
      MorphismProperty.of_isPullback (P := @IsSeparated) h_cart inferInstance
    -- Local instance justification (proof-local temporary data): the explicit cartesian square derives this property of f' from f; it is not an additional assumption.
    letI : LocallyOfFiniteType f' :=
      MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) h_cart inferInstance
    IsIso (etaleLowerShriekBaseChange f g f' g' h_cart) := by
  -- Local instance justification (proof-local temporary data): the explicit cartesian square derives this property of f' from f; it is not an additional assumption.
  letI : IsSeparated f' :=
    MorphismProperty.of_isPullback (P := @IsSeparated) h_cart inferInstance
  -- Local instance justification (proof-local temporary data): the explicit cartesian square derives this property of f' from f; it is not an additional assumption.
  letI : LocallyOfFiniteType f' :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) h_cart inferInstance
  exact etaleLowerShriekBaseChange_isIso f g f' g' h_cart

end AlgebraicGeometry.Scheme.Etale

end
