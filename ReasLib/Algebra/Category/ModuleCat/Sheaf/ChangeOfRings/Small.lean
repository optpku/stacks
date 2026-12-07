module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Equivalence
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PullbackSmallSource

/-!
# Module sheaf adjunctions on universe-bounded sites

Transport Mathlib's pullback and sheafification on small models of the sites.
All existence certificates used to choose the resulting left adjoints are proved.
-/

@[expose] public section

open CategoryTheory Functor

noncomputable section

universe u v u' v' w

namespace PresheafOfModules

/-- A presheaf of modules is a module sheaf for the bottom topology.
Both functors retain the original sections and restriction maps. -/
def bottomSheafEquivalence {C : Type u} [Category.{v} C]
    (R : Cᵒᵖ ⥤ RingCat.{w}) :
    PresheafOfModules.{w} R ≌ SheafOfModules.{w}
      (⟨R, Presheaf.isSheaf_bot R⟩ : Sheaf ⊥ RingCat.{w}) where
  functor :=
    { obj := fun M ↦ ⟨M, Presheaf.isSheaf_bot M.presheaf⟩
      map := fun α ↦ ⟨α⟩ }
  inverse := SheafOfModules.forget _
  unitIso := Iso.refl _
  counitIso := Iso.refl _

set_option backward.isDefEq.respectTransparency false in
/-- Reindex module presheaves along an actual equivalence. The use of the bottom
 topology only reuses the module-pushforward equivalence; it performs no sheafification. -/
def reindexEquivalence {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (e : C ≌ D) (R : Cᵒᵖ ⥤ RingCat.{w}) :
    PresheafOfModules.{w} R ≌ PresheafOfModules.{w} (e.inverse.op ⋙ R) := by
  letI : e.functor.IsContinuous ⊥ ⊥ :=
    ⟨fun _ ↦ Presieve.isSheaf_bot⟩
  letI : e.inverse.IsContinuous ⊥ ⊥ :=
    ⟨fun _ ↦ Presieve.isSheaf_bot⟩
  letI : e.symm.functor.IsContinuous ⊥ ⊥ :=
    inferInstanceAs (e.inverse.IsContinuous ⊥ ⊥)
  letI : e.symm.inverse.IsContinuous ⊥ ⊥ :=
    inferInstanceAs (e.functor.IsContinuous ⊥ ⊥)
  let S : Sheaf (⊥ : GrothendieckTopology C) RingCat.{w} :=
    ⟨R, Presheaf.isSheaf_bot R⟩
  let T : Sheaf (⊥ : GrothendieckTopology D) RingCat.{w} :=
    ⟨e.inverse.op ⋙ R, Presheaf.isSheaf_bot _⟩
  let ψ : S ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} ⊥ ⊥).obj T :=
    ⟨Functor.whiskerRight (NatTrans.op e.unitInv) R⟩
  let E : SheafOfModules.{w} S ≌ SheafOfModules.{w} T := by
    refine SheafOfModules.pushforwardPushforwardEquivalence
      (J := ⊥) (K := ⊥) (S := T) (R := S) e.symm (𝟙 T) ψ ?_ ?_
    · ext U : 2
      change R.map (e.unitIso.inv.app U.unop).op =
        R.map (e.unitIso.inv.app U.unop).op ≫ 𝟙 _
      rw [Category.comp_id]
    · ext U : 2
      change 𝟙 _ ≫ R.map (e.unitInv.app (e.inverse.obj U.unop)).op ≫
        R.map (e.inverse.map (e.counitInv.app U.unop)).op = 𝟙 _
      rw [Category.id_comp, ← R.map_comp]
      change R.map (e.inverse.map (e.counitInv.app U.unop) ≫
        e.unitInv.app (e.inverse.obj U.unop)).op = 𝟙 _
      exact (congrArg (fun f ↦ R.map f.op)
        (e.inverse_counitInv_comp U.unop)).trans (R.map_id _)
  exact ((bottomSheafEquivalence R).trans E).trans
    (bottomSheafEquivalence (e.inverse.op ⋙ R)).symm

section SmallSource

variable {C : Type u} [Category.{w} C] {D : Type u'} [Category.{w} D]
  {C₀ : Type w} [SmallCategory C₀] (c : C ≌ C₀)
  {F : C ⥤ D} {S : Cᵒᵖ ⥤ RingCat.{w}} {R : Dᵒᵖ ⥤ RingCat.{w}}
  (φ : S ⟶ F.op ⋙ R)

/-- A specified presheaf inverse image with a supplied small source presentation.
The target object universe is independent of the coefficient universe. -/
def pullbackOfSmallSource : PresheafOfModules.{w} S ⥤ PresheafOfModules.{w} R :=
  (reindexEquivalence c S).functor ⋙
    pullback.{w} (F := c.inverse ⋙ F) (Functor.whiskerLeft c.inverse.op φ)

set_option backward.isDefEq.respectTransparency false in
/-- The specified inverse image is adjoint to the original pushforward.
Its unit and counit come from reindexing and the proved small-source free presentation. -/
def pullbackOfSmallSourceAdjunction :
    pullbackOfSmallSource c φ ⊣ pushforward.{w} φ := by
  let E := reindexEquivalence c S
  let P := pushforward.{w} φ
  let P₀ := pushforward.{w} (F := c.inverse ⋙ F) (Functor.whiskerLeft c.inverse.op φ)
  let comparison : P ⋙ E.functor ≅ P₀ := Iso.refl _
  exact (E.toAdjunction.comp
    (pullbackPushforwardAdjunction (F := c.inverse ⋙ F)
      (Functor.whiskerLeft c.inverse.op φ))).ofNatIsoRight
        (Functor.isoWhiskerRight comparison.symm E.inverse ≪≫
          Functor.associator P E.functor E.inverse ≪≫
          Functor.isoWhiskerLeft P E.unitIso.symm ≪≫ Functor.rightUnitor P)

end SmallSource

end PresheafOfModules

namespace SheafOfModules

section Reindex

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) (e : C ≌ D)

set_option backward.isDefEq.respectTransparency false in
/-- Reuse Mathlib's module-pushforward equivalence for a change of site model. -/
def reindexEquivalence (R : Sheaf J RingCat.{w}) :
    SheafOfModules.{w} R ≌
      SheafOfModules.{w}
        ((e.inverse.sheafPushforwardContinuous RingCat.{w}
          (e.inverse.inducedTopology J) J).obj R) := by
  let K := e.inverse.inducedTopology J
  letI : e.symm.functor.IsContinuous K J :=
    inferInstanceAs (e.inverse.IsContinuous K J)
  letI : e.symm.inverse.IsContinuous J K :=
    inferInstanceAs (e.functor.IsContinuous J K)
  let T := (e.inverse.sheafPushforwardContinuous RingCat.{w} K J).obj R
  let ψ : R ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} J K).obj T :=
    ((e.sheafCongr J K RingCat.{w}).unitIso.app R).hom
  refine SheafOfModules.pushforwardPushforwardEquivalence
    (J := K) (K := J) (S := T) (R := R) e.symm (𝟙 T) ψ ?_ ?_
  · ext U : 2
    change R.obj.map (e.unitIso.inv.app U.unop).op =
      R.obj.map (e.unitIso.inv.app U.unop).op ≫ 𝟙 _
    rw [Category.comp_id]
  · ext U : 2
    change 𝟙 _ ≫ R.obj.map (e.unitInv.app (e.inverse.obj U.unop)).op ≫
      R.obj.map (e.inverse.map (e.counitInv.app U.unop)).op = 𝟙 _
    rw [Category.id_comp, ← R.obj.map_comp]
    change R.obj.map
      (e.inverse.map (e.counitInv.app U.unop) ≫
        e.unitInv.app (e.inverse.obj U.unop)).op = 𝟙 _
    exact (congrArg (fun f ↦ R.obj.map f.op)
      (e.inverse_counitInv_comp U.unop)).trans (R.obj.map_id _)


end Reindex

section SmallPresentation

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {C₀ D₀ : Type w} [SmallCategory C₀] [SmallCategory D₀]
  (c : C ≌ C₀) (d : D ≌ D₀)
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [F.IsContinuous J K]
  {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R)

abbrev smallPresentationTopology := c.inverse.inducedTopology J

abbrev smallPresentationRing :=
  (c.inverse.sheafPushforwardContinuous RingCat.{w}
    (smallPresentationTopology c (J := J)) J).obj S

abbrev smallPresentationBase := c.inverse ⋙ F ⋙ d.functor

theorem smallPresentationBase_isContinuous :
    (smallPresentationBase c d (F := F)).IsContinuous
      (smallPresentationTopology c (J := J)) (smallPresentationTopology d (J := K)) := by
  letI : (F ⋙ d.functor).IsContinuous J (smallPresentationTopology d (J := K)) :=
    Functor.isContinuous_comp F d.functor J K _
  exact Functor.isContinuous_comp c.inverse (F ⋙ d.functor) _ J _

attribute [local instance] smallPresentationBase_isContinuous

def smallPresentationMap :
    smallPresentationRing c (S := S) ⟶
      ((smallPresentationBase c d (F := F)).sheafPushforwardContinuous RingCat.{w}
        (smallPresentationTopology c (J := J))
        (smallPresentationTopology d (J := K))).obj (smallPresentationRing d (S := R)) :=
  (c.inverse.sheafPushforwardContinuous RingCat.{w}
    (smallPresentationTopology c (J := J)) J).map
      (φ ≫ (F.sheafPushforwardContinuous RingCat.{w} J K).map
        (((d.sheafCongr K (smallPresentationTopology d (J := K)) RingCat.{w}).unitIso.app R).hom))

set_option backward.isDefEq.respectTransparency false in
/-- Specified inverse image on two supplied small presentations. Its objects and maps are
restriction, the proved small-site presheaf pullback, sheafification, and transport back.
No right-adjoint certificate on the original sites is used to select this functor. -/
def pullbackOfSmallPresentation : SheafOfModules.{w} S ⥤ SheafOfModules.{w} R :=
  (reindexEquivalence J c S).functor ⋙
    (forget (smallPresentationRing c (S := S)) ⋙
      PresheafOfModules.pullback.{w} (smallPresentationMap c d φ).hom ⋙
      PresheafOfModules.sheafification.{w}
        (J := smallPresentationTopology d (J := K))
        (R₀ := (smallPresentationRing d (S := R)).obj)
        (R := smallPresentationRing d (S := R)) (𝟙 (smallPresentationRing d (S := R)).obj)) ⋙
    (reindexEquivalence K d R).inverse

set_option backward.isDefEq.respectTransparency false in
/-- The adjunction for the specified inverse image. In particular its unit and counit
are those of the presheaf-pullback/sheafification composite, transported by `c` and `d`. -/
def pullbackOfSmallPresentationAdjunction :
    pullbackOfSmallPresentation c d φ ⊣ pushforward.{w} φ := by
  let E := reindexEquivalence J c S
  let E' := reindexEquivalence K d R
  let P := pushforward.{w} φ
  let P₀ := pushforward.{w} (smallPresentationMap c d φ)
  let comparison : (E'.inverse ⋙ P) ⋙ E.functor ≅ P₀ := Iso.refl _
  exact ((E.toAdjunction.comp (PullbackConstruction.adjunction.{w}
    (smallPresentationMap c d φ))).comp E'.symm.toAdjunction).ofNatIsoRight
      (isoWhiskerRight (isoWhiskerLeft E'.functor comparison.symm) E.inverse ≪≫
        isoWhiskerRight E'.unitIso.symm (P ⋙ E.functor ⋙ E.inverse) ≪≫
        Functor.leftUnitor _ ≪≫ isoWhiskerLeft P E.unitIso.symm ≪≫
        Functor.rightUnitor P)

end SmallPresentation

set_option backward.isDefEq.respectTransparency false in
/-- Continuous pushforward of module sheaves on essentially small sites admits a left adjoint.
The witness is transported from Mathlib's presheaf pullback followed by sheafification. -/
theorem pushforward_isRightAdjoint_of_essentiallySmall
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [EssentiallySmall.{w} C] [EssentiallySmall.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {F : C ⥤ D} [F.IsContinuous J K]
    {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R) :
    (SheafOfModules.pushforward.{w} φ).IsRightAdjoint := by
  let c := equivSmallModel.{w} C
  let d := equivSmallModel.{w} D
  let J₀ := c.inverse.inducedTopology J
  let K₀ := d.inverse.inducedTopology K
  let S₀ := (c.inverse.sheafPushforwardContinuous RingCat.{w} J₀ J).obj S
  let R₀ := (d.inverse.sheafPushforwardContinuous RingCat.{w} K₀ K).obj R
  let ψ : R ⟶ (d.functor.sheafPushforwardContinuous RingCat.{w} K K₀).obj R₀ :=
    ((d.sheafCongr K K₀ RingCat.{w}).unitIso.app R).hom
  letI : (F ⋙ d.functor).IsContinuous J K₀ :=
    Functor.isContinuous_comp F d.functor J K K₀
  let H := c.inverse ⋙ F ⋙ d.functor
  letI : H.IsContinuous J₀ K₀ :=
    Functor.isContinuous_comp c.inverse (F ⋙ d.functor) J₀ J K₀
  let φ₀ : S₀ ⟶ (H.sheafPushforwardContinuous RingCat.{w} J₀ K₀).obj R₀ :=
    (c.inverse.sheafPushforwardContinuous RingCat.{w} J₀ J).map
      (φ ≫ (F.sheafPushforwardContinuous RingCat.{w} J K).map ψ)
  let E := reindexEquivalence J c S
  let E' := reindexEquivalence K d R
  let comparison :
      (E'.inverse ⋙ SheafOfModules.pushforward.{w} φ) ⋙ E.functor ≅
        SheafOfModules.pushforward.{w} φ₀ := by
    exact Iso.refl _
  letI : (SheafOfModules.pushforward.{w} φ₀).IsRightAdjoint := inferInstance
  letI : ((E'.inverse ⋙ SheafOfModules.pushforward.{w} φ) ⋙ E.functor).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso comparison.symm
  letI : (E'.inverse ⋙ SheafOfModules.pushforward.{w} φ).IsRightAdjoint :=
    (Functor.isRightAdjoint_comp_iff_left _ E.functor).mp inferInstance
  exact (Functor.isRightAdjoint_comp_iff_right E'.inverse _).mp inferInstance


/-- A bound on objects and arrows supplies Mathlib's canonical small model. -/
private theorem essentiallySmall_of_univLE
    (C : Type u) [Category.{v} C] [UnivLE.{max u v, w}] :
    EssentiallySmall.{w} C := by
  letI : Small.{w} C :=
    @Small.trans_univLE.{max u v, w, u} C (small_max.{v} C) inferInstance
  letI : LocallySmall.{w} C :=
    ⟨fun U V ↦ @Small.trans_univLE.{max u v, w, v} (U ⟶ V)
      (small_max.{u} (U ⟶ V)) inferInstance⟩
  exact essentiallySmall_of_small_of_locallySmall C

/-- Continuous pushforward of module sheaves is a right adjoint when both sites fit in
 the coefficient universe. -/
theorem pushforward_isRightAdjoint_of_univLE
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [UnivLE.{max u v, w}] [UnivLE.{max u' v', w}]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {F : C ⥤ D} [F.IsContinuous J K]
    {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R) :
    (SheafOfModules.pushforward.{w} φ).IsRightAdjoint := by
  letI : EssentiallySmall.{w} C := essentiallySmall_of_univLE C
  letI : EssentiallySmall.{w} D := essentiallySmall_of_univLE D
  exact pushforward_isRightAdjoint_of_essentiallySmall φ

namespace ChangeOfRings

/-- Restriction of scalars between sheaves of modules on a site bounded by the
coefficient universe admits a left adjoint. -/
instance restrictScalars_isRightAdjoint_of_univLE
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [UnivLE.{max u v, w}] {R S : Sheaf J RingCat.{w}} (α : R ⟶ S) :
    (SheafOfModules.restrictScalars.{w} α).IsRightAdjoint := by
  letI : (SheafOfModules.pushforward.{w} (homOverId α)).IsRightAdjoint :=
    pushforward_isRightAdjoint_of_univLE (homOverId α)
  exact Functor.isRightAdjoint_of_iso (pushforwardIso α)

end ChangeOfRings

end SheafOfModules
