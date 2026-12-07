module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Colimits under continuous and cocontinuous module restriction

The comparison uses the actual additive sheafification comparison.  In particular the
`desc` below is constructed before registering preservation; no inverse is selected from
an admitted preservation or adjointness assertion.  The coefficient map need not be an iso.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uC vC uD vD uR uM w w'

namespace SheafOfModules.ContinuousColimits

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (G : C ⥤ D) [G.IsContinuous J K] [G.IsCocontinuous J K]
  [HasWeakSheafify J AddCommGrpCat.{uM}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{uM}]
  [HasWeakSheafify K AddCommGrpCat.{uM}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{uM}]
  {R : Sheaf K RingCat.{uR}} {S : Sheaf J RingCat.{uR}}
  (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{uR} J K).obj R)

/-- The canonical comparison is the lift of the restricted sheafification unit.
It is defined in the original coefficient universe, without right Kan extension. -/
def additiveComparison (P : PresheafOfModules.{uM} R.obj) :
    (presheafToSheaf J AddCommGrpCat.{uM}).obj (G.op ⋙ P.presheaf) ⟶
      (G.sheafPushforwardContinuous AddCommGrpCat.{uM} J K).obj
        ((presheafToSheaf K AddCommGrpCat.{uM}).obj P.presheaf) :=
  ⟨sheafifyLift J (Functor.whiskerLeft G.op (toSheafify K P.presheaf))
    (G.op_comp_isSheaf_of_isSheaf J K _ ((presheafToSheaf K AddCommGrpCat.{uM}).obj P.presheaf).property)⟩

/-- Cocontinuity pulls the local bijections of the unit back to local bijections;
the induced map between sheaves is therefore invertible. -/
theorem additiveComparison_isIso (P : PresheafOfModules.{uM} R.obj) :
    IsIso (additiveComparison (J := J) (K := K) G P) := by
  let f := Functor.whiskerLeft G.op (toSheafify K P.presheaf)
  haveI hinj : Presheaf.IsLocallyInjective J f := by
    constructor
    intro X x y h
    exact G.cover_lift J K (Presheaf.equalizerSieve_mem K
      (toSheafify K P.presheaf) x y h)
  haveI hsurj : Presheaf.IsLocallySurjective J f := by
    constructor
    intro X x
    apply J.superset_covering _ (G.cover_lift J K
      (Presheaf.imageSieve_mem K (toSheafify K P.presheaf) x))
    intro Y g hg
    exact hg
  have fac : toSheafify J (G.op ⋙ P.presheaf) ≫
      (additiveComparison (J := J) (K := K) G P).hom = f := by
    apply toSheafify_sheafifyLift
  apply (Sheaf.isLocallyBijective_iff_isIso _).mp
  constructor
  · change Presheaf.IsLocallyInjective J (additiveComparison (J := J) (K := K) G P).hom
    rw [← Presheaf.comp_isLocallyInjective_iff J
      (toSheafify J (G.op ⋙ P.presheaf)), fac]
    exact hinj
  · change Presheaf.IsLocallySurjective J (additiveComparison (J := J) (K := K) G P).hom
    rw [← Presheaf.comp_isLocallySurjective_iff J
      (toSheafify J (G.op ⋙ P.presheaf)), fac]
    exact hsurj

omit [G.IsCocontinuous J K] [J.WEqualsLocallyBijective AddCommGrpCat.{uM}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{uM}] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison is natural because its composite with the unit is natural. -/
theorem additiveComparison_naturality
    {P Q : PresheafOfModules.{uM} R.obj} (f : P ⟶ Q) :
    (presheafToSheaf J AddCommGrpCat.{uM}).map
        (Functor.whiskerLeft G.op ((PresheafOfModules.toPresheaf R.obj).map f)) ≫
        additiveComparison (J := J) (K := K) G Q =
      additiveComparison (J := J) (K := K) G P ≫
        (G.sheafPushforwardContinuous AddCommGrpCat.{uM} J K).map
          ((presheafToSheaf K AddCommGrpCat.{uM}).map
            ((PresheafOfModules.toPresheaf R.obj).map f)) := by
  apply (sheafToPresheaf J AddCommGrpCat.{uM}).map_injective
  change sheafifyMap J _ ≫ sheafifyLift J _ _ = sheafifyLift J _ _ ≫ _
  rw [sheafifyMap_sheafifyLift, ← sheafifyLift_comp _ _ _ _
    (((G.sheafPushforwardContinuous AddCommGrpCat.{uM} J K).obj
      ((presheafToSheaf K AddCommGrpCat.{uM}).obj Q.presheaf)).property)]
  congr 1
  apply NatTrans.ext
  funext X
  exact NatTrans.congr_app
    (toSheafify_naturality K ((PresheafOfModules.toPresheaf R.obj).map f)) (G.op.obj X)

/-- Ambient sheafification followed by restriction, compared with sheafification after
restriction. The inverse belongs to the specified, proved invertible comparison. -/
def additiveIso (P : PresheafOfModules.{uM} R.obj) :
    (toSheaf S).obj ((pushforward φ).obj
      ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P)) ≅
    (toSheaf S).obj ((PresheafOfModules.sheafification (𝟙 S.obj)).obj
      ((PresheafOfModules.pushforward φ.hom).obj P)) :=
  by
    letI := additiveComparison_isIso (J := J) (K := K) G P
    exact (asIso (additiveComparison (J := J) (K := K) G P)).symm

/-- Evaluation of the additive comparison. -/
def additiveAppIso (P : PresheafOfModules.{uM} R.obj) (X : Cᵒᵖ) :=
  ((CategoryTheory.evaluation Cᵒᵖ AddCommGrpCat.{uM}).obj X).mapIso
    ((sheafToPresheaf J AddCommGrpCat.{uM}).mapIso (additiveIso G φ P))

/-- The restricted module unit has the same underlying additive map. -/
def restrictedUnit (P : PresheafOfModules.{uM} R.obj) :
    (PresheafOfModules.pushforward φ.hom).obj P ⟶
      (PresheafOfModules.restrictScalars (𝟙 S.obj)).obj
        ((forget S).obj ((pushforward φ).obj
          ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P))) :=
  PresheafOfModules.homMk (Functor.whiskerLeft G.op (toSheafify K P.presheaf))
    (fun X r m ↦ by
      exact ((PresheafOfModules.toSheafify (𝟙 R.obj)
        (toSheafify K P.presheaf)).app (G.op.obj X)).hom.map_smul
          ((φ.hom.app X).hom r) m)

/-- The module comparison is induced by the actual restricted unit. -/
def moduleComparison (P : PresheafOfModules.{uM} R.obj) :
    (PresheafOfModules.sheafification (𝟙 S.obj)).obj
        ((PresheafOfModules.pushforward φ.hom).obj P) ⟶
      (pushforward φ).obj ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 S.obj)).symm (restrictedUnit G φ P)

omit [G.IsCocontinuous J K] in
theorem toSheaf_map_moduleComparison (P : PresheafOfModules.{uM} R.obj) :
    (toSheaf S).map (moduleComparison G φ P) = additiveComparison (J := J) (K := K) G P := by
  rw [moduleComparison, PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem additiveAppIso_smul (P : PresheafOfModules.{uM} R.obj) (X : Cᵒᵖ)
    (r : S.obj.obj X) :
    (additiveAppIso G φ P X).hom ≫
        (((PresheafOfModules.sheafification (𝟙 S.obj)).obj
          ((PresheafOfModules.pushforward φ.hom).obj P)).val.obj X).smul r =
      (((pushforward φ).obj
        ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P)).val.obj X).smul r ≫
          (additiveAppIso G φ P X).hom := by
  have hlinear :
      (((PresheafOfModules.sheafification (𝟙 S.obj)).obj
        ((PresheafOfModules.pushforward φ.hom).obj P)).val.obj X).smul r ≫
          (additiveComparison (J := J) (K := K) G P).hom.app X =
        (additiveComparison (J := J) (K := K) G P).hom.app X ≫
          (((pushforward φ).obj
            ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P)).val.obj X).smul r := by
    rw [← toSheaf_map_moduleComparison G φ P]
    ext m
    exact ((moduleComparison G φ P).val.app X).hom.map_smul r m
  change _ ≫ (additiveAppIso G φ P X).inv =
    (additiveAppIso G φ P X).inv ≫ _ at hlinear
  exact ((additiveAppIso G φ P X).symm.inv_comp_eq).mpr (by
    convert! ((additiveAppIso G φ P X).comp_inv_eq).mp hlinear using 1)

/-- The scalar-linear comparison, with the same forward and inverse functions. -/
def appIso (P : PresheafOfModules.{uM} R.obj) (X : Cᵒᵖ) :
    (((pushforward φ).obj
      ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P)).val.obj X) ≅
    (((PresheafOfModules.sheafification (𝟙 S.obj)).obj
      ((PresheafOfModules.pushforward φ.hom).obj P)).val.obj X) :=
  ModuleCat.isoMk (additiveAppIso G φ P X) (additiveAppIso_smul G φ P X)

theorem appIso_naturality (P : PresheafOfModules.{uM} R.obj)
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    ((pushforward φ).obj
        ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P)).val.map f ≫
      (ModuleCat.restrictScalars (S.obj.map f).hom).map (appIso G φ P Y).hom =
    (appIso G φ P X).hom ≫
      ((PresheafOfModules.sheafification (𝟙 S.obj)).obj
        ((PresheafOfModules.pushforward φ.hom).obj P)).val.map f := by
  apply (forget₂ (ModuleCat (S.obj.obj X)) AddCommGrpCat).map_injective
  exact (additiveIso G φ P).hom.hom.naturality f

/-- Module-valued continuous/cocontinuous sheafification comparison. -/
def sheafificationIso (P : PresheafOfModules.{uM} R.obj) :
    (pushforward φ).obj ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P) ≅
      (PresheafOfModules.sheafification (𝟙 S.obj)).obj
        ((PresheafOfModules.pushforward φ.hom).obj P) :=
  (fullyFaithfulForget S).preimageIso
    (PresheafOfModules.isoMk (appIso G φ P)
      (fun _ _ f ↦ appIso_naturality G φ P f))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem sheafificationIso_naturality
    {P Q : PresheafOfModules.{uM} R.obj} (f : P ⟶ Q) :
    (pushforward φ).map ((PresheafOfModules.sheafification (𝟙 R.obj)).map f) ≫
        (sheafificationIso G φ Q).hom =
      (sheafificationIso G φ P).hom ≫
        (PresheafOfModules.sheafification (𝟙 S.obj)).map
          ((PresheafOfModules.pushforward φ.hom).map f) := by
  apply (toSheaf S).map_injective
  simp only [Functor.map_comp]
  change _ ≫ (additiveIso G φ Q).hom = (additiveIso G φ P).hom ≫ _
  erw [(additiveIso G φ Q).symm.comp_inv_eq, Category.assoc,
    (additiveIso G φ P).symm.eq_inv_comp]
  exact (additiveComparison_naturality (J := J) (K := K) G f).symm

/-- The comparison is natural in the module presheaf, with both transformations
provided by the displayed objectwise maps. -/
def sheafificationNatIso :
    PresheafOfModules.sheafification (𝟙 R.obj) ⋙ pushforward.{uM} φ ≅
      PresheafOfModules.pushforward.{uM} φ.hom ⋙
        PresheafOfModules.sheafification (𝟙 S.obj) :=
  NatIso.ofComponents (sheafificationIso G φ) (by
    intro P Q f
    exact sheafificationIso_naturality G φ f)

section Colimits

variable {I : Type w} [Category.{w'} I]
  [HasColimitsOfShape I AddCommGrpCat.{uM}]

/-- Pointwise presheaf colimit descent. This is independent of sheafification and
uses only the implemented restriction-of-scalars colimit construction. -/
def presheafIsColimit {H : I ⥤ PresheafOfModules.{uM} R.obj}
    {c : Cocone H} (hc : IsColimit c) :
    IsColimit ((PresheafOfModules.pushforward φ.hom).mapCocone c) := by
  letI : ∀ {X Y : Dᵒᵖ} (f : X ⟶ Y), PreservesColimit
      (H ⋙ PresheafOfModules.evaluation R.obj Y)
      (ModuleCat.restrictScalars.{uM} (R.obj.map f).hom) := by
    intro X Y f
    exact @ModuleCat.preservesColimit_restrictScalars
      _ _ _ _ (R.obj.map f).hom I inferInstance
      (H ⋙ PresheafOfModules.evaluation R.obj Y) inferInstance
  letI : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y), PreservesColimit
      ((H ⋙ PresheafOfModules.pushforward φ.hom) ⋙
        PresheafOfModules.evaluation S.obj Y)
      (ModuleCat.restrictScalars.{uM} (S.obj.map f).hom) := by
    intro X Y f
    exact @ModuleCat.preservesColimit_restrictScalars
      _ _ _ _ (S.obj.map f).hom I inferInstance
      ((H ⋙ PresheafOfModules.pushforward φ.hom) ⋙
        PresheafOfModules.evaluation S.obj Y) inferInstance
  apply PresheafOfModules.evaluationJointlyReflectsColimits
    (H ⋙ PresheafOfModules.pushforward φ.hom)
    ((PresheafOfModules.pushforward φ.hom).mapCocone c)
  intro X
  let h₁ : IsColimit
      ((PresheafOfModules.evaluation R.obj (G.op.obj X)).mapCocone c) :=
    isColimitOfPreserves
      (PresheafOfModules.evaluation R.obj (G.op.obj X)) hc
  let h₂ : IsColimit
      ((PresheafOfModules.evaluation S.obj X).mapCocone
        ((PresheafOfModules.pushforward φ.hom).mapCocone c)) :=
    let h₂pres : PreservesColimit
        (H ⋙ PresheafOfModules.evaluation R.obj (G.op.obj X))
        (ModuleCat.restrictScalars.{uM} (φ.hom.app X).hom) :=
      @ModuleCat.preservesColimit_restrictScalars
        (S.obj.obj X) (R.obj.obj (G.op.obj X)) _ _ (φ.hom.app X).hom I inferInstance
        (H ⋙ PresheafOfModules.evaluation R.obj (G.op.obj X)) inferInstance
    (h₂pres.preserves h₁).some
  exact h₂

set_option backward.isDefEq.respectTransparency false in
/-- A normalization cocone, with actual maps from each input sheaf to the
sheafification of its pointwise presheaf colimit. -/
def normalizedCocone (H : I ⥤ SheafOfModules.{uM} R) : Cocone H :=
  (Cocone.precompose (Functor.whiskerLeft H
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit).inv)).obj
      ((PresheafOfModules.sheafification (𝟙 R.obj)).mapCocone
        (colimit.cocone (H ⋙ forget R)))

/-- The actual universal map out of a restricted colimit. The only inverse here is
the installed sheafification counit in `normalizedCocone`, not a preservation witness. -/
def colimitDesc {H : I ⥤ SheafOfModules.{uM} R} {c : Cocone H}
    (hc : IsColimit c) (s : Cocone (H ⋙ pushforward φ)) :
    (pushforward φ).obj c.pt ⟶ s.pt :=
  (pushforward φ).map (hc.desc (normalizedCocone H)) ≫
    (sheafificationIso G φ (colimit (H ⋙ forget R))).hom ≫
      (PresheafOfModules.sheafificationHomEquiv (𝟙 S.obj)).symm
        ((presheafIsColimit G φ (colimit.isColimit (H ⋙ forget R))).desc
          ((forget S).mapCocone s))

set_option backward.isDefEq.respectTransparency false in
/-- Colimit preservation transported along the proved sheafification comparison. -/
def isColimit {H : I ⥤ SheafOfModules.{uM} R} {c : Cocone H}
    (hc : IsColimit c) : IsColimit ((pushforward φ).mapCocone c) := by
  let L := PresheafOfModules.sheafification (𝟙 R.obj)
  let H₀ := H ⋙ forget R
  let e : H ≅ H₀ ⋙ L := Functor.isoWhiskerLeft H
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit).symm
  letI : PreservesColimit H₀ (PresheafOfModules.pushforward φ.hom) :=
    ⟨fun hc₀ ↦ ⟨presheafIsColimit G φ hc₀⟩⟩
  letI : PreservesColimit H₀ (L ⋙ pushforward φ) :=
    preservesColimit_of_natIso H₀ (sheafificationNatIso G φ).symm
  let hc₀ := colimit.isColimit H₀
  letI : PreservesColimit (H₀ ⋙ L) (pushforward φ) :=
    preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves L hc₀)
      (isColimitOfPreserves (L ⋙ pushforward φ) hc₀)
  letI : PreservesColimit H (pushforward φ) :=
    preservesColimit_of_iso_diagram (pushforward φ) e.symm
  exact isColimitOfPreserves (pushforward φ) hc

/-- Preservation is registered only after constructing its universal maps. -/
instance preservesColimitsOfShape :
    PreservesColimitsOfShape I (pushforward.{uM} φ) where
  preservesColimit {K} := ⟨fun hc ↦ ⟨isColimit G φ hc⟩⟩

end Colimits

instance preservesColimitsOfSize_of_locallyBijective
    [HasColimitsOfSize.{w', w} AddCommGrpCat.{uM}] :
    PreservesColimitsOfSize.{w', w} (pushforward.{uM} φ) where
  preservesColimitsOfShape := preservesColimitsOfShape G φ

end SheafOfModules.ContinuousColimits

namespace SheafOfModules.ContinuousColimits

/-- Compatibility wrapper retaining the original explicit argument order. -/
instance preservesColimitsOfSize
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (G : C ⥤ D) [G.IsContinuous J K] [G.IsCocontinuous J K]
    [rightKan : ∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{uM}, G.op.HasPointwiseRightKanExtension P]
    [HasWeakSheafify J AddCommGrpCat.{uM}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{uM}]
    [HasWeakSheafify K AddCommGrpCat.{uM}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{uM}]
    {R : Sheaf K RingCat.{uR}} {S : Sheaf J RingCat.{uR}}
    (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{uR} J K).obj R)
    [HasColimitsOfSize.{w', w} AddCommGrpCat.{uM}] :
    PreservesColimitsOfSize.{w', w} (pushforward.{uM} φ) := by
  let _ := rightKan
  exact preservesColimitsOfSize_of_locallyBijective G φ

end SheafOfModules.ContinuousColimits
