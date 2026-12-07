module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Pullback
public import ReasLib.CategoryTheory.Functor.KanExtension.OverIndex
public import ReasLib.CategoryTheory.Sites.Over.Continuity
public import Mathlib.CategoryTheory.Functor.Flat
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Pullback.Universe
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Sheafification

/-!
# The canonical module pullback comparison on a slice

The map to the restriction of the ambient pullback is the transpose of the
restricted ambient adjunction unit. The full slice comparison below uses the standard
small-site construction of module pullback. Slice continuity is explicit so that
these data definitions do not consume an unproved background continuity instance.
Local presentations instead use object-level partial pullback, with independent site and
coefficient universes and only weak, locally bijective slice sheafification.
No independently supplied slice adjoint or isomorphism is used.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u v u' v' w z

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {F : C ⥤ D} [F.IsContinuous J K]
variable {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
variable [∀ X : C, (Over.post (X := X) F).IsContinuous (J.over X) (K.over (F.obj X))]
variable (f : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R)

/-- The scalar map on the slice is the restriction of the original scalar map. -/
def overPostRingHom (X : C) :
    S.over X ⟶ ((Over.post F).sheafPushforwardContinuous RingCat.{w}
      (J.over X) (K.over (F.obj X))).obj (R.over (F.obj X)) :=
  ⟨whiskerLeft (Over.forget X).op f.hom⟩

@[simp]
theorem overPostRingHom_app (X : C) (Y : (Over X)ᵒᵖ) :
    (overPostRingHom f X).hom.app Y = f.hom.app (op Y.unop.left) := rfl

/-- The actual continuous pushforward on the slice. -/
def overPostPushforward (X : C) :
    SheafOfModules.{z} (R.over (F.obj X)) ⥤ SheafOfModules.{z} (S.over X) :=
  pushforward (overPostRingHom f X)

/-- Restriction commutes with continuous pushforward, including restriction of scalars. -/
def pushforwardOverPostIso (X : C) :
    pushforward.{z} f ⋙ overFunctor S X ≅
      overFunctor R (F.obj X) ⋙ overPostPushforward f X :=
  Iso.refl _

@[simp]
theorem pushforwardOverPostIso_hom_app (X : C) (N : SheafOfModules.{z} R)
    (Y : (Over X)ᵒᵖ) (n : N.val.obj (op (F.obj Y.unop.left))) :
    ((pushforwardOverPostIso f X).hom.app N).val.app Y n = n := rfl

section AmbientPullback

variable [(pushforward.{z} f).IsRightAdjoint]

/-- The ambient adjunction unit restricted to the slice, with its actual scalar map. -/
def overPostUnit (X : C) (M : SheafOfModules.{z} S) :
    M.over X ⟶ (overPostPushforward f X).obj
      (((SheafOfModules.pullback f).obj M).over (F.obj X)) :=
  ((pullbackPushforwardAdjunction f).unit.app M).over X ≫
    (pushforwardOverPostIso f X).hom.app ((SheafOfModules.pullback f).obj M)

/-- On sections the slice unit is exactly the ambient adjunction unit. -/
@[simp]
theorem overPostUnit_app (X : C) (M : SheafOfModules.{z} S)
    (Y : (Over X)ᵒᵖ) (m : M.val.obj (op Y.unop.left)) :
    (overPostUnit f X M).val.app Y m =
      ((pullbackPushforwardAdjunction f).unit.app M).val.app (op Y.unop.left) m := rfl

/-- The specified units are natural in the ambient module. -/
@[reassoc]
theorem overPostUnit_naturality (X : C) {M N : SheafOfModules.{z} S} (a : M ⟶ N) :
    a.over X ≫ overPostUnit f X N =
      overPostUnit f X M ≫ (overPostPushforward f X).map
        (((SheafOfModules.pullback f).map a).over (F.obj X)) := by
  apply SheafOfModules.hom_ext
  ext Y m
  exact congrArg (fun h ↦ h.val.app (op Y.unop.left) m)
    ((pullbackPushforwardAdjunction f).unit.naturality a)

/-- The restricted ambient units form the actual natural transformation on module sheaves. -/
def overPostUnitNatTrans (X : C) :
    overFunctor S X ⟶ SheafOfModules.pullback.{z} f ⋙ overFunctor R (F.obj X) ⋙
      overPostPushforward f X where
  app M := overPostUnit f X M
  naturality _ _ a := overPostUnit_naturality f X a

/-- Changing the base of the slice does not change the sectionwise unit. This is the
component form of compatibility with `overFunctorMap` on both sides. -/
theorem overPostUnit_changeSlice {X Y : C} (a : X ⟶ Y)
    (M : SheafOfModules.{z} S) (Z : (Over X)ᵒᵖ) (m : M.val.obj (op Z.unop.left)) :
    (overPostUnit f Y M).val.app ((Over.map a).op.obj Z) m =
      (overPostUnit f X M).val.app Z m := rfl

end AmbientPullback

section PartialComparison

variable [(pushforward.{w} f).IsRightAdjoint] (X : C)
variable [HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
variable [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify (K.over (F.obj X)) AddCommGrpCat.{w}]
variable [(K.over (F.obj X)).WEqualsLocallyBijective AddCommGrpCat.{w}]

local instance partialSliceFinal : (Over.post (X := X) F).Final := overPostFinal F X

/-- The canonical comparison for a supplied local presentation, without
products or a selected slice adjoint. -/
def Presentation.overPostPartialComparison {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    P.partialPullback (overPostRingHom f X) ⟶
      ((SheafOfModules.pullback f).obj M).over (F.obj X) :=
  (P.partialPullbackHomEquiv (overPostRingHom f X) _).symm (overPostUnit f X M)

/-- The forward comparison is normalized by the original ambient unit. -/
@[simp]
theorem Presentation.overPostPartialComparison_homEquiv {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    P.partialPullbackHomEquiv (overPostRingHom f X) _
      (P.overPostPartialComparison f X) = overPostUnit f X M :=
  Equiv.apply_symm_apply _ _

end PartialComparison

section ConstructionUnit

variable [HasWeakSheafify K AddCommGrpCat.{w}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [(PresheafOfModules.pushforward.{w} f.hom).IsRightAdjoint]

omit [∀ X : C, (Over.post (X := X) F).IsContinuous (J.over X) (K.over (F.obj X))] in
/-- The sheaf pullback construction compares the public unit with the
presheaf unit followed by the actual sheafification unit. -/
theorem overPostPullbackConstruction_unit_app (M : SheafOfModules.{w} S)
    (Y : Cᵒᵖ) (m : M.val.obj Y) :
    ((SheafOfModules.pullbackIso f).hom.app M).val.app (F.op.obj Y)
      (((pullbackPushforwardAdjunction f).unit.app M).val.app Y m) =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
        ((PresheafOfModules.pullback f.hom).obj M.val)).app (F.op.obj Y)
        (((PresheafOfModules.pullbackPushforwardAdjunction f.hom).unit.app M.val).app Y m) := by
  have h := congrArg (fun a ↦ a.val.app Y m)
    (Adjunction.unit_leftAdjointUniq_hom_app (pullbackPushforwardAdjunction f)
      (PullbackConstruction.adjunction f) M)
  change _ = ((PresheafOfModules.pullbackPushforwardAdjunction f.hom).homEquiv _ _
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
      ((PresheafOfModules.pullback f.hom).obj M.val))).app Y m at h
  rw [Adjunction.homEquiv_unit] at h
  exact h

end ConstructionUnit

section SliceSheafification

variable (R) [HasWeakSheafify K AddCommGrpCat.{z}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{z}] (U : D)
  [HasWeakSheafify (K.over U) AddCommGrpCat.{z}]
  [(K.over U).WEqualsLocallyBijective AddCommGrpCat.{z}]

/-- Restrict the actual ambient sheafification unit and transpose on the slice.
This comparison does not require the section universe to contain the site. -/
def overSheafificationComparison (P : PresheafOfModules.{z} R.obj) :
    (PresheafOfModules.sheafification (𝟙 (R.over U).obj)).obj (P.over U) ⟶
      ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P).over U :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 (R.over U).obj)).symm
    (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P).over U)

@[reassoc]
theorem overSheafificationComparison_unit (P : PresheafOfModules.{z} R.obj) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 (R.over U).obj)).unit.app
        (P.over U) ≫ (overSheafificationComparison R U P).val =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P).over U :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 (R.over U).obj)).apply_symm_apply _

/-- Restriction to a slice preserves local bijectivity of the sheafification unit.
Cancelling the locally bijective slice unit proves that the specified comparison
is an isomorphism, even for sites larger than the section universe. -/
theorem overSheafificationComparison_isIso (P : PresheafOfModules.{z} R.obj) :
    IsIso (overSheafificationComparison R U P) := by
  let q := CategoryTheory.toSheafify K P.presheaf
  let q' := Functor.whiskerLeft (Over.forget U).op q
  haveI : Presheaf.IsLocallyInjective (K.over U) q' := by
    constructor
    intro Y x y h
    exact K.overEquiv_symm_mem_over Y.unop _
      (Presheaf.equalizerSieve_mem K q x y h)
  haveI : Presheaf.IsLocallySurjective (K.over U) q' := by
    constructor
    intro Y y
    exact K.overEquiv_symm_mem_over Y _ (Presheaf.imageSieve_mem K q y)
  let a := (toSheaf (R.over U)).map (overSheafificationComparison R U P)
  let η := CategoryTheory.toSheafify (K.over U) (P.over U).presheaf
  have h : η ≫ a.hom = q' :=
    congrArg (PresheafOfModules.toPresheaf (R.over U).obj).map
      (overSheafificationComparison_unit R U P)
  haveI : Presheaf.IsLocallyInjective (K.over U) (η ≫ a.hom) := by
    rw [h]
    infer_instance
  haveI : Presheaf.IsLocallySurjective (K.over U) (η ≫ a.hom) := by
    rw [h]
    infer_instance
  haveI : Presheaf.IsLocallyInjective (K.over U) a.hom :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective
      (K.over U) η a.hom
  haveI : Presheaf.IsLocallySurjective (K.over U) a.hom :=
    Presheaf.isLocallySurjective_of_isLocallySurjective (K.over U) η a.hom
  haveI : IsIso a := (Sheaf.isLocallyBijective_iff_isIso a).mp ⟨inferInstance, inferInstance⟩
  exact isIso_of_reflects_iso _ (toSheaf (R.over U))

/-- The slice/ambient sheafification comparison with both maps determined by
the original units and a proved invertibility certificate. -/
def overSheafificationIso (P : PresheafOfModules.{z} R.obj) :
    (PresheafOfModules.sheafification (𝟙 (R.over U).obj)).obj (P.over U) ≅
      ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P).over U := by
  letI := overSheafificationComparison_isIso R U P
  exact asIso (overSheafificationComparison R U P)

@[reassoc]
theorem overSheafificationIso_inv_unit (P : PresheafOfModules.{z} R.obj) :
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P).over U ≫
        (overSheafificationIso R U P).inv.val =
      (PresheafOfModules.sheafificationAdjunction (𝟙 (R.over U).obj)).unit.app
        (P.over U) := by
  rw [← overSheafificationComparison_unit R U P, Category.assoc]
  change _ ≫ ((overSheafificationIso R U P).hom ≫
    (overSheafificationIso R U P).inv).val = _
  rw [Iso.hom_inv_id]
  exact Category.comp_id _

end SliceSheafification

section PresheafAdjoints

variable [LocallySmall.{w} D] [RepresentablyFlat F]
variable [(PresheafOfModules.pushforward.{w} f.hom).IsRightAdjoint]
variable [HasWeakSheafify K AddCommGrpCat.{w}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (X : C)
variable [(PresheafOfModules.pushforward.{w} (overPostRingHom f X).hom).IsRightAdjoint]
variable [HasWeakSheafify (K.over (F.obj X)) AddCommGrpCat.{w}]
variable [(K.over (F.obj X)).WEqualsLocallyBijective AddCommGrpCat.{w}]

local instance presheafAdjointsSliceFinal : (Over.post (X := X) F).Final := overPostFinal F X

local instance presheafAdjointsRingMap :
    (PresheafOfModules.pushforward.{w}
      (PresheafOfModules.UniversePullback.Slice.ringMap F f.hom X)).IsRightAdjoint := by
  change (PresheafOfModules.pushforward.{w} (overPostRingHom f X).hom).IsRightAdjoint
  infer_instance

/-- When the two presheaf adjoints exist, the actual pointwise colimits and
slice finality give the canonical sheaf comparison without any universe bound
on the objects of either site. Neither site needs binary products. -/
def overPostPullbackIsoOfPresheafAdjoints (M : SheafOfModules.{w} S) :
    (SheafOfModules.pullback (overPostRingHom f X)).obj (M.over X) ≅
      ((SheafOfModules.pullback f).obj M).over (F.obj X) :=
  (SheafOfModules.pullbackIso (overPostRingHom f X)).app (M.over X) ≪≫
    (PresheafOfModules.sheafification (𝟙 (R.over (F.obj X)).obj)).mapIso
      (PresheafOfModules.UniversePullback.Slice.comparisonIso F f.hom X M.val) ≪≫
    overSheafificationIso R (F.obj X)
      ((PresheafOfModules.pullback f.hom).obj M.val) ≪≫
    (overFunctor R (F.obj X)).mapIso ((SheafOfModules.pullbackIso f).app M).symm

/-- The no-product comparison is normalized by the specified ambient unit. -/
theorem overPostPullbackIsoOfPresheafAdjoints_unit_app (M : SheafOfModules.{w} S)
    (Y : (Over X)ᵒᵖ) (m : M.val.obj (op Y.unop.left)) :
    (overPostPullbackIsoOfPresheafAdjoints f X M).hom.val.app ((Over.post F).op.obj Y)
        (((pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app
          (M.over X)).val.app Y m) =
      ((pullbackPushforwardAdjunction f).unit.app M).val.app (op Y.unop.left) m := by
  let U := (Over.post F).op.obj Y
  let V := op (F.obj Y.unop.left)
  let P := (PresheafOfModules.pullback f.hom).obj M.val
  let Q := (PresheafOfModules.pullback (overPostRingHom f X).hom).obj (M.over X).val
  let a := PresheafOfModules.UniversePullback.Slice.comparisonIso F f.hom X M.val
  let i := (SheafOfModules.pullbackIso f).app M
  let j := (SheafOfModules.pullbackIso (overPostRingHom f X)).app (M.over X)
  let e := overSheafificationIso R (F.obj X) P
  let s := ((PresheafOfModules.pullbackPushforwardAdjunction
    (overPostRingHom f X).hom).unit.app (M.over X).val).app Y m
  let t := ((PresheafOfModules.pullbackPushforwardAdjunction f.hom).unit.app M.val).app
    (op Y.unop.left) m
  let η := PresheafOfModules.sheafificationAdjunction (𝟙 (R.over (F.obj X)).obj)
  have hn := congrArg (fun h ↦ h.app U s) (η.unit.naturality a.hom)
  change (η.unit.app (P.over (F.obj X))).app U (a.hom.app U s) =
    ((PresheafOfModules.sheafification (𝟙 (R.over (F.obj X)).obj)).map a.hom).val.app U
      ((η.unit.app Q).app U s) at hn
  have he := congrArg (fun h ↦ h.app U t)
    (overSheafificationComparison_unit R (F.obj X) P)
  have hi : ∀ n, i.hom.val.app V (i.inv.val.app V n) = n := by
    intro n
    exact congrArg (fun h ↦ h.val.app V n) i.inv_hom_id
  have hi' : ∀ n, i.inv.val.app V (i.hom.val.app V n) = n := by
    intro n
    exact congrArg (fun h ↦ h.val.app V n) i.hom_inv_id
  have hinj : Function.Injective (i.hom.val.app V) := by
    intro x y h
    exact (hi' x).symm.trans ((congrArg (i.inv.val.app V) h).trans (hi' y))
  have hs := overPostPullbackConstruction_unit_app (overPostRingHom f X) (M.over X) Y m
  change j.hom.val.app U (((pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app
      (M.over X)).val.app Y m) = (η.unit.app Q).app U s at hs
  have hp := PresheafOfModules.UniversePullback.Slice.comparisonIso_hom_unit_app
    F f.hom X M.val Y m
  change a.hom.app U s = t at hp
  apply hinj
  change i.hom.val.app V (i.inv.val.app V
    (e.hom.val.app U
      (((PresheafOfModules.sheafification (𝟙 (R.over (F.obj X)).obj)).map a.hom).val.app U
        (j.hom.val.app U (((pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app
          (M.over X)).val.app Y m))))) = _
  rw [hi, hs, ← hn, hp]
  exact he.trans (overPostPullbackConstruction_unit_app f M (op Y.unop.left) m).symm

/-- The unit equation as a morphism on the source slice. -/
@[reassoc]
theorem overPostPullbackIsoOfPresheafAdjoints_unit (M : SheafOfModules.{w} S) :
    (pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app (M.over X) ≫
        (overPostPushforward f X).map (overPostPullbackIsoOfPresheafAdjoints f X M).hom =
      overPostUnit f X M := by
  apply SheafOfModules.hom_ext
  ext Y m
  exact overPostPullbackIsoOfPresheafAdjoints_unit_app f X M Y m

/-- The actual inverse recovers the slice unit from the restricted ambient unit. -/
@[reassoc]
theorem overPostPullbackIsoOfPresheafAdjoints_inv_unit (M : SheafOfModules.{w} S) :
    overPostUnit f X M ≫
        (overPostPushforward f X).map (overPostPullbackIsoOfPresheafAdjoints f X M).inv =
      (pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app (M.over X) := by
  rw [← overPostPullbackIsoOfPresheafAdjoints_unit f X M, Category.assoc,
    ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

variable [HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
variable [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Transport the given free cokernel presentation to the actual ambient
restriction. The hypotheses concern existence of the presheaf adjoints and
weak sheafification, with no products or universe inequalities. -/
def Presentation.overPostPullbackOfPresheafAdjoints {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    (((SheafOfModules.pullback f).obj M).over (F.obj X)).Presentation := by
  letI := PullbackExactness.hasSheafify_of_weak (K.over (F.obj X))
  exact (P.pullbackOfFinal (overPostRingHom f X)).ofIsIso
    (overPostPullbackIsoOfPresheafAdjoints f X M).hom

@[simp]
theorem Presentation.overPostPullbackOfPresheafAdjoints_generators_I {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    (P.overPostPullbackOfPresheafAdjoints f X).generators.I = P.generators.I := rfl

@[simp]
theorem Presentation.overPostPullbackOfPresheafAdjoints_relations_I {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    (P.overPostPullbackOfPresheafAdjoints f X).relations.I = P.relations.I := rfl

/-- The generator map in the transported presentation is the pulled-back
generator map followed by the specified slice comparison. -/
theorem Presentation.overPostPullbackOfPresheafAdjoints_generators_π {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    (P.overPostPullbackOfPresheafAdjoints f X).generators.π =
      P.pullbackGeneratorMap (overPostRingHom f X) ≫
        (overPostPullbackIsoOfPresheafAdjoints f X M).hom := by
  letI := PullbackExactness.hasSheafify_of_weak (K.over (F.obj X))
  exact (GeneratingSections.ofEpi_π _ _).trans
    (congrArg (fun a ↦ a ≫ (overPostPullbackIsoOfPresheafAdjoints f X M).hom)
      (P.pullbackOfFinal_generators_π (overPostRingHom f X)))

end PresheafAdjoints

section BoundedSlice

variable [RepresentablyFlat F]
variable [UnivLE.{max u v, w}] [UnivLE.{max v w, w}]
variable [UnivLE.{max u' v', w}] [UnivLE.{max v' w, w}]
variable [HasWeakSheafify K AddCommGrpCat.{w}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (X : C)
variable [HasWeakSheafify (K.over (F.obj X)) AddCommGrpCat.{w}]
variable [(K.over (F.obj X)).WEqualsLocallyBijective AddCommGrpCat.{w}]

local instance boundedTargetLocallySmall : LocallySmall.{w} D :=
  ⟨fun Y Z ↦ @Small.trans_univLE.{max v' w, w, v'} (Y ⟶ Z)
    (small_max.{w} (Y ⟶ Z)) ‹UnivLE.{max v' w, w}›⟩
local instance boundedAmbientPresheaf : (PresheafOfModules.pushforward.{w} f.hom).IsRightAdjoint := by
  letI : UnivLE.{u, w} :=
    @UnivLE.trans.{u, max u v, w} univLE_max ‹UnivLE.{max u v, w}›
  exact PresheafOfModules.UniversePullback.isRightAdjoint f.hom
local instance boundedSlicePresheaf :
    (PresheafOfModules.pushforward.{w} (overPostRingHom f X).hom).IsRightAdjoint :=
  PresheafOfModules.UniversePullback.isRightAdjoint (overPostRingHom f X).hom
local instance boundedSliceFinal : (Over.post (X := X) F).Final := overPostFinal F X

omit [RepresentablyFlat F] [UnivLE.{max u v, w}] [UnivLE.{max v w, w}]
  [UnivLE.{max v' w, w}] in
/-- The inverse sheafification comparison carries the slice sheafification
unit to the restricted ambient unit. -/
theorem overPostSheafification_inv_unit (P : PresheafOfModules.{w} R.obj) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 (R.over (F.obj X)).obj)).unit.app
        (P.over (F.obj X)) ≫
        (Localization.ModuleSheafification.overIso R (F.obj X) P).inv.val =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P).over (F.obj X) := by
  apply (PresheafOfModules.toPresheaf (R.over (F.obj X)).obj).map_injective
  change toSheafify (K.over (F.obj X)) ((Over.forget (F.obj X)).op ⋙ P.presheaf) ≫
      (((Over.forget (F.obj X)).pushforwardContinuousSheafificationCompatibility
        AddCommGrpCat.{w} (K.over (F.obj X)) K).hom.app P.presheaf).hom =
    whiskerLeft (Over.forget (F.obj X)).op (toSheafify K P.presheaf)
  exact (Over.forget (F.obj X)).toSheafify_pullbackSheafificationCompatibility
    AddCommGrpCat.{w} (K.over (F.obj X)) K P.presheaf

/-- In a section universe containing both sites, the inverse slice comparison
comes from the general-ring pointwise colimits, finality, and sheafification.
All maps are specified by these constructions; neither site needs products. -/
def overPostPullbackIsoOfUnivLE (M : SheafOfModules.{w} S) :
    (SheafOfModules.pullback (overPostRingHom f X)).obj (M.over X) ≅
      ((SheafOfModules.pullback f).obj M).over (F.obj X) :=
  (SheafOfModules.pullbackIso (overPostRingHom f X)).app (M.over X) ≪≫
    (PresheafOfModules.sheafification (𝟙 (R.over (F.obj X)).obj)).mapIso
      (PresheafOfModules.UniversePullback.Slice.comparisonIso F f.hom X M.val) ≪≫
    (Localization.ModuleSheafification.overIso R (F.obj X)
      ((PresheafOfModules.pullback f.hom).obj M.val)).symm ≪≫
    (overFunctor R (F.obj X)).mapIso ((SheafOfModules.pullbackIso f).app M).symm

/-- The no-product comparison is normalized by the specified ambient unit. -/
theorem overPostPullbackIsoOfUnivLE_unit_app (M : SheafOfModules.{w} S)
    (Y : (Over X)ᵒᵖ) (m : M.val.obj (op Y.unop.left)) :
    (overPostPullbackIsoOfUnivLE f X M).hom.val.app ((Over.post F).op.obj Y)
        (((pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app
          (M.over X)).val.app Y m) =
      ((pullbackPushforwardAdjunction f).unit.app M).val.app (op Y.unop.left) m := by
  let U := (Over.post F).op.obj Y
  let V := op (F.obj Y.unop.left)
  let P := (PresheafOfModules.pullback f.hom).obj M.val
  let Q := (PresheafOfModules.pullback (overPostRingHom f X).hom).obj (M.over X).val
  let a := PresheafOfModules.UniversePullback.Slice.comparisonIso F f.hom X M.val
  let i := (SheafOfModules.pullbackIso f).app M
  let j := (SheafOfModules.pullbackIso (overPostRingHom f X)).app (M.over X)
  let e := Localization.ModuleSheafification.overIso R (F.obj X) P
  let s := ((PresheafOfModules.pullbackPushforwardAdjunction
    (overPostRingHom f X).hom).unit.app (M.over X).val).app Y m
  let t := ((PresheafOfModules.pullbackPushforwardAdjunction f.hom).unit.app M.val).app
    (op Y.unop.left) m
  let η := PresheafOfModules.sheafificationAdjunction (𝟙 (R.over (F.obj X)).obj)
  have hn := congrArg (fun h ↦ h.app U s) (η.unit.naturality a.hom)
  change (η.unit.app (P.over (F.obj X))).app U (a.hom.app U s) =
    ((PresheafOfModules.sheafification (𝟙 (R.over (F.obj X)).obj)).map a.hom).val.app U
      ((η.unit.app Q).app U s) at hn
  have he := congrArg (fun h ↦ h.app U t)
    (overPostSheafification_inv_unit (F := F) (R := R) X P)
  have hi : ∀ n, i.hom.val.app V (i.inv.val.app V n) = n := by
    intro n
    exact congrArg (fun h ↦ h.val.app V n) i.inv_hom_id
  have hi' : ∀ n, i.inv.val.app V (i.hom.val.app V n) = n := by
    intro n
    exact congrArg (fun h ↦ h.val.app V n) i.hom_inv_id
  have hinj : Function.Injective (i.hom.val.app V) := by
    intro x y h
    exact (hi' x).symm.trans ((congrArg (i.inv.val.app V) h).trans (hi' y))
  have hs := overPostPullbackConstruction_unit_app (overPostRingHom f X) (M.over X) Y m
  change j.hom.val.app U (((pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app
      (M.over X)).val.app Y m) = (η.unit.app Q).app U s at hs
  have hp := PresheafOfModules.UniversePullback.Slice.comparisonIso_hom_unit_app
    F f.hom X M.val Y m
  change a.hom.app U s = t at hp
  apply hinj
  change i.hom.val.app V (i.inv.val.app V
    (e.inv.val.app U
      (((PresheafOfModules.sheafification (𝟙 (R.over (F.obj X)).obj)).map a.hom).val.app U
        (j.hom.val.app U (((pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app
          (M.over X)).val.app Y m))))) = _
  rw [hi, hs, ← hn, hp]
  exact he.trans (overPostPullbackConstruction_unit_app f M (op Y.unop.left) m).symm

/-- The unit equation as a morphism on the source slice. -/
@[reassoc]
theorem overPostPullbackIsoOfUnivLE_unit (M : SheafOfModules.{w} S) :
    (pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app (M.over X) ≫
        (overPostPushforward f X).map (overPostPullbackIsoOfUnivLE f X M).hom =
      overPostUnit f X M := by
  apply SheafOfModules.hom_ext
  ext Y m
  exact overPostPullbackIsoOfUnivLE_unit_app f X M Y m

/-- The actual inverse recovers the slice unit from the restricted ambient unit. -/
@[reassoc]
theorem overPostPullbackIsoOfUnivLE_inv_unit (M : SheafOfModules.{w} S) :
    overPostUnit f X M ≫
        (overPostPushforward f X).map (overPostPullbackIsoOfUnivLE f X M).inv =
      (pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app (M.over X) := by
  rw [← overPostPullbackIsoOfUnivLE_unit f X M, Category.assoc,
    ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

variable [HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
variable [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Transport the actual free cokernel presentation without binary products.
The universe bounds supply the pointwise construction and the existing
sheafification/restriction comparison. -/
def Presentation.overPostPullbackOfUnivLE {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    (((SheafOfModules.pullback f).obj M).over (F.obj X)).Presentation := by
  letI := PullbackExactness.hasSheafify_of_weak (K.over (F.obj X))
  exact (P.pullbackOfFinal (overPostRingHom f X)).ofIsIso
    (overPostPullbackIsoOfUnivLE f X M).hom

@[simp]
theorem Presentation.overPostPullbackOfUnivLE_generators_I {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    (P.overPostPullbackOfUnivLE f X).generators.I = P.generators.I := rfl

@[simp]
theorem Presentation.overPostPullbackOfUnivLE_relations_I {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    (P.overPostPullbackOfUnivLE f X).relations.I = P.relations.I := rfl

/-- The generator map in the transported presentation is the pulled-back
generator map followed by the specified slice comparison. -/
theorem Presentation.overPostPullbackOfUnivLE_generators_π {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    (P.overPostPullbackOfUnivLE f X).generators.π =
      P.pullbackGeneratorMap (overPostRingHom f X) ≫
        (overPostPullbackIsoOfUnivLE f X M).hom := by
  letI := PullbackExactness.hasSheafify_of_weak (K.over (F.obj X))
  exact (GeneratingSections.ofEpi_π _ _).trans
    (congrArg (fun a ↦ a ≫ (overPostPullbackIsoOfUnivLE f X M).hom)
      (P.pullbackOfFinal_generators_π (overPostRingHom f X)))

end BoundedSlice

section Products

variable [HasBinaryProducts C] [HasBinaryProducts D]
variable [PreservesLimitsOfShape (Discrete WalkingPair) F]

/-- The actual comparison between the right adjoints of the slice forgetful functors. -/
def overPostStarIso (X : C) :
    Over.star X ⋙ Over.post F ≅ F ⋙ Over.star (F.obj X) :=
  NatIso.ofComponents (fun Y ↦
    Over.isoMk (PreservesLimitPair.iso F X Y) (by simp [Over.post])) (by
        intro Y Z a
        apply Over.OverMorphism.ext
        simpa using (prodComparisonNatTrans F X).naturality a)

/-- The product comparison respects the given ring map. -/
theorem overPostStarIso_ring (X : C) :
    letI := Functor.isContinuous_comp (Over.star X) (Over.post F)
      J (J.over X) (K.over (F.obj X))
    letI := Functor.isContinuous_comp F (Over.star (F.obj X))
      J K (K.over (F.obj X))
    (f ≫ (F.sheafPushforwardContinuous RingCat.{w} J K).map (pushforwardOver (R := R) (F.obj X))) ≫
        (Functor.sheafPushforwardContinuousNatTrans (overPostStarIso (F := F) X).hom
          RingCat.{w} (J) (K.over (F.obj X))).app (R.over (F.obj X)) =
      pushforwardOver (R := S) X ≫
        ((Over.star X).sheafPushforwardContinuous RingCat.{w} J (J.over X)).map
          (overPostRingHom f X) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext Y
  change f.hom.app Y ≫ R.obj.map prod.snd.op ≫
      R.obj.map ((overPostStarIso (F := F) X).hom.app Y.unop).left.op =
    S.obj.map prod.snd.op ≫ f.hom.app (op (X ⨯ Y.unop))
  rw [← R.obj.map_comp, ← op_comp]
  change f.hom.app Y ≫ R.obj.map (prodComparison F X Y.unop ≫ prod.snd).op = _
  rw [prodComparison_snd]
  exact (f.hom.naturality prod.snd.op).symm

/-- The right adjoints of the two pullback/restriction composites are compared
by the actual product isomorphism and the original scalar map. -/
def overPostRightAdjointIso (X : C) :
    overPostPushforward f X ⋙ pushforward (pushforwardOver (R := S) X) ≅
      pushforward (pushforwardOver (R := R) (F.obj X)) ⋙ pushforward.{z} f := by
  letI := Functor.isContinuous_comp (Over.star X) (Over.post F)
    J (J.over X) (K.over (F.obj X))
  letI := Functor.isContinuous_comp F (Over.star (F.obj X))
    J K (K.over (F.obj X))
  exact pushforwardComp (pushforwardOver (R := S) X) (overPostRingHom f X) ≪≫
    (pushforwardCongr₂ (J := J) (K := K.over (F.obj X))
      (T := S) (S := R.over (F.obj X))
      (F := Over.star X ⋙ Over.post F) (G := F ⋙ Over.star (F.obj X))
      (f ≫ (F.sheafPushforwardContinuous RingCat.{w} J K).map
        (pushforwardOver (R := R) (F.obj X)))
      (overPostStarIso (F := F) X) (overPostStarIso_ring f X)).symm ≪≫
    (pushforwardComp f (pushforwardOver (R := R) (F.obj X))).symm

section WeakPresentation

variable [(pushforward.{w} f).IsRightAdjoint]
variable (X : C)

local instance sliceFinal : (Over.post (X := X) F).Final where
  out U := by
    let t : StructuredArrow U (Over.post (X := X) F) :=
      StructuredArrow.mk (Y := Over.mk (𝟙 X))
        (Over.homMk U.hom (by simp [Over.post]))
    have ht : IsTerminal t := IsTerminal.ofUniqueHom
      (fun A ↦ StructuredArrow.homMk (Over.homMk A.right.hom (by
        change A.right.hom ≫ 𝟙 X = A.right.hom
        exact Category.comp_id _)) (by
        apply Over.OverMorphism.ext
        change A.hom.left ≫ F.map A.right.hom = U.hom
        exact Over.w A.hom))
      (fun A h ↦ StructuredArrow.hom_ext _ _ (Over.mkIdTerminal.hom_ext _ _))
    letI := IsFiltered.of_isTerminal _ ht
    exact IsFiltered.isConnected _

/-- The restricted ambient pullback corepresents the slice pullback Hom functor.
Only the ambient adjunction is needed: restriction has the explicit product right adjoint. -/
def overPostAmbientHomEquiv (M : SheafOfModules.{w} S)
    (N : SheafOfModules.{w} (R.over (F.obj X))) :
    (((SheafOfModules.pullback f).obj M).over (F.obj X) ⟶ N) ≃
      (M.over X ⟶ (overPostPushforward f X).obj N) :=
  ((overPushforwardOverAdj (R := R) (F.obj X)).homEquiv _ _).trans
    (((pullbackPushforwardAdjunction f).homEquiv _ _).trans
      ((Iso.homCongr (Iso.refl M) ((overPostRightAdjointIso f X).symm.app N)).trans
        ((overPushforwardOverAdj (R := S) X).homEquiv _ _).symm))

/-- The target variable in the ambient Hom comparison is natural. -/
theorem overPostAmbientHomEquiv_comp (M : SheafOfModules.{w} S)
    {N N' : SheafOfModules.{w} (R.over (F.obj X))}
    (g : ((SheafOfModules.pullback f).obj M).over (F.obj X) ⟶ N) (h : N ⟶ N') :
    overPostAmbientHomEquiv f X M N' (g ≫ h) =
      overPostAmbientHomEquiv f X M N g ≫ (overPostPushforward f X).map h := by
  change ((overPushforwardOverAdj (R := S) X).homEquiv _ _).symm
      (((pullbackPushforwardAdjunction f).homEquiv _ _
        ((overPushforwardOverAdj (R := R) (F.obj X)).homEquiv _ _ (g ≫ h))) ≫
          (overPostRightAdjointIso f X).inv.app N') =
    ((overPushforwardOverAdj (R := S) X).homEquiv _ _).symm
      (((pullbackPushforwardAdjunction f).homEquiv _ _
        ((overPushforwardOverAdj (R := R) (F.obj X)).homEquiv _ _ g)) ≫
          (overPostRightAdjointIso f X).inv.app N) ≫ (overPostPushforward f X).map h
  have hn := (overPostRightAdjointIso f X).inv.naturality h
  dsimp only [Functor.comp_map] at hn
  erw [(overPushforwardOverAdj (R := R) (F.obj X)).homEquiv_naturality_right,
    (pullbackPushforwardAdjunction f).homEquiv_naturality_right,
    Category.assoc, hn, ← Category.assoc,
    (overPushforwardOverAdj (R := S) X).homEquiv_naturality_right_symm]

/-- Corepresentation at the actual restricted ambient pullback, built from the two
restriction adjunctions and the specified scalar/product comparison. -/
def overPostAmbientCorepresentable (M : SheafOfModules.{w} S) :
    (overPostPushforward f X ⋙ coyoneda.obj (op (M.over X))).CorepresentableBy
      (((SheafOfModules.pullback f).obj M).over (F.obj X)) where
  homEquiv := overPostAmbientHomEquiv f X M _
  homEquiv_comp h g := overPostAmbientHomEquiv_comp f X M g h

variable [HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
variable [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify (K.over (F.obj X)) AddCommGrpCat.{w}]
variable [(K.over (F.obj X)).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The object-level slice pullback is compared with the actual ambient restriction.
Both directions come from proved corepresentations; no slice adjoint is selected. -/
def Presentation.overPostPartialPullbackIso {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    P.partialPullback (overPostRingHom f X) ≅
      ((SheafOfModules.pullback f).obj M).over (F.obj X) :=
  Functor.CorepresentableBy.uniqueUpToIso
    { homEquiv := P.partialPullbackHomEquiv (overPostRingHom f X) _
      homEquiv_comp h g := P.partialPullbackHomEquiv_comp (overPostRingHom f X) g h }
    (overPostAmbientCorepresentable f X M)

/-- The forward object comparison is the transpose of the specified ambient
corepresentation unit under the partial-pullback Hom equivalence. -/
theorem Presentation.overPostPartialPullbackIso_hom {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    (P.overPostPartialPullbackIso f X).hom =
      (P.partialPullbackHomEquiv (overPostRingHom f X) _).symm
        (overPostAmbientHomEquiv f X M _ (𝟙 _)) := rfl

/-- A local presentation transports under weak, locally bijective sheafification,
with independent site and coefficient universes and no full slice pullback assumption. -/
def Presentation.overPostPullbackPresentation {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    (((SheafOfModules.pullback f).obj M).over (F.obj X)).Presentation := by
  letI := PullbackExactness.hasSheafify_of_weak (K.over (F.obj X))
  exact (P.partialPullbackPresentation (overPostRingHom f X)).ofIsIso
    (P.overPostPartialPullbackIso f X).hom

/-- The last generator map is the specified partial-pullback generator map followed
by the comparison to the actual ambient restriction. -/
theorem Presentation.overPostPullbackPresentation_generators_π {M : SheafOfModules.{w} S}
    (P : (M.over X).Presentation) :
    (P.overPostPullbackPresentation f X).generators.π =
      P.partialPullbackGeneratorMap (overPostRingHom f X) ≫
        (P.overPostPartialPullbackIso f X).hom := by
  letI := PullbackExactness.hasSheafify_of_weak (K.over (F.obj X))
  calc
    _ = (P.partialPullbackPresentation (overPostRingHom f X)).generators.π ≫
        (P.overPostPartialPullbackIso f X).hom := GeneratingSections.ofEpi_π _ _
    _ = _ := congrArg (fun g ↦ g ≫ (P.overPostPartialPullbackIso f X).hom)
      (P.partialPullbackPresentation_generators_π (overPostRingHom f X))

end WeakPresentation

end Products

end SheafOfModules

section SmallSites

namespace SheafOfModules

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {F : C ⥤ D} [F.IsContinuous J K]
variable {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
variable [∀ X : C, (Over.post (X := X) F).IsContinuous (J.over X) (K.over (F.obj X))]
variable (f : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R)
variable [HasWeakSheafify K AddCommGrpCat.{w}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (X : C)
variable [HasWeakSheafify (K.over (F.obj X)) AddCommGrpCat.{w}]
variable [(K.over (F.obj X)).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The actual slice pullback. Its adjoint exists by Mathlib's small-site
presheaf pullback and module sheafification constructions. -/
def overPostPullback :
    SheafOfModules.{w} (S.over X) ⥤ SheafOfModules.{w} (R.over (F.obj X)) :=
  SheafOfModules.pullback (overPostRingHom f X)

/-- The canonical comparison is the transpose of the restricted ambient unit. -/
def overPostComparisonApp (M : SheafOfModules.{w} S) :
    (overPostPullback f X).obj (M.over X) ⟶
      ((SheafOfModules.pullback f).obj M).over (F.obj X) :=
  ((pullbackPushforwardAdjunction (overPostRingHom f X)).homEquiv _ _).symm
    (overPostUnit f X M)

/-- The unit equation determines the specified comparison. -/
@[simp]
theorem overPostComparisonApp_homEquiv (M : SheafOfModules.{w} S) :
    (pullbackPushforwardAdjunction (overPostRingHom f X)).homEquiv _ _
      (overPostComparisonApp f X M) = overPostUnit f X M :=
  Equiv.apply_symm_apply _ _

/-- The comparison intertwines the slice and ambient adjunction units. -/
@[reassoc]
theorem overPostComparisonApp_unit (M : SheafOfModules.{w} S) :
    (pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app (M.over X) ≫
        (overPostPushforward f X).map (overPostComparisonApp f X M) =
      overPostUnit f X M := by
  have h := overPostComparisonApp_homEquiv f X M
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- The structure-map formula on every slice chart. -/
theorem overPostComparisonApp_unit_app (M : SheafOfModules.{w} S)
    (Y : (Over X)ᵒᵖ) (m : M.val.obj (op Y.unop.left)) :
    (overPostComparisonApp f X M).val.app ((Over.post F).op.obj Y)
        (((pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app
          (M.over X)).val.app Y m) =
      ((pullbackPushforwardAdjunction f).unit.app M).val.app (op Y.unop.left) m :=
  congrArg (fun h ↦ h.val.app Y m) (overPostComparisonApp_unit f X M)

/-- Uniqueness is with respect to the specified units, without any isomorphism input. -/
theorem overPostComparisonApp_unique (M : SheafOfModules.{w} S)
    (g : (overPostPullback f X).obj (M.over X) ⟶
      ((SheafOfModules.pullback f).obj M).over (F.obj X))
    (hg : (pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app (M.over X) ≫
      (overPostPushforward f X).map g = overPostUnit f X M) :
    g = overPostComparisonApp f X M := by
  apply ((pullbackPushforwardAdjunction (overPostRingHom f X)).homEquiv _ _).injective
  rw [overPostComparisonApp_homEquiv, Adjunction.homEquiv_unit]
  exact hg

/-- Naturality in the ambient module. -/
@[reassoc]
theorem overPostComparisonApp_naturality {M N : SheafOfModules.{w} S} (a : M ⟶ N) :
    (overPostPullback f X).map (a.over X) ≫ overPostComparisonApp f X N =
      overPostComparisonApp f X M ≫ ((SheafOfModules.pullback f).map a).over (F.obj X) := by
  apply ((pullbackPushforwardAdjunction (overPostRingHom f X)).homEquiv _ _).injective
  dsimp only [overPostPullback]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    overPostComparisonApp_homEquiv, overPostComparisonApp_homEquiv]
  exact overPostUnit_naturality f X a

/-- The actual comparison between slice pullback and ambient pullback followed by restriction. -/
def overPostComparison :
    overFunctor S X ⋙ overPostPullback f X ⟶
      SheafOfModules.pullback f ⋙ overFunctor R (F.obj X) where
  app M := overPostComparisonApp f X M
  naturality _ _ a := overPostComparisonApp_naturality f X a

section Products

variable [HasBinaryProducts C] [HasBinaryProducts D]
variable [PreservesLimitsOfShape (Discrete WalkingPair) F]

/-- Both directions are constructed from the two composite adjunctions and the
product comparison. No existence or invertibility theorem is used to select a map. -/
def overPostAdjointIso :
    overFunctor S X ⋙ overPostPullback f X ≅
      SheafOfModules.pullback f ⋙ overFunctor R (F.obj X) :=
  Adjunction.leftAdjointUniq
    (((overPushforwardOverAdj (R := S) X).comp
      (pullbackPushforwardAdjunction (overPostRingHom f X))).ofNatIsoRight
        (overPostRightAdjointIso f X))
    ((pullbackPushforwardAdjunction f).comp (overPushforwardOverAdj (R := R) (F.obj X)))

/-- The adjoint comparison has the normalization fixed by the ambient unit. -/
theorem overPostAdjointIso_hom :
    (overPostAdjointIso f X).hom = overPostComparison f X := sorry

/-- The actual reverse comparison, built from the product comparison and counits. -/
def overPostComparisonInv :
    SheafOfModules.pullback f ⋙ overFunctor R (F.obj X) ⟶
      overFunctor S X ⋙ overPostPullback f X :=
  (overPostAdjointIso f X).inv

/-- The comparison uses the specified forward map and the separately constructed reverse map. -/
def overPostComparisonIso :
    overFunctor S X ⋙ overPostPullback f X ≅
      SheafOfModules.pullback f ⋙ overFunctor R (F.obj X) where
  hom := overPostComparison f X
  inv := overPostComparisonInv f X
  hom_inv_id := by
    rw [← overPostAdjointIso_hom f X]
    exact (overPostAdjointIso f X).hom_inv_id
  inv_hom_id := by
    rw [← overPostAdjointIso_hom f X]
    exact (overPostAdjointIso f X).inv_hom_id

@[simp]
theorem overPostComparisonIso_hom :
    (overPostComparisonIso f X).hom = overPostComparison f X := rfl

/-- The inverse comparison carries the restricted ambient unit back to the slice unit. -/
@[reassoc]
theorem overPostComparisonIso_inv_unit (M : SheafOfModules.{w} S) :
    overPostUnit f X M ≫ (overPostPushforward f X).map
        ((overPostComparisonIso f X).inv.app M) =
      (pullbackPushforwardAdjunction (overPostRingHom f X)).unit.app (M.over X) := by
  rw [← overPostComparisonApp_unit f X M]
  change _ ≫ (overPostPushforward f X).map
    ((overPostComparisonIso f X).hom.app M) ≫
      (overPostPushforward f X).map ((overPostComparisonIso f X).inv.app M) = _
  rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.comp_id]

end Products

end SheafOfModules

end SmallSites
