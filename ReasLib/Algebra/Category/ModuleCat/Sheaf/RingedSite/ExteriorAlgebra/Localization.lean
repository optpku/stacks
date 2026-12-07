module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorAlgebra.Over
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Localization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exterior algebras and localization of a ringed site

Restriction to a slice site commutes with the exterior-algebra sheaf functor.  The comparison is
the composite of the topology-free sectionwise comparison and the canonical compatibility of
module sheafification with slice restriction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.ExteriorAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v}) (U : C)
variable [HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
variable [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

/-- 01CF: Restriction to a slice commutes with the exterior-algebra sheaf construction. -/
@[stacks 01CF "exterior algebra and localized restriction"]
noncomputable def overIso (F : ringedSiteModuleCategory J O) :
    (sheaf O F).over U ≅ sheaf (O.over U) (F.over U) :=
  ModuleSheafification.overIso O U (presheaf O F) ≪≫
    (moduleSheafification (O.over U)).mapIso
      (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The localization comparison preserves the degree-one exterior-algebra generator. -/
@[stacks 01CF "localized exterior-algebra generator"]
theorem overIso_hom_ι (F : ringedSiteModuleCategory J O) :
    (SheafOfModules.Hom.over (ι O F) U) ≫ (overIso O U F).hom =
      ι (O.over U) (F.over U) := by
  let e := moduleSheafificationValIso O F
  have hη : moduleSheafificationUnitToVal O F.val = e.inv.val := by
    have h : (moduleSheafificationHomEquiv O F.val F) e.hom = 𝟙 F.val := by
      change (moduleSheafificationHomEquiv O F.val F)
          ((moduleSheafificationHomEquiv O F.val F).symm (𝟙 F.val)) = _
      exact (moduleSheafificationHomEquiv O F.val F).apply_symm_apply _
    haveI : IsIso e.hom.val :=
      ((SheafOfModules.forget _).mapIso e).isIso_hom
    apply (cancel_mono e.hom.val).1
    change _ = (e.inv ≫ e.hom).val
    rw [e.inv_hom_id]
    exact h
  let e' := moduleSheafificationValIso (O.over U) (F.over U)
  have hη' : moduleSheafificationUnitToVal (O.over U) (F.val.over U) =
      e'.inv.val := by
    have h : (moduleSheafificationHomEquiv (O.over U) (F.val.over U) (F.over U)) e'.hom =
        𝟙 (F.val.over U) := by
      change (moduleSheafificationHomEquiv (O.over U) (F.val.over U) (F.over U))
          ((moduleSheafificationHomEquiv (O.over U) (F.val.over U) (F.over U)).symm
            (𝟙 (F.val.over U))) = _
      exact (moduleSheafificationHomEquiv (O.over U) (F.val.over U) (F.over U)).apply_symm_apply _
    haveI : IsIso e'.hom.val :=
      ((SheafOfModules.forget _).mapIso e').isIso_hom
    apply (cancel_mono e'.hom.val).1
    change _ = (e'.inv ≫ e'.hom).val
    rw [e'.inv_hom_id]
    exact h
  apply (SheafOfModules.forget (ringSheaf (J.over U) (O.over U))).map_injective
  change (SheafOfModules.Hom.over (ι O F) U).val ≫
      ((overIso O U F).hom).val = (ι (O.over U) (F.over U)).val
  simp only [ι, overIso, Iso.trans_hom, Functor.mapIso_hom]
  change PresheafOfModules.Hom.over
      (e.inv.val ≫ ((moduleSheafification O).map (presheafι O F)).val) U ≫
      ((ModuleSheafification.overIso O U (presheaf O F)).hom.val ≫
        ((moduleSheafification (O.over U)).map
          (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom).val) =
    e'.inv.val ≫ ((moduleSheafification (O.over U)).map
      (PresheafOfModules.ExteriorAlgebra.ι ((Over.forget U).op ⋙ O.obj)
        (F.val.over U))).val
  have hS :
      PresheafOfModules.Hom.over ((moduleSheafification O).map (presheafι O F)).val U ≫
          (ModuleSheafification.overIso O U (presheaf O F)).hom.val =
        (ModuleSheafification.overIso O U F.val).hom.val ≫
          ((moduleSheafification (O.over U)).map ((presheafι O F).over U)).val := by
    have h := congrArg (fun k => k.val)
      (_root_.SheafOfModules.Localization.ModuleSheafification.overIso_naturality
        (ringSheaf J O) U (presheafι O F))
    change PresheafOfModules.Hom.over ((moduleSheafification O).map
      (presheafι O F)).val U ≫ (ModuleSheafification.overIso O U (presheaf O F)).hom.val =
      (ModuleSheafification.overIso O U F.val).hom.val ≫
        ((moduleSheafification (O.over U)).map ((presheafι O F).over U)).val at h
    exact h
  have hunit := ModuleSheafification.unitToVal_overIso_hom O U F.val
  have hp :
      PresheafOfModules.Hom.over (presheafι O F) U ≫
          (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom =
        PresheafOfModules.ExteriorAlgebra.ι ((Over.forget U).op ⋙ O.obj)
          (F.val.over U) := by
    change PresheafOfModules.Hom.over
        (PresheafOfModules.ExteriorAlgebra.ι O.obj F.val) U ≫
          (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom = _
    exact PresheafOfModules.ExteriorAlgebra.overIso_hom_ι O.obj U F.val
  have hmap :
      ((moduleSheafification (O.over U)).map ((presheafι O F).over U)).val ≫
          ((moduleSheafification (O.over U)).map
            (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom).val =
        ((moduleSheafification (O.over U)).map
          ((presheafι O F).over U ≫
            (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom)).val := by
    exact (congrArg (fun k => k.val)
      ((moduleSheafification (O.over U)).map_comp ((presheafι O F).over U)
        (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom)).symm
  have hover :
      PresheafOfModules.Hom.over
          (e.inv.val ≫ ((moduleSheafification O).map (presheafι O F)).val) U =
        PresheafOfModules.Hom.over e.inv.val U ≫
          PresheafOfModules.Hom.over
            ((moduleSheafification O).map (presheafι O F)).val U := by
    exact (PresheafOfModules.overFunctor (ringSheaf J O).obj U).map_comp _ _
  have hS_assoc :
      PresheafOfModules.Hom.over e.inv.val U ≫
          PresheafOfModules.Hom.over ((moduleSheafification O).map
            (presheafι O F)).val U ≫
            (ModuleSheafification.overIso O U (presheaf O F)).hom.val ≫
              ((moduleSheafification (O.over U)).map
                (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom).val =
        PresheafOfModules.Hom.over e.inv.val U ≫
          (ModuleSheafification.overIso O U F.val).hom.val ≫
            ((moduleSheafification (O.over U)).map ((presheafι O F).over U)).val ≫
              ((moduleSheafification (O.over U)).map
                (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom).val := by
    rw [← Category.assoc
      (PresheafOfModules.Hom.over ((moduleSheafification O).map
        (presheafι O F)).val U)
      (ModuleSheafification.overIso O U (presheaf O F)).hom.val
      (((moduleSheafification (O.over U)).map
        (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom).val), hS]
    simp only [Category.assoc]
  have hunit_assoc :
      PresheafOfModules.Hom.over (moduleSheafificationUnitToVal O F.val) U ≫
          (ModuleSheafification.overIso O U F.val).hom.val ≫
            ((moduleSheafification (O.over U)).map
              (PresheafOfModules.ExteriorAlgebra.ι ((Over.forget U).op ⋙ O.obj) (F.val.over U))).val =
        moduleSheafificationUnitToVal (O.over U) (F.val.over U) ≫
          ((moduleSheafification (O.over U)).map
            (PresheafOfModules.ExteriorAlgebra.ι ((Over.forget U).op ⋙ O.obj) (F.val.over U))).val := by
    rw [← Category.assoc
      (PresheafOfModules.Hom.over (moduleSheafificationUnitToVal O F.val) U)
      (ModuleSheafification.overIso O U F.val).hom.val
      (((moduleSheafification (O.over U)).map
        (PresheafOfModules.ExteriorAlgebra.ι ((Over.forget U).op ⋙ O.obj) (F.val.over U))).val), hunit]
  have hηover :
      PresheafOfModules.Hom.over e.inv.val U =
        PresheafOfModules.Hom.over (moduleSheafificationUnitToVal O F.val) U := by
    rw [hη]
  rw [hover]
  simp only [Category.assoc]
  rw [hS_assoc, hmap, hp, hηover, hunit_assoc, hη']

set_option backward.isDefEq.respectTransparency false in
/-- The inverse exterior-algebra localization comparison carries the degree-one generator on the
 slice back to the restricted global generator. -/
@[stacks 01CF "inverse localized exterior-algebra generator"]
theorem overIso_inv_ι (F : ringedSiteModuleCategory J O) :
    ι (O.over U) (F.over U) ≫ (overIso O U F).inv =
      SheafOfModules.Hom.over (ι O F) U := by
  apply (cancel_mono (overIso O U F).hom).1
  rw [Category.assoc, (overIso O U F).inv_hom_id, Category.comp_id]
  exact (overIso_hom_ι O U F).symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exterior-algebra localization comparison is natural in the module sheaf. -/
@[stacks 01CF "exterior-algebra localization comparison naturality"]
theorem overIso_naturality
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) :
    (functor O ⋙ Localization.restriction O U).map f ≫
        (overIso O U G).hom =
      (overIso O U F).hom ≫
        (Localization.restriction O U ⋙ functor (O.over U)).map f := by
  have hSheafification :
      (functor O ⋙ Localization.restriction O U).map f ≫
          (ModuleSheafification.overIso O U (presheaf O G)).hom =
        (ModuleSheafification.overIso O U (presheaf O F)).hom ≫
          (moduleSheafification (O.over U)).map ((presheafMap O f).over U) :=
    _root_.SheafOfModules.Localization.ModuleSheafification.overIso_naturality
      (ringSheaf J O) U (presheafMap O f)
  have hPresheaf :
      (presheafMap O f).over U ≫
          (PresheafOfModules.ExteriorAlgebra.overIso O.obj U G.val).hom =
        (PresheafOfModules.ExteriorAlgebra.overIso O.obj U F.val).hom ≫
          presheafMap (O.over U) ((Localization.restriction O U).map f) :=
    PresheafOfModules.ExteriorAlgebra.overIso_naturality O.obj U f.val
  have hMap :
      (Localization.restriction O U ⋙ functor (O.over U)).map f =
        (moduleSheafification (O.over U)).map
          (presheafMap (O.over U) ((Localization.restriction O U).map f)) := rfl
  simp only [overIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [hMap, ← Category.assoc, hSheafification, Category.assoc, ← Functor.map_comp,
    hPresheaf, Functor.map_comp, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse exterior-algebra localization comparison is natural in the module sheaf. -/
@[stacks 01CF "inverse naturality of the exterior-algebra localization comparison"]
theorem overIso_inv_naturality
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) :
    (Localization.restriction O U ⋙ functor (O.over U)).map f ≫
        (overIso O U G).inv =
      (overIso O U F).inv ≫
        (functor O ⋙ Localization.restriction O U).map f := by
  apply (Iso.cancel_iso_hom_left (overIso O U F) _ _).mp
  rw [← Category.assoc, ← overIso_naturality O U f]
  simp [Category.assoc]

/-- The forward exterior-algebra localization comparisons form a natural transformation. -/
@[stacks 01CF "forward exterior-algebra localization comparison"]
noncomputable def overNatTrans :
    functor O ⋙ Localization.restriction O U ⟶
      Localization.restriction O U ⋙ functor (O.over U) where
  app F := (overIso O U F).hom
  naturality _ _ f := overIso_naturality O U f

/-- The inverse exterior-algebra localization comparisons form a natural transformation. -/
@[stacks 01CF "inverse exterior-algebra localization comparison"]
noncomputable def overInvNatTrans :
    Localization.restriction O U ⋙ functor (O.over U) ⟶
      functor O ⋙ Localization.restriction O U where
  app F := (overIso O U F).inv
  naturality _ _ f := overIso_inv_naturality O U f

/-- A component of the forward exterior-algebra localization comparison is the forward map of
`overIso`. -/
@[simp, stacks 01CF "forward exterior-algebra localization comparison component"]
theorem overNatTrans_app (F : ringedSiteModuleCategory J O) :
    (overNatTrans O U).app F = (overIso O U F).hom := rfl

/-- A component of the inverse exterior-algebra localization comparison is the inverse map of
`overIso`. -/
@[simp, stacks 01CF "inverse exterior-algebra localization comparison component"]
theorem overInvNatTrans_app (F : ringedSiteModuleCategory J O) :
    (overInvNatTrans O U).app F = (overIso O U F).inv := rfl

/-- The forward exterior-algebra localization comparison followed by its inverse is the identity. -/
@[simp, stacks 01CF "exterior-algebra localization comparison forward-inverse law"]
theorem overNatTrans_hom_inv_id :
    overNatTrans O U ≫ overInvNatTrans O U = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  change (overIso O U F).hom ≫ (overIso O U F).inv = 𝟙 _
  exact (overIso O U F).hom_inv_id

/-- The inverse exterior-algebra localization comparison followed by the forward comparison is
the identity. -/
@[simp, stacks 01CF "exterior-algebra localization comparison inverse-forward law"]
theorem overNatTrans_inv_hom_id :
    overInvNatTrans O U ≫ overNatTrans O U = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  change (overIso O U F).inv ≫ (overIso O U F).hom = 𝟙 _
  exact (overIso O U F).inv_hom_id

/-- Exterior-algebra sheaf formation commutes naturally with restriction to a slice. -/
@[stacks 01CF "natural exterior-algebra localization comparison"]
noncomputable def overNatIso :
    functor O ⋙ Localization.restriction O U ≅
      Localization.restriction O U ⋙ functor (O.over U) where
  hom := overNatTrans O U
  inv := overInvNatTrans O U
  hom_inv_id := overNatTrans_hom_inv_id O U
  inv_hom_id := overNatTrans_inv_hom_id O U

/-- The forward natural transformation of `overNatIso` is explicit. -/
@[simp, stacks 01CF "exterior-algebra localization natural isomorphism hom"]
theorem overNatIso_hom :
    (overNatIso O U).hom = overNatTrans O U := rfl

/-- The inverse natural transformation of `overNatIso` is explicit. -/
@[simp, stacks 01CF "exterior-algebra localization natural isomorphism inverse"]
theorem overNatIso_inv :
    (overNatIso O U).inv = overInvNatTrans O U := rfl

/-- A component of `overNatIso` is the objectwise exterior-algebra localization isomorphism. -/
@[simp, stacks 01CF "exterior-algebra localization natural isomorphism component"]
theorem overNatIso_app (F : ringedSiteModuleCategory J O) :
    (overNatIso O U).app F = overIso O U F := by
  ext
  rfl

/-- The forward component of `overNatIso` is the forward objectwise localization comparison. -/
@[simp, stacks 01CF "exterior-algebra localization natural isomorphism hom component"]
theorem overNatIso_hom_app (F : ringedSiteModuleCategory J O) :
    (overNatIso O U).hom.app F = (overIso O U F).hom := rfl

/-- The inverse component of `overNatIso` is the inverse objectwise localization comparison. -/
@[simp, stacks 01CF "exterior-algebra localization natural isomorphism inverse component"]
theorem overNatIso_inv_app (F : ringedSiteModuleCategory J O) :
    (overNatIso O U).inv.app F = (overIso O U F).inv := rfl

end SheafOfModules.RingedSite.ExteriorAlgebra
