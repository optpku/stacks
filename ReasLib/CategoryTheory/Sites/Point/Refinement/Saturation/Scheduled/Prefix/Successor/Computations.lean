module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Successor.Gluing

/-!
# Computations for gluing successor extensions

This file exposes the old-stage, successor-stage, transition, base-leg,
restriction, and realization formulas for `SuccExtension.toDiagram` and
`SuccExtension.toPrefix`.
-/

@[expose] public section

open CategoryTheory Limits

universe u v q r r' z

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation
namespace Stage.Scheduled.OpenPrefix.SuccExtension

variable {C : Type u} [Category.{v} C]
variable {ι : Type r} [Preorder ι]
variable {J : GrothendieckTopology C}
variable {S : ιᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]
variable {P : Cᵒᵖ ⥤ Type q}
variable {x y : (EssentiallySmallFiber.presheafFiber S).obj P}
variable {M : Type z} [LinearOrder M]
variable {A : Stage.{u, v, q, r, r'} (J := J) S P x y}
variable {request : M → A.target.Request J}

variable [SuccOrder (WithTop (WithBot M))]
variable {cut : WithTop (WithBot M)}
variable {D : Stage.Scheduled.OpenPrefix (J := J) A request cut}

namespace underFunctor.obj

/-- The lifted old diagram retains the stage at each old index. -/
@[simp]
theorem right
    (i : {i : WithTop (WithBot M) // i ≤ cut}) :
    ((underFunctor D).obj i).right = D.toDiagram.stage i := by
  rfl

/-- The structure map at an old lifted stage is the corresponding base leg. -/
@[simp]
theorem hom
    (i : {i : WithTop (WithBot M) // i ≤ cut}) :
    ((underFunctor D).obj i).hom = D.toDiagram.fromBase i := by
  rfl

end underFunctor.obj

namespace underHom

/-- Forgetting the based successor morphism gives the supplied stage
transition. -/
@[simp]
theorem right (extension : OpenPrefix.SuccExtension D) :
    extension.underHom.right = extension.hom := by
  rfl

end underHom

namespace toDiagram

/-- The functor of the successor diagram is the explicitly glued stage
functor. -/
@[simp]
theorem functor (extension : OpenPrefix.SuccExtension D)
    (hcut : ¬ IsMax cut) :
    (extension.toDiagram hcut).functor = extension.toFunctor hcut := by
  rfl

end toDiagram

namespace toDiagram.stage

/-- An old node of the successor diagram has the original stage. -/
@[simp]
theorem old (extension : OpenPrefix.SuccExtension D)
    (hcut : ¬ IsMax cut)
    (i : {i : WithTop (WithBot M) // i ≤ cut}) :
    (extension.toDiagram hcut).stage
      ⟨i.1, i.2.trans (Order.le_succ cut)⟩ = D.toDiagram.stage i := by
  exact congrArg (fun X : Under A => X.right)
    (SmallObject.SuccStruct.extendToSucc_obj_eq hcut (underFunctor D)
      extension.underHom i.1 i.2)

/-- The new greatest node of the successor diagram has the extension stage. -/
@[simp]
theorem succ (extension : OpenPrefix.SuccExtension D)
    (hcut : ¬ IsMax cut) :
    (extension.toDiagram hcut).stage ⟨Order.succ cut, le_rfl⟩ =
      extension.stage := by
  exact congrArg (fun X : Under A => X.right)
    (SmallObject.SuccStruct.extendToSucc_obj_succ_eq hcut (underFunctor D)
      extension.underHom)

end toDiagram.stage

namespace toDiagram.hom

/-- Transitions between old nodes are natural with respect to the canonical
old-stage comparisons. -/
@[reassoc]
theorem old (extension : OpenPrefix.SuccExtension D)
    (hcut : ¬ IsMax cut)
    {i k : {i : WithTop (WithBot M) // i ≤ cut}} (hik : i ≤ k) :
    (extension.toDiagram hcut).hom hik ≫ (extension.oldIso hcut k).hom =
      (extension.oldIso hcut i).hom ≫ D.toDiagram.hom hik := by
  exact congrArg ((Under.forget A).map)
      (SmallObject.SuccStruct.extendToSuccObjIso_hom_naturality hcut
        (underFunctor D) extension.underHom i.1 k.1 hik k.2)

/-- The transition from any old node to the successor is the old transition
to the previous maximum followed by the supplied successor transition, up to
the canonical stage comparisons. -/
@[reassoc]
theorem toSucc (extension : OpenPrefix.SuccExtension D)
    (hcut : ¬ IsMax cut)
    (i : {i : WithTop (WithBot M) // i ≤ cut}) :
    (extension.toDiagram hcut).hom
        (i.2.trans (Order.le_succ cut)) ≫ (extension.succIso hcut).hom =
      (extension.oldIso hcut i).hom ≫ D.toDiagram.hom i.2 ≫ extension.hom := by
  let F := SmallObject.SuccStruct.extendToSucc hcut (underFunctor D) extension.underHom
  let i' : Set.Iic (Order.succ cut) :=
    ⟨i.1, i.2.trans (Order.le_succ cut)⟩
  let c' : Set.Iic (Order.succ cut) :=
    ⟨cut, Order.le_succ cut⟩
  let s' : Set.Iic (Order.succ cut) :=
    ⟨Order.succ cut, by simp⟩
  have hmap : F.map (homOfLE (i.2.trans (Order.le_succ cut)) : i' ⟶ s') =
      F.map (homOfLE i.2 : i' ⟶ c') ≫
        F.map (homOfLE (Order.le_succ cut) : c' ⟶ s') := by
    exact (F.map_comp (homOfLE i.2 : i' ⟶ c')
      (homOfLE (Order.le_succ cut) : c' ⟶ s'))
  have hsucc := SmallObject.SuccStruct.extendToSucc_map_le_succ hcut
    (underFunctor D) extension.underHom
  have hold := SmallObject.SuccStruct.extendToSuccObjIso_hom_naturality hcut
    (underFunctor D) extension.underHom i.1 cut i.2 le_rfl
  have h : F.map (homOfLE (i.2.trans (Order.le_succ cut))) ≫
      (SmallObject.SuccStruct.extendToSuccObjSuccIso hcut (underFunctor D)
        extension.underHom).hom =
      (SmallObject.SuccStruct.extendToSuccObjIso hcut (underFunctor D)
        extension.underHom i.1 i.2).hom ≫
      (underFunctor D).map (homOfLE i.2) ≫ extension.underHom := by
    rw [hmap, hsucc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, hold, Category.assoc]
    rfl
  exact congrArg ((Under.forget A).map) h

/-- The transition from the old maximum to the successor is the supplied
successor transition, up to the canonical stage comparisons. -/
@[reassoc]
theorem succ (extension : OpenPrefix.SuccExtension D)
    (hcut : ¬ IsMax cut) :
    (extension.toDiagram hcut).hom (Order.le_succ cut) ≫
        (extension.succIso hcut).hom =
      (extension.oldIso hcut ⟨cut, le_rfl⟩).hom ≫ extension.hom := by
  simpa only [Stage.Diagram.hom, homOfLE_refl, Functor.map_id,
    Category.id_comp] using toSucc extension hcut ⟨cut, le_rfl⟩

end toDiagram.hom

namespace toDiagram.fromBase

/-- At every old node, the successor diagram's base leg is the original base
leg after the canonical stage comparison. -/
@[reassoc]
theorem old (extension : OpenPrefix.SuccExtension D)
    (hcut : ¬ IsMax cut)
    (i : {i : WithTop (WithBot M) // i ≤ cut}) :
    (extension.toDiagram hcut).fromBase
        ⟨i.1, i.2.trans (Order.le_succ cut)⟩ ≫
      (extension.oldIso hcut i).hom = D.toDiagram.fromBase i := by
  exact Under.w (SmallObject.SuccStruct.extendToSuccObjIso hcut
    (underFunctor D) extension.underHom i.1 i.2).hom

/-- At the successor node, the new base leg is the extension base leg after
the canonical stage comparison. -/
@[reassoc]
theorem succ (extension : OpenPrefix.SuccExtension D)
    (hcut : ¬ IsMax cut) :
    (extension.toDiagram hcut).fromBase ⟨Order.succ cut, le_rfl⟩ ≫
      (extension.succIso hcut).hom = extension.fromBase := by
  exact Under.w (SmallObject.SuccStruct.extendToSuccObjSuccIso hcut
    (underFunctor D) extension.underHom).hom

end toDiagram.fromBase

namespace restrictionIso

/-- Each component of the restriction comparison is the corresponding
old-stage comparison. -/
@[simp]
theorem homApp (extension : OpenPrefix.SuccExtension D)
    (hcut : ¬ IsMax cut)
    (i : {i : WithTop (WithBot M) // i ≤ cut}) :
    (extension.restrictionIso hcut).hom.app i =
      (extension.oldIso hcut i).hom := by
  rfl

end restrictionIso

namespace toPrefix

/-- Forgetting the glued successor prefix returns its explicitly assembled
based diagram. -/
@[simp]
theorem toDiagram (extension : OpenPrefix.SuccExtension D)
    (hcut : ¬ IsMax cut) :
    (extension.toPrefix hcut).toDiagram = extension.toDiagram hcut := by
  rfl

end toPrefix

namespace toPrefix.fromBase

/-- At every old node, the glued prefix base leg is the original base leg
after the canonical comparison. -/
@[reassoc]
theorem old (extension : OpenPrefix.SuccExtension D)
    (hcut : ¬ IsMax cut)
    (i : {i : WithTop (WithBot M) // i ≤ cut}) :
    (extension.toPrefix hcut).toDiagram.fromBase
        ⟨i.1, i.2.trans (Order.le_succ cut)⟩ ≫
      (extension.oldIso hcut i).hom = D.toDiagram.fromBase i := by
  exact toDiagram.fromBase.old extension hcut i

/-- At the successor node, the glued prefix base leg is the extension base leg
after the canonical comparison. -/
@[reassoc]
theorem succ (extension : OpenPrefix.SuccExtension D)
    (hcut : ¬ IsMax cut) :
    (extension.toPrefix hcut).toDiagram.fromBase
        ⟨Order.succ cut, le_rfl⟩ ≫ (extension.succIso hcut).hom =
      extension.fromBase := by
  exact toDiagram.fromBase.succ extension hcut

end toPrefix.fromBase

namespace toPrefix

/-- The explicitly glued successor prefix realizes every request required
strictly before each of its nodes. -/
theorem realizesBefore (extension : OpenPrefix.SuccExtension D)
    (hcut : ¬ IsMax cut)
    (i : {j : WithTop (WithBot M) // j ≤ Order.succ cut}) (m : M)
    (hm : ((m : WithBot M) : WithTop (WithBot M)) < i.1) :
    (((extension.toPrefix hcut).toDiagram.fromBase i).mapRequest
      (request m)).is_realized := by
  exact (extension.toPrefix hcut).realizesBefore i m hm

end toPrefix

end Stage.Scheduled.OpenPrefix.SuccExtension
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
