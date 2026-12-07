module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalTransformation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict factorization over a based target

This module contains the target-forgetting and target-overcategory bridges for strict
factorizations of categories over a fixed base.  These constructions concern arbitrary based
categories; groupoid-fibration comparison theorems build on them in a separate module.
-/

@[expose] public section

universe u v uX uX' uX'' uY vX vX' vX'' vY

namespace CategoryTheory

namespace BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {X' : BasedCategory.{vX', uX'} C}
variable {X'' : BasedCategory.{vX'', uX''} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {F : X ⥤ᵇ Y} {f : X' ⥤ᵇ Y} {g : X'' ⥤ᵇ Y}

/-- The underlying functor of a morphism in `Cat/Y` commutes with the projections to `C`. -/
theorem forgetTarget.w
    (h : BasedCategory.ofFunctor g.toFunctor ⥤ᵇ
      BasedCategory.ofFunctor f.toFunctor) :
    h.toFunctor ⋙ X'.p = X''.p := by
  calc
    h.toFunctor ⋙ X'.p = h.toFunctor ⋙ (f.toFunctor ⋙ Y.p) :=
      congrArg (fun q => h.toFunctor ⋙ q) f.w.symm
    _ = (h.toFunctor ⋙ f.toFunctor) ⋙ Y.p := (Functor.assoc _ _ _).symm
    _ = g.toFunctor ⋙ Y.p := congrArg (fun k => k ⋙ Y.p) h.w
    _ = X''.p := g.w
/- Proof strategy: rewrite `X'.p` and `X''.p` using `f.w` and `g.w`; after reassociation,
`h.w` gives the middle equality. -/

/-- Forget a morphism in `Cat/Y` to its underlying morphism in `Cat/C`. The non-Prop functor
component is unchanged; only its compatibility proof is transported along `f.w` and `g.w`. -/
def forgetTarget
    (h : BasedCategory.ofFunctor g.toFunctor ⥤ᵇ
      BasedCategory.ofFunctor f.toFunctor) :
    X'' ⥤ᵇ X' :=
  { toFunctor := h.toFunctor
    w := forgetTarget.w h }

/-- The total functor of a target-forgotten factorization morphism is unchanged. -/
@[simp]
theorem forgetTarget.toFunctor
    (h : BasedCategory.ofFunctor g.toFunctor ⥤ᵇ
      BasedCategory.ofFunctor f.toFunctor) :
    (forgetTarget h).toFunctor = h.toFunctor := by rfl

namespace Factorization

/-- A strict factorization equality induces equality of the underlying functors to `Y.obj`. -/
theorem overTarget.w
    (a : X ⥤ᵇ X') (ha : BasedFunctor.comp a f = F) :
    a.toFunctor ⋙ f.toFunctor = F.toFunctor := by
  exact congrArg BasedFunctor.toFunctor ha
/- Proof strategy: apply `congrArg BasedFunctor.toFunctor` to `ha`. -/

/-- Regard a strict factorization `a ⋙ f = F` as the corresponding morphism in `Cat/Y`.
The functor component is exactly `a.toFunctor`; the factorization equality supplies only the
compatibility field. -/
def overTarget
    (a : X ⥤ᵇ X') (ha : BasedFunctor.comp a f = F) :
    BasedCategory.ofFunctor F.toFunctor ⥤ᵇ
      BasedCategory.ofFunctor f.toFunctor :=
  { toFunctor := a.toFunctor
    w := overTarget.w a ha }

/-- The total functor of the morphism over a factorization target is the total functor of the
factorizing based functor. -/
@[simp]
theorem overTarget.toFunctor
    (a : X ⥤ᵇ X') (ha : BasedFunctor.comp a f = F) :
    (overTarget a ha).toFunctor = a.toFunctor := by rfl

end Factorization

end BasedFunctor

namespace BasedNatTrans

variable {C : Type u} [Category.{v} C]
variable {X' : BasedCategory.{vX', uX'} C}
variable {X'' : BasedCategory.{vX'', uX''} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {f : X' ⥤ᵇ Y} {g : X'' ⥤ᵇ Y}
variable {h k l : BasedCategory.ofFunctor g.toFunctor ⥤ᵇ
  BasedCategory.ofFunctor f.toFunctor}

set_option backward.isDefEq.respectTransparency false in
/-- The total natural transformation of a `2`-morphism in `Cat/Y` is over the
identity after forgetting the target from `Y` to `C`. -/
theorem forgetTarget.overId (eta : h ⟶ k) :
    eqToHom (BasedFunctor.forgetTarget h).w.symm ≫
        Functor.whiskerRight eta.toNatTrans X'.p ≫
          eqToHom (BasedFunctor.forgetTarget k).w =
      𝟙 X''.p := by
  apply NatTrans.ext
  funext x
  letI : f.toFunctor.IsHomLift (𝟙 (g.obj x)) (eta.toNatTrans.app x) :=
    eta.isHomLift' x
  have he := congrArg Y.p.map
    (IsHomLift.fac f.toFunctor (𝟙 (g.obj x)) (eta.toNatTrans.app x))
  have hmap := Functor.congr_hom f.w (eta.toNatTrans.app x)
  change Y.p.map (f.map (eta.toNatTrans.app x)) = _ at hmap
  simp only [Functor.map_comp, Functor.map_id] at he
  rw [hmap] at he
  have he' := congrArg (fun t =>
    eqToHom (g.w_obj x).symm ≫ t ≫ eqToHom (g.w_obj x)) he.symm
  simpa [eqToHom_map, eqToHom_trans, Category.assoc] using he'

/-- Forget a `2`-morphism in `Cat/Y` to its underlying `2`-morphism in
`Cat/C`.  The total natural transformation is unchanged. -/
def forgetTarget (eta : h ⟶ k) :
    BasedFunctor.forgetTarget h ⟶ BasedFunctor.forgetTarget k :=
  BasedNatTrans.ofOverId eta.toNatTrans (forgetTarget.overId eta)

/-- The total natural transformation of a target-forgotten `2`-morphism is unchanged. -/
@[simp]
theorem forgetTarget.toNatTrans (eta : h ⟶ k) :
    (forgetTarget eta).toNatTrans = eta.toNatTrans := by rfl

/-- Target forgetting leaves every total-category component of a `2`-morphism unchanged. -/
@[simp]
theorem forgetTarget.app (eta : h ⟶ k) (x : X''.obj) :
    (forgetTarget eta).toNatTrans.app x = eta.toNatTrans.app x := by rfl

/-- Forgetting the identity `2`-morphism in `Cat/Y` gives the identity
`2`-morphism in `Cat/C`. -/
@[simp]
theorem forgetTarget.id (h : BasedCategory.ofFunctor g.toFunctor ⥤ᵇ
    BasedCategory.ofFunctor f.toFunctor) :
    forgetTarget (𝟙 h) = 𝟙 (BasedFunctor.forgetTarget h) := by
  apply BasedNatTrans.ext
  rfl

/-- Forgetting a vertical composite in `Cat/Y` gives the corresponding
vertical composite in `Cat/C`. -/
@[simp]
theorem forgetTarget.comp (eta : h ⟶ k) (theta : k ⟶ l) :
    forgetTarget (eta ≫ theta) = forgetTarget eta ≫ forgetTarget theta := by
  apply BasedNatTrans.ext
  rfl

end BasedNatTrans

namespace BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X' : BasedCategory.{vX', uX'} C}
variable {X'' : BasedCategory.{vX'', uX''} C}
variable {Y : BasedCategory.{vY, uY} C}

/-- Forgetting the target of a strict factorization is functorial on the
corresponding hom-category. -/
def forgetTarget.functor (f : X' ⥤ᵇ Y) (g : X'' ⥤ᵇ Y) :
    (BasedCategory.ofFunctor g.toFunctor ⥤ᵇ
      BasedCategory.ofFunctor f.toFunctor) ⥤ (X'' ⥤ᵇ X') where
  obj := forgetTarget
  map := BasedNatTrans.forgetTarget
  map_id := BasedNatTrans.forgetTarget.id
  map_comp := BasedNatTrans.forgetTarget.comp

/-- The object action of target forgetting is `BasedFunctor.forgetTarget`. -/
@[simp]
theorem forgetTarget.functor.obj
    (f : X' ⥤ᵇ Y) (g : X'' ⥤ᵇ Y)
    (h : BasedCategory.ofFunctor g.toFunctor ⥤ᵇ
      BasedCategory.ofFunctor f.toFunctor) :
    (forgetTarget.functor f g).obj h = forgetTarget h := by rfl

/-- The morphism action of target forgetting is `BasedNatTrans.forgetTarget`. -/
@[simp]
theorem forgetTarget.functor.map
    (f : X' ⥤ᵇ Y) (g : X'' ⥤ᵇ Y)
    {h k : BasedCategory.ofFunctor g.toFunctor ⥤ᵇ
      BasedCategory.ofFunctor f.toFunctor} (eta : h ⟶ k) :
    (forgetTarget.functor f g).map eta = BasedNatTrans.forgetTarget eta := by rfl

/- Axiom audit: the non-Prop payloads of `forgetTarget` and `Factorization.overTarget` are exactly the
supplied total functors. Their `sorryAx` dependency is confined to the Prop-valued commuting
fields. -/

end BasedFunctor

end CategoryTheory
