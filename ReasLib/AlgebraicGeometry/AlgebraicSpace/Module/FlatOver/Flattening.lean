module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.Map
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback

/-!
# The flattening functor of a quasi-coherent module on an algebraic space

This module defines the subterminal functor on schemes over an algebraic space `Y` that
records the base changes on which a quasi-coherent module becomes flat over the test scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.Flattening

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
variable (ℱ : X.Modules) [ℱ.IsQuasicoherent]

/-- The pullback `ℱ_T` of `ℱ` to `X ×_Y T`. -/
abbrev baseChange (T : SchemeOver Y) : (baseChangeSpace f T.hom).Modules :=
  baseChangeModule f T.hom ℱ

/-- `baseChange f ℱ T` is module pullback of `ℱ` along `X ×_Y T ⟶ X`. -/
theorem baseChange_eq (T : SchemeOver Y) :
    baseChange f ℱ T = baseChangeModule f T.hom ℱ :=
  rfl

/-- The condition that the pullback of `ℱ` to `X ×_Y T` is flat over `T`. -/
def isFlat (T : SchemeOver Y) : Prop :=
  flatOver (baseChange f ℱ T) (Limits.pullback.snd f T.hom)

/-- Relative flatness after base change is `flatOver` along the second projection. -/
theorem isFlat_iff (T : SchemeOver Y) :
    isFlat f ℱ T ↔
      flatOver (baseChangeModule f T.hom ℱ) (Limits.pullback.snd f T.hom) :=
  Iff.rfl

/-- Relative flatness is unchanged when the module is replaced by an isomorphic module. -/
theorem flatOver_of_moduleIso {X Y : AlgebraicSpace S} {F G : X.Modules}
    (e : F ≅ G) (p : X ⟶ Y) (hF : flatOver F p) : flatOver G p := by
  rw [AlgebraicGeometry.AlgebraicSpace.Modules.flatOver_iff_forall_flatOverAt] at hF ⊢
  intro x
  obtain ⟨sq, u, hx, hflat⟩ := hF x
  refine ⟨sq, u, hx, ?_⟩
  let R := restrictFunctor sq.left.hom ⋙ restrictToScheme sq.left.left
  let e' := R.mapIso e
  change Module.Flat _ _ at hflat ⊢
  exact @Module.Flat.of_linearEquiv _ _ _ _ _ _ _ _ hflat
    (((ModuleCat.restrictScalars (sq.map.left.stalkMap u).hom).mapIso
      ((RingedSpace.stalkModuleFunctor u).mapIso e')).symm.toLinearEquiv)

/-- Flatness after base change is preserved by restriction along a morphism of schemes over `Y`. -/
theorem isFlat_of_hom {T U : SchemeOver Y} (g : T ⟶ U) (h : isFlat f ℱ U) :
    isFlat f ℱ T :=
  by
    have hg : (ofOverFunctor S).map g.left ≫ U.hom = T.hom := by
      exact g.w
    have hp : Limits.pullback.fst f T.hom ≫ f =
        (Limits.pullback.snd f T.hom ≫ (ofOverFunctor S).map g.left) ≫ U.hom := by
      calc
        Limits.pullback.fst f T.hom ≫ f =
            Limits.pullback.snd f T.hom ≫ T.hom :=
          Limits.pullback.condition (f := f) (g := T.hom)
        _ = Limits.pullback.snd f T.hom ≫
            ((ofOverFunctor S).map g.left ≫ U.hom) :=
          congrArg (fun k ↦ Limits.pullback.snd f T.hom ≫ k) hg.symm
        _ = (Limits.pullback.snd f T.hom ≫ (ofOverFunctor S).map g.left) ≫ U.hom := by
          simp only [Category.assoc]
    let p : baseChangeSpace f T.hom ⟶ baseChangeSpace f U.hom :=
      Limits.pullback.lift (Limits.pullback.fst f T.hom)
        (Limits.pullback.snd f T.hom ≫ (ofOverFunctor S).map g.left) hp
    have hp_fst : p ≫ Limits.pullback.fst f U.hom =
        Limits.pullback.fst f T.hom := by
      dsimp [p]
      exact Limits.pullback.lift_fst _ _ _
    have hp_snd : p ≫ Limits.pullback.snd f U.hom =
        Limits.pullback.snd f T.hom ≫ (ofOverFunctor S).map g.left := by
      dsimp [p]
      exact Limits.pullback.lift_snd _ _ _
    have hcart : IsPullback p (Limits.pullback.snd f T.hom)
        (Limits.pullback.snd f U.hom) ((ofOverFunctor S).map g.left) := by
      refine IsPullback.of_isLimit
        (c := PullbackCone.mk p (Limits.pullback.snd f T.hom) hp_snd) ?_
      let lift : ∀ c : PullbackCone (Limits.pullback.snd f U.hom)
          ((ofOverFunctor S).map g.left), c.pt ⟶ baseChangeSpace f T.hom := fun c ↦
        Limits.pullback.lift (c.fst ≫ Limits.pullback.fst f U.hom) c.snd (by
          calc
            (c.fst ≫ Limits.pullback.fst f U.hom) ≫ f =
                c.fst ≫ (Limits.pullback.fst f U.hom ≫ f) := by
                  exact Category.assoc _ _ _
            _ = c.fst ≫ (Limits.pullback.snd f U.hom ≫ U.hom) :=
              congrArg (fun k ↦ c.fst ≫ k)
                (Limits.pullback.condition (f := f) (g := U.hom))
            _ = (c.fst ≫ Limits.pullback.snd f U.hom) ≫ U.hom :=
              (Category.assoc _ _ _).symm
            _ = (c.snd ≫ (ofOverFunctor S).map g.left) ≫ U.hom :=
              congrArg (fun k ↦ k ≫ U.hom) c.condition
            _ = c.snd ≫ ((ofOverFunctor S).map g.left ≫ U.hom) :=
              Category.assoc _ _ _
            _ = c.snd ≫ T.hom :=
              congrArg (fun k ↦ c.snd ≫ k) hg)
      exact PullbackCone.IsLimit.mk hp_snd
        lift
        (fun c ↦ by
          apply Limits.pullback.hom_ext
          · calc
              lift c ≫ p ≫ Limits.pullback.fst f U.hom =
                  lift c ≫ Limits.pullback.fst f T.hom :=
                congrArg (fun k ↦ lift c ≫ k) hp_fst
              _ = c.fst ≫ Limits.pullback.fst f U.hom := by
                dsimp [lift]
                exact Limits.pullback.lift_fst _ _ _
          · calc
              lift c ≫ p ≫ Limits.pullback.snd f U.hom =
                  lift c ≫ (Limits.pullback.snd f T.hom ≫ (ofOverFunctor S).map g.left) :=
                congrArg (fun k ↦ lift c ≫ k) hp_snd
              _ = c.snd ≫ (ofOverFunctor S).map g.left := by
                have hls : lift c ≫ Limits.pullback.snd f T.hom = c.snd := by
                  dsimp [lift]
                  exact Limits.pullback.lift_snd _ _ _
                change lift c ≫
                    (Limits.pullback.snd f T.hom ≫ (ofOverFunctor S).map g.left) =
                  c.snd ≫ (ofOverFunctor S).map g.left
                calc
                  lift c ≫
                      (Limits.pullback.snd f T.hom ≫ (ofOverFunctor S).map g.left) =
                      (lift c ≫ Limits.pullback.snd f T.hom) ≫
                        (ofOverFunctor S).map g.left :=
                    (Category.assoc _ _ _).symm
                  _ = c.snd ≫ (ofOverFunctor S).map g.left :=
                    congrArg (fun k ↦ k ≫ (ofOverFunctor S).map g.left) hls
              _ = c.fst ≫ Limits.pullback.snd f U.hom := c.condition.symm)
        (fun c ↦ Limits.pullback.lift_snd _ _ _)
        (fun c m hm₁ hm₂ ↦ by
          apply Limits.pullback.hom_ext
          · calc
              m ≫ Limits.pullback.fst f T.hom =
                  m ≫ (p ≫ Limits.pullback.fst f U.hom) := congrArg _ hp_fst.symm
              _ = (m ≫ p) ≫ Limits.pullback.fst f U.hom :=
                (Category.assoc _ _ _).symm
              _ = c.fst ≫ Limits.pullback.fst f U.hom :=
                congrArg (fun k ↦ k ≫ Limits.pullback.fst f U.hom) hm₁
              _ = lift c ≫ Limits.pullback.fst f T.hom := by
                dsimp [lift]
                exact (Limits.pullback.lift_fst _ _ _).symm
          · exact hm₂.trans (by
              dsimp [lift]
              exact (Limits.pullback.lift_snd _ _ _).symm))
    have hflatU : flatOver (baseChangeModule f U.hom ℱ)
        (Limits.pullback.snd f U.hom) :=
      (isFlat_iff f ℱ U).mp h
    have hflatT' : flatOver
        ((AlgebraicGeometry.AlgebraicSpace.Modules.pullback p).obj
          (baseChangeModule f U.hom ℱ))
        (Limits.pullback.snd f T.hom) :=
      AlgebraicGeometry.AlgebraicSpace.Modules.flatOver_pullback_of_isPullback
        p (Limits.pullback.snd f T.hom) (Limits.pullback.snd f U.hom)
        ((ofOverFunctor S).map g.left) hcart (baseChangeModule f U.hom ℱ) hflatU
    let eT :
        (AlgebraicGeometry.AlgebraicSpace.Modules.pullback p).obj
            (baseChangeModule f U.hom ℱ) ≅ baseChangeModule f T.hom ℱ :=
      (AlgebraicGeometry.AlgebraicSpace.Modules.pullbackCompIso p
        (Limits.pullback.fst f U.hom)).app ℱ ≪≫ eqToIso (by
          rw [hp_fst]
          change (AlgebraicGeometry.AlgebraicSpace.Modules.pullback
            (Limits.pullback.fst f T.hom)).obj ℱ =
            (AlgebraicGeometry.AlgebraicSpace.Modules.pullback
              (Limits.pullback.fst f T.hom)).obj ℱ
          rfl)
    exact (isFlat_iff f ℱ T).mpr
      (flatOver_of_moduleIso eT (Limits.pullback.snd f T.hom) hflatT')

/-- The subfunctor of the terminal `PUnit` presheaf cut out by flatness after base change. -/
def subfunctor :
    CategoryTheory.Subfunctor ((Functor.const (SchemeOver Y)ᵒᵖ).obj (PUnit : Type u)) where
  obj T := { _x | isFlat f ℱ T.unop }
  map g _ h := isFlat_of_hom f ℱ g.unop h

/-- Membership of the terminal section is exactly flatness after base change. -/
theorem mem_subfunctor (T : SchemeOver Y) :
    PUnit.unit ∈ (subfunctor f ℱ).obj (op T) ↔ isFlat f ℱ T :=
  Iff.rfl

/-- The contravariant subterminal functor recording where `ℱ` becomes flat over a scheme over `Y`. -/
def functor : (SchemeOver Y)ᵒᵖ ⥤ Type u :=
  (subfunctor f ℱ).toFunctor

/-- Every object value of the flattening functor has at most one element. -/
instance functorObjSubsingleton (T : SchemeOver Y) :
    Subsingleton ((functor f ℱ).obj (op T)) :=
  by
    change Subsingleton {x : PUnit // isFlat f ℱ T}
    infer_instance

/-- An object value of the flattening functor is inhabited exactly when the base-changed
module is flat over the test scheme. -/
theorem functor_obj_nonempty_iff (T : SchemeOver Y) :
    Nonempty ((functor f ℱ).obj (op T)) ↔ isFlat f ℱ T :=
  by
    change Nonempty {x : PUnit // isFlat f ℱ T} ↔ isFlat f ℱ T
    rw [nonempty_subtype]
    simp

/-- An object value of the flattening functor is empty exactly when the base-changed module
is not flat over the test scheme. -/
theorem functor_obj_isEmpty_iff (T : SchemeOver Y) :
    IsEmpty ((functor f ℱ).obj (op T)) ↔ ¬ isFlat f ℱ T :=
  by
    change IsEmpty {x : PUnit // isFlat f ℱ T} ↔ ¬ isFlat f ℱ T
    rw [isEmpty_subtype]
    simp

/-- The value at the test scheme with structural morphism `a` is inhabited exactly when
the base-changed module is flat over `T`. -/
theorem functor_obj_nonempty_iff_mk {T : Over S} (a : ofOver T ⟶ Y) :
    Nonempty ((functor f ℱ).obj (op (SchemeOver.mk a))) ↔
      flatOver (baseChangeModule f a ℱ) (Limits.pullback.snd f a) :=
  by
    rw [functor_obj_nonempty_iff, isFlat_iff]
    rfl

/-- The value at the test scheme with structural morphism `a` is empty exactly when
the base-changed module is not flat over `T`. -/
theorem functor_obj_isEmpty_iff_mk {T : Over S} (a : ofOver T ⟶ Y) :
    IsEmpty ((functor f ℱ).obj (op (SchemeOver.mk a))) ↔
      ¬ flatOver (baseChangeModule f a ℱ) (Limits.pullback.snd f a) :=
  by
    rw [functor_obj_isEmpty_iff, isFlat_iff]
    rfl

end AlgebraicGeometry.AlgebraicSpace.Modules.Flattening
