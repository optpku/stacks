module

-- The lifted layer supplies both canonical slice models. This leaf owns only the genuine
-- heterogeneous boundary where source and target may have different total-category universes.
public import ReasLib.CategoryTheory.Fibered.Representable.Lifted
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.FullSubbicategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Representable fibred groupoids over a common base

Heterogeneous representability and bridges between fixed-owner and over-base presentations.
-/

@[expose] public section

universe u v w vS wX vX wY vY

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

/-- The canonical down functor from a lifted slice total category to the ordinary slice total
category commutes with their projections to `C`. -/
theorem sliceLiftToSlice.comm (U : C) :
    Cat.TwoULift.down.{max u v, v, w, vS} (Over U) ⋙ (slice U).p =
      (sliceLift.{u, v, w, vS} U).p := by
  rw [slice.p, sliceLift.p]
/- Proof strategy: rewrite `slice.p` and `sliceLift.p`, then reassociate the explicit composite
defining `sliceLift.projection`. -/

/-- Forget the universe lift from `sliceLift U` to the smallest slice fibration `slice U`.
This based functor is the explicit heterogeneous boundary bridge; within a fixed saturated owner,
representability uses `sliceLift U` directly. -/
@[stacks 0046 "universe-forgetting slice bridge"]
def sliceLiftToSlice (U : C) :
    (sliceLift.{u, v, w, vS} U).toBasedCategory ⥤ᵇ
      (slice U).toBasedCategory :=
  BasedFunctor.ofFunctor
    (Cat.TwoULift.down (Over U))
    (sliceLiftToSlice.comm.{u, v, w, vS} U)

/-- The total-category functor of the universe-forgetting slice bridge is the canonical inverse
of mathlib's two-universe lift equivalence. -/
@[simp]
theorem sliceLiftToSlice.toFunctor (U : C) :
    (sliceLiftToSlice.{u, v, w, vS} U).toFunctor =
      Cat.TwoULift.down.{max u v, v, w, vS} (Over U) := rfl
/- Proof strategy: unfold `sliceLiftToSlice` and `BasedFunctor.ofFunctor`. -/

/-- On objects, the universe-forgetting slice bridge is the canonical two-universe down
functor. -/
@[simp]
theorem sliceLiftToSlice.obj (U : C)
    (a : Cat.twoULift.{max u v, v, w, vS} (Over U)) :
    ((sliceLiftToSlice.{u, v, w, vS} U).toFunctor).obj a =
      (Cat.TwoULift.down.{max u v, v, w, vS} (Over U)).obj a := rfl

/-- On morphisms, the universe-forgetting slice bridge is the canonical two-universe down
functor. -/
@[simp]
theorem sliceLiftToSlice.map (U : C)
    {a b : Cat.twoULift.{max u v, v, w, vS} (Over U)} (f : a ⟶ b) :
    ((sliceLiftToSlice.{u, v, w, vS} U).toFunctor).map f =
      (Cat.TwoULift.down.{max u v, v, w, vS} (Over U)).map f := rfl

/-- The canonical two-universe up functor commutes with the ordinary and lifted slice
projections. -/
theorem sliceLiftToSlice.inverse.comm (U : C) :
    Cat.TwoULift.up.{max u v, v, w, vS} (Over U) ⋙
        (sliceLift.{u, v, w, vS} U).p =
      (slice U).p := by
  rw [sliceLift.p, slice.p]
  rfl

/-- The explicit inverse universe bridge from the ordinary slice fibration to its lifted
model. Its total functor is the canonical `Cat.TwoULift.up`. -/
def sliceLiftToSlice.inverse (U : C) :
    (slice U).toBasedCategory ⥤ᵇ
      (sliceLift.{u, v, w, vS} U).toBasedCategory :=
  BasedFunctor.ofFunctor
    (Cat.TwoULift.up (Over U))
    (sliceLiftToSlice.inverse.comm.{u, v, w, vS} U)

/-- The total functor of the explicit inverse slice bridge is the canonical two-universe up
functor. -/
@[simp]
theorem sliceLiftToSlice.inverse.toFunctor (U : C) :
    (sliceLiftToSlice.inverse.{u, v, w, vS} U).toFunctor =
      Cat.TwoULift.up.{max u v, v, w, vS} (Over U) := rfl

/-- On objects, the explicit inverse slice bridge is the canonical two-universe up functor. -/
@[simp]
theorem sliceLiftToSlice.inverse.obj (U : C) (a : Over U) :
    ((sliceLiftToSlice.inverse.{u, v, w, vS} U).toFunctor).obj a =
      (Cat.TwoULift.up.{max u v, v, w, vS} (Over U)).obj a := rfl

/-- On morphisms, the explicit inverse slice bridge is the canonical two-universe up functor. -/
@[simp]
theorem sliceLiftToSlice.inverse.map (U : C) {a b : Over U} (f : a ⟶ b) :
    ((sliceLiftToSlice.inverse.{u, v, w, vS} U).toFunctor).map f =
      (Cat.TwoULift.up.{max u v, v, w, vS} (Over U)).map f := rfl

private theorem basedFunctor_eq_of_hom_of_discreteFibration
    {X : BasedCategory.{vX, wX} C} {Y : BasedCategory.{vY, wY} C}
    [Functor.IsDiscreteFibration Y.p] {F G : X ⥤ᵇ Y} (α : F ⟶ G) : F = G := by
  have components (x : X.obj) :
      ∃ h : F.obj x = G.obj x, α.toNatTrans.app x = eqToHom h := by
    let l₁ : Functor.HomLift Y.p (𝟙 (Y.p.obj (G.obj x))) :=
      ⟨F.obj x, α.toNatTrans.app x, by
        rw [G.w_obj]
        exact α.isHomLift' x⟩
    let l₂ : Functor.HomLift Y.p (𝟙 (Y.p.obj (G.obj x))) :=
      ⟨G.obj x, 𝟙 (G.obj x), inferInstance⟩
    have h : l₁ = l₂ := (Functor.IsDiscreteFibration.homLiftSubsingleton _).elim _ _
    refine ⟨congrArg Functor.HomLift.domain h, ?_⟩
    have hom_eq : ∀ (a b : Functor.HomLift Y.p (𝟙 (Y.p.obj (G.obj x)))) (h : a = b),
        a.hom = eqToHom (congrArg Functor.HomLift.domain h) ≫ b.hom := by
      intro a b h
      cases h
      simp
    simpa [l₁, l₂] using hom_eq l₁ l₂ h
  choose hobj happ using components
  have h : F.toFunctor = G.toFunctor := by
    refine Functor.ext hobj ?_
    intro a b f
    have hn := α.toNatTrans.naturality f
    rw [happ a, happ b] at hn
    calc
      F.map f = (F.map f ≫ eqToHom (hobj b)) ≫ eqToHom (hobj b).symm := by simp [Category.assoc]
      _ = eqToHom (hobj a) ≫ G.map f ≫ eqToHom (hobj b).symm := by
        rw [hn, Category.assoc]
  cases F
  cases G
  cases h
  rfl

/-- The canonical universe-forgetting map from `sliceLift U` to `slice U` is an equivalence over
the base. -/
instance sliceLiftToSlice.isEquivalence (U : C) :
    (sliceLiftToSlice.{u, v, w, vS} U).IsEquivalence := by
  exact BasedFunctor.IsEquivalence.mk'
    (sliceLiftToSlice.inverse.{u, v, w, vS} U)
    (eqToIso (by rfl)) (eqToIso (by rfl))
/- Proof strategy: use `Cat.TwoULift.up (Over U)` as inverse and lift the unit and counit of
`Cat.TwoULift.equiv (Over U)` to vertical based natural isomorphisms. -/

/-- The explicit inverse universe bridge is itself an equivalence over the base. -/
instance sliceLiftToSlice.inverse.isEquivalence (U : C) :
    (sliceLiftToSlice.inverse.{u, v, w, vS} U).IsEquivalence := by
  exact BasedFunctor.IsEquivalence.mk'
    (sliceLiftToSlice.{u, v, w, vS} U)
    (eqToIso (by rfl)) (eqToIso (by rfl))

/-- The generic inverse selected from the equivalence property agrees with the explicit
two-universe up bridge. This lets downstream code use concrete inverse computations without
unfolding a choice. -/
@[simp]
theorem sliceLiftToSlice.inv (U : C) :
    (sliceLiftToSlice.{u, v, w, vS} U).inv =
      sliceLiftToSlice.inverse.{u, v, w, vS} U := by
  letI : Functor.IsDiscreteFibration (sliceLift.{u, v, w, vS} U).p := by
    change Functor.IsDiscreteFibration
      (Cat.TwoULift.down.{max u v, v, w, vS} (Over U) ⋙ Over.forget U)
    infer_instance
  apply basedFunctor_eq_of_hom_of_discreteFibration
  exact BasedCategory.whiskerRight
    (BasedFunctor.counitIso (sliceLiftToSlice.{u, v, w, vS} U)).hom
    (sliceLiftToSlice.inverse.{u, v, w, vS} U)

/-- Heterogeneous-universe presentation of representability. This companion is reserved for
resizing boundaries where the source object and the canonical slice model do not inhabit one
fixed bicategory. The canonical mathematical owner is `IsRepresentable`. -/
@[stacks 0046 "heterogeneous-universe representability"]
def IsRepresentable.OverBase :
    ObjectProperty (FiberedCategoryOver.Groupoids.{u, v, w, vS} C) :=
  fun X ↦
    ∃ (U : C) (j : X.toBasedCategory ⥤ᵇ (slice U).toBasedCategory),
      BasedFunctor.IsEquivalence j

/-- A based equivalence over the base to a canonical slice fibration directly exhibits the
heterogeneous-boundary form of representability. This constructor is for a genuine universe
boundary; same-owner applications should use `IsRepresentable.ofEquivalence`. -/
theorem IsRepresentable.OverBase.ofBasedEquivalence
    {X : FiberedCategoryOver.Groupoids.{u, v, wX, vX} C} {U : C}
    (j : X.toBasedCategory ⥤ᵇ (slice U).toBasedCategory)
    [BasedFunctor.IsEquivalence j] :
    IsRepresentable.OverBase X := by
  exact ⟨U, j, inferInstance⟩

/-- Heterogeneous representability is exactly the existence of a representing object and a
based equivalence to its ordinary slice fibration. -/
theorem IsRepresentable.OverBase.iff_exists_basedEquivalence
    (X : FiberedCategoryOver.Groupoids.{u, v, wX, vX} C) :
    IsRepresentable.OverBase X ↔
      ∃ (U : C) (j : X.toBasedCategory ⥤ᵇ (slice U).toBasedCategory),
        BasedFunctor.IsEquivalence j := Iff.rfl

/-- Eliminate heterogeneous representability into a representing object and an equivalence over
the base to its ordinary slice fibration. -/
theorem IsRepresentable.OverBase.exists_basedEquivalence
    {X : FiberedCategoryOver.Groupoids.{u, v, wX, vX} C}
    (hX : IsRepresentable.OverBase X) :
    ∃ (U : C) (j : X.toBasedCategory ⥤ᵇ (slice U).toBasedCategory),
      BasedFunctor.IsEquivalence j := hX
/- Proof strategy: unfold `IsRepresentable.OverBase`. -/

namespace IsRepresentable

/-- In the ordinary fixed bicategory, the canonical representability property agrees with its
heterogeneous based-functor presentation. -/
theorem iff_overBase
    (X : FiberedCategoryOver.Groupoids C) :
    X.IsRepresentable ↔ IsRepresentable.OverBase X := by
  constructor
  · rintro ⟨U, ⟨e⟩⟩
    exact ⟨U, e.hom.hom, ObjectProperty.FullSubbicategory.hom.isEquivalence e⟩
  · rintro ⟨U, j, hj⟩
    let F : X ⟶ slice U := Bicategory.InducedBicategory.mkHom j
    exact ⟨U, ⟨ObjectProperty.FullSubbicategory.asEquivalenceOf F hj⟩⟩
/- Proof strategy: convert between bicategorical equivalences and quasi-invertible based
functors using `BasedFunctor.isEquivalence_iff_exists_equivalence`. -/

/-- In the ordinary owner, canonical and lifted representability agree. This bridge lets
universe-generic infrastructure specialize without exposing resizing details to applications. -/
theorem iff_lifted
    (X : FiberedCategoryOver.Groupoids C) :
    IsRepresentable X ↔ IsRepresentable.Lifted.{u, v, 0, 0} X := by
  rw [iff_overBase]
  constructor
  · rintro ⟨U, j, hj⟩
    let F : X ⟶ sliceLift.{u, v, 0, 0} U :=
      Bicategory.InducedBicategory.mkHom
        (BasedFunctor.comp j (sliceLiftToSlice.inverse.{u, v, 0, 0} U))
    exact ⟨U, ⟨ObjectProperty.FullSubbicategory.asEquivalenceOf F
      (BasedFunctor.IsEquivalence.comp hj inferInstance)⟩⟩
  · rintro ⟨U, ⟨e⟩⟩
    exact ⟨U, BasedFunctor.comp e.hom.hom (sliceLiftToSlice.{u, v, 0, 0} U),
      BasedFunctor.IsEquivalence.comp
        (ObjectProperty.FullSubbicategory.hom.isEquivalence e) inferInstance⟩
/- Proof strategy: compare both properties through `IsRepresentable.OverBase`. -/

end IsRepresentable

namespace IsRepresentable.Lifted

/-- In a universe-saturated fixed bicategory, lifted representability agrees with the
heterogeneous based-functor presentation. -/
theorem iff_overBase
    (X : FiberedCategoryOver.Groupoids.{u, v,
      max w (max u v), max vS v} C) :
    IsRepresentable.Lifted X ↔ IsRepresentable.OverBase X := by
  constructor
  · rintro ⟨U, ⟨e⟩⟩
    exact ⟨U, BasedFunctor.comp e.hom.hom (sliceLiftToSlice.{u, v, w, vS} U),
      BasedFunctor.IsEquivalence.comp
        (ObjectProperty.FullSubbicategory.hom.isEquivalence e) inferInstance⟩
  · rintro ⟨U, j, hj⟩
    let F : X ⟶ sliceLift.{u, v, w, vS} U :=
      Bicategory.InducedBicategory.mkHom
        (BasedFunctor.comp j (sliceLiftToSlice.inverse.{u, v, w, vS} U))
    exact ⟨U, ⟨ObjectProperty.FullSubbicategory.asEquivalenceOf F
      (BasedFunctor.IsEquivalence.comp hj inferInstance)⟩⟩
/- Proof strategy: convert a bicategorical equivalence to its based forward morphism and compose
with `sliceLiftToSlice`. Conversely, compose a heterogeneous slice presentation with a
quasi-inverse of `sliceLiftToSlice` and package the resulting same-owner data as a bicategorical
equivalence. -/

end IsRepresentable.Lifted

namespace IsRepresentable.OverBase

/-- The heterogeneous representability companion is invariant under a universe-changing
equivalence over the base. -/
theorem iff_of_basedEquivalence
    {X : FiberedCategoryOver.Groupoids.{u, v, wX, vX} C}
    {Y : FiberedCategoryOver.Groupoids.{u, v, wY, vY} C}
    (e : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    [BasedFunctor.IsEquivalence e] :
    IsRepresentable.OverBase X ↔ IsRepresentable.OverBase Y := by
  constructor
  · rintro ⟨U, j, hj⟩
    letI : BasedFunctor.IsEquivalence j := hj
    have hcomp : BasedFunctor.IsEquivalence (BasedFunctor.comp (BasedFunctor.inv e) j) :=
      BasedFunctor.IsEquivalence.comp
        (inferInstance : BasedFunctor.IsEquivalence (BasedFunctor.inv e))
        (inferInstance : BasedFunctor.IsEquivalence j)
    exact ⟨U, BasedFunctor.comp (BasedFunctor.inv e) j, hcomp⟩
  · rintro ⟨U, j, hj⟩
    letI : BasedFunctor.IsEquivalence j := hj
    have hcomp : BasedFunctor.IsEquivalence (BasedFunctor.comp e j) :=
      BasedFunctor.IsEquivalence.comp
        (inferInstance : BasedFunctor.IsEquivalence e)
        (inferInstance : BasedFunctor.IsEquivalence j)
    exact ⟨U, BasedFunctor.comp e j, hcomp⟩
/- Proof strategy: compose a chosen slice presentation with a based quasi-inverse of `e` in one
direction and with `e` in the other, using closure of `BasedFunctor.IsEquivalence` under
composition. -/

end IsRepresentable.OverBase

end FiberedCategoryOver.Groupoids

end CategoryTheory
