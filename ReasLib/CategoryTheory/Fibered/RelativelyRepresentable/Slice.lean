module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.BaseChange
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.FullyFaithful
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Iso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Equivalence

/-!
# Relative representability of canonical slice maps

Canonical slice maps are relatively representable when the base category has
pullbacks, and their slice base changes are representable.
-/

@[expose] public section

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CategoryTheory.FiberedCategoryOver.Groupoids.relativelyRepresentable

open scoped Bicategory

section ChangeTest

open BasedCategory BasedCategory.PseudoPullback

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids C} (F : X ⟶ Y)
variable {U : C} {G H : slice U ⟶ Y} (e : G ≅ H)

/-- Changing only the test leg retains both components and composes the
stored comparison with the inverse of the supplied test isomorphism. -/
def baseChangeTestObj (a : (baseChange F G).total) : (baseChange F H).total :=
  PseudoPullback.mk _ _ (baseObj a)
    { fst := (fiberObj a).fst
      snd := (fiberObj a).snd
      iso := ((BasedNatIso.fiber (toBasedFunctorIso e) (baseObj a)).app
        (fiberObj a).fst).symm ≪≫ (fiberObj a).iso }

private theorem baseChangeTestMap_comm {a b : (baseChange F G).total} (k : a ⟶ b) :
    CommSq ((toBasedFunctor H).map (fstMap (F := toBasedFunctor G) (G := toBasedFunctor F) k))
      (comparison (baseChangeTestObj F e a)) (comparison (baseChangeTestObj F e b))
      ((toBasedFunctor F).map (sndMap (F := toBasedFunctor G) (G := toBasedFunctor F) k)) := by
  constructor
  change H.hom.map (fstMap (F := toBasedFunctor G) (G := toBasedFunctor F) k) ≫ (e.inv.hom.app (fstObj b) ≫ comparison b) =
    (e.inv.hom.app (fstObj a) ≫ comparison a) ≫ F.hom.map (sndMap (F := toBasedFunctor G) (G := toBasedFunctor F) k)
  rw [← Category.assoc, e.inv.hom.naturality]
  simpa only [Category.assoc] using congrArg
    (fun z ↦ e.inv.hom.app (fstObj a) ≫ z) (PseudoPullback.comm k).w

def baseChangeTestMap : (baseChange F G).toBasedCategory ⥤ᵇ
    (baseChange F H).toBasedCategory where
  obj := baseChangeTestObj F e
  map k := PseudoPullback.Hom.mk (baseMap (F := toBasedFunctor G) (G := toBasedFunctor F) k) (fstMap (F := toBasedFunctor G) (G := toBasedFunctor F) k)
    (PseudoPullback.fstMap.isHomLift k) (sndMap (F := toBasedFunctor G) (G := toBasedFunctor F) k)
    (PseudoPullback.sndMap.isHomLift k) (baseChangeTestMap_comm F e k)
  map_id _ := by apply PseudoPullback.hom_ext <;> rfl
  map_comp _ _ := by apply PseudoPullback.hom_ext <;> rfl
  w := rfl

private def baseChangeTestUnitApp (a : (baseChange F G).total) :
    a ≅ (BasedFunctor.comp (baseChangeTestMap F e) (baseChangeTestMap F e.symm)).obj a :=
  PseudoPullback.mkIso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (IsHomLift.id (fiberObj a).fst.2) (IsHomLift.id (fiberObj a).snd.2)
    ⟨by
      change G.hom.map (𝟙 _) ≫
        (e.hom.hom.app (fstObj a) ≫ (e.inv.hom.app (fstObj a) ≫ comparison a)) =
        comparison a ≫ F.hom.map (𝟙 _)
      have h := congrArg (fun k ↦ k.hom.app (fstObj a)) e.hom_inv_id
      change e.hom.hom.app (fstObj a) ≫ e.inv.hom.app (fstObj a) = 𝟙 _ at h
      simp only [Functor.map_id, Category.id_comp, Category.comp_id]
      rw [← Category.assoc, h, Category.id_comp]⟩

private def baseChangeTestUnit : BasedFunctor.id _ ≅
    BasedFunctor.comp (baseChangeTestMap F e) (baseChangeTestMap F e.symm) :=
  BasedNatIso.ofComponents (baseChangeTestUnitApp F e)
    (by
      intro a b k
      apply PseudoPullback.hom_ext
      · change fstMap (F := toBasedFunctor G) (G := toBasedFunctor F) k ≫ 𝟙 _ = 𝟙 _ ≫ fstMap (F := toBasedFunctor G) (G := toBasedFunctor F) k
        simp
      · change sndMap (F := toBasedFunctor G) (G := toBasedFunctor F) k ≫ 𝟙 _ = 𝟙 _ ≫ sndMap (F := toBasedFunctor G) (G := toBasedFunctor F) k
        simp)
    (by
      intro a
      apply IsHomLift.of_fac _ _ _ rfl rfl
      change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp)

/-- The test-isomorphism comparison has an explicit inverse obtained from the
inverse test isomorphism. In particular, it is an equivalence over `Over U`. -/
def baseChangeTestComparison : BasedFunctor.QuasiInverse (baseChangeTestMap F e) where
  inverse := baseChangeTestMap F e.symm
  unitIso := baseChangeTestUnit F e
  counitIso := (baseChangeTestUnit F e.symm).symm

end ChangeTest

/- Explicit comparison of the base change of two canonical slice maps with
its ordinary fibre product. The model lies over the test slice, so its projection
is retained, rather than just its absolute equivalence class. -/
namespace overMapPullback

open Limits BasedCategory
open BasedCategory.PseudoPullback

variable {C : Type u} [Category.{v} C] {X Y U : C}
variable (f : X ⟶ Y) (g : U ⟶ Y) [HasPullback g f]

/-- The actual fibre product, with its projection to the test object. -/
abbrev model : Over U := Over.mk (pullback.fst g f)

/-- The canonical base change, with its projection to the test slice. -/
abbrev apex := baseChange (FiberedCategoryOver.Groupoids.overMap f)
  (FiberedCategoryOver.Groupoids.overMap g)

/-- The two arrows carried by a pseudo-pullback object induce its canonical
arrow to the ordinary fibre product. -/
def leg (a : (apex f g).total) : fstObj a ⟶ model f g :=
  Over.homMk
    (pullback.lift (fstObj a).hom
      ((comparisonIsoApp a).hom.left ≫ (sndObj a).hom)
      (by
        have h := (Over.w (comparisonIsoApp a).hom).symm
        change (fstObj a).hom ≫ g =
          (comparisonIsoApp a).hom.left ≫ ((sndObj a).hom ≫ f) at h
        simpa only [Category.assoc] using h))
    (pullback.lift_fst _ _ _)

@[simp]
theorem leg_fst (a : (apex f g).total) :
    (leg f g a).left ≫ pullback.fst g f = (fstObj a).hom :=
  by
    change pullback.lift _ _ _ ≫ pullback.fst g f = _
    exact pullback.lift_fst _ _ _

@[simp]
theorem leg_snd (a : (apex f g).total) :
    (leg f g a).left ≫ pullback.snd g f =
      (comparisonIsoApp a).hom.left ≫ (sndObj a).hom :=
  by
    change pullback.lift _ _ _ ≫ pullback.snd g f = _
    exact pullback.lift_snd _ _ _

private theorem leg_naturality {a b : (apex f g).total} (k : a ⟶ b) :
    fstMap k ≫ leg f g b = leg f g a := by
  apply Over.OverMorphism.ext
  change (fstMap k).left ≫ (leg f g b).left = (leg f g a).left
  apply pullback.hom_ext
  · rw [Category.assoc, leg_fst, leg_fst]
    exact Over.w (fstMap k)
  · have h := congrArg (fun z ↦ z.left) (PseudoPullback.comm k).w
    change (fstMap k).left ≫ (comparisonIsoApp b).hom.left =
      (comparisonIsoApp a).hom.left ≫ (sndMap k).left at h
    rw [Category.assoc, leg_snd, leg_snd, ← Category.assoc, h, Category.assoc]
    exact congrArg ((comparisonIsoApp a).hom.left ≫ ·) (Over.w (sndMap k))

/-- The comparison to the slice over the fibre product keeps the first slice
component on both objects and morphisms. -/
def forward : (apex f g).toBasedCategory ⥤ᵇ (slice (model f g)).toBasedCategory where
  obj a := Over.mk (leg f g a)
  map k := Over.homMk (fstMap k) (leg_naturality f g k)
  map_id _ := by apply Over.OverMorphism.ext; rfl
  map_comp _ _ := by apply Over.OverMorphism.ext; rfl
  w := rfl

private theorem backward_condition (a : Over (model f g)) :
    (𝟙 a.left.left) ≫ ((a.hom.left ≫ pullback.snd g f) ≫ f) = a.left.hom ≫ g := by
  simp only [Category.id_comp]
  rw [Category.assoc, ← pullback.condition (f := g) (g := f), ← Category.assoc]
  have h := Over.w a.hom
  change a.hom.left ≫ pullback.fst g f = a.left.hom at h
  exact congrArg (· ≫ g) h

/-- The inverse sends an arrow into the fibre product to its two projections;
the comparison is the identity on the common domain. -/
def backwardObj (a : Over (model f g)) : (apex f g).total :=
  PseudoPullback.mk _ _ a.left.left
    { fst := ⟨a.left, rfl⟩
      snd := ⟨Over.mk (a.hom.left ≫ pullback.snd g f), rfl⟩
      iso := Functor.Fiber.isoMk
        (Over.isoMk (Iso.refl a.left.left) (backward_condition f g a))
        (by
          apply IsHomLift.of_fac (Over.forget Y) _ _ rfl rfl
          change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
          simp) }

private theorem backwardMap_condition {a b : Over (model f g)} (k : a ⟶ b) :
    k.left.left ≫ (b.hom.left ≫ pullback.snd g f) =
      a.hom.left ≫ pullback.snd g f := by
  have h := congrArg (fun z ↦ z.left) (Over.w k)
  simpa only [Over.comp_left, Category.assoc] using
    congrArg (fun z ↦ z ≫ pullback.snd g f) h

def backwardMap {a b : Over (model f g)} (k : a ⟶ b) :
    backwardObj f g a ⟶ backwardObj f g b :=
  PseudoPullback.Hom.mk k.left.left k.left
    (Functor.IsHomLift.map (p := Over.forget U) _)
    (Over.homMk k.left.left (backwardMap_condition f g k))
    (by
      change (Over.forget X).IsHomLift k.left.left
        (Over.homMk k.left.left (backwardMap_condition f g k) :
          Over.mk (a.hom.left ≫ pullback.snd g f) ⟶
            Over.mk (b.hom.left ≫ pullback.snd g f))
      apply IsHomLift.of_fac (Over.forget X) _ _ rfl rfl
      change k.left.left = 𝟙 _ ≫ k.left.left ≫ 𝟙 _
      simp)
    ⟨by
      apply Over.OverMorphism.ext
      change k.left.left ≫ 𝟙 _ = 𝟙 _ ≫ k.left.left
      simp⟩

/-- The explicit inverse comparison over the test slice. -/
def backward : (slice (model f g)).toBasedCategory ⥤ᵇ (apex f g).toBasedCategory where
  obj := backwardObj f g
  map := backwardMap f g
  map_id _ := by apply PseudoPullback.hom_ext <;> rfl
  map_comp _ _ := by apply PseudoPullback.hom_ext <;> rfl
  w := rfl

private theorem backward_leg (a : Over (model f g)) :
    leg f g (backwardObj f g a) = a.hom := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (leg_fst f g _).trans (Over.w a.hom).symm
  · rw [leg_snd]
    change (𝟙 _) ≫ (a.hom.left ≫ pullback.snd g f) = a.hom.left ≫ pullback.snd g f
    exact Category.id_comp _

/-- The counit is the identity on the first slice component. -/
def counitApp (a : Over (model f g)) :
    (BasedFunctor.comp (backward f g) (forward f g)).obj a ≅ a :=
  Over.isoMk (Iso.refl a.left) (by
    change (𝟙 a.left) ≫ a.hom = leg f g (backwardObj f g a)
    exact (Category.id_comp a.hom).trans (backward_leg f g a).symm)

private def secondIso (a : (apex f g).total) :
    sndObj a ≅ sndObj ((backward f g).obj ((forward f g).obj a)) :=
  Over.isoMk (((Over.forget Y).mapIso (comparisonIsoApp a)).symm)
    (by
      change (comparisonIsoApp a).inv.left ≫
        ((leg f g a).left ≫ pullback.snd g f) = (sndObj a).hom
      rw [leg_snd, ← Category.assoc]
      have h := congrArg (fun k ↦ k.left) (comparisonIsoApp a).inv_hom_id
      change (comparisonIsoApp a).inv.left ≫ (comparisonIsoApp a).hom.left = 𝟙 _ at h
      rw [h, Category.id_comp])

omit [HasPullback g f] in
private theorem unit_fst_lift (a : (apex f g).total) :
    (Over.forget U).IsHomLift (fstBaseIso a).inv (𝟙 (fstObj a)) := by
  apply IsHomLift.of_fac _ _ _ (fiberObj a).fst.2 rfl
  simp [fstBaseIso]

private theorem unit_snd_lift (a : (apex f g).total) :
    (Over.forget X).IsHomLift (fstBaseIso a).inv (secondIso f g a).hom := by
  letI : (Over.forget Y).IsHomLift (𝟙 (baseObj a)) (comparisonIsoApp a).inv := by
    change (slice Y).p.IsHomLift (𝟙 (baseObj a)) (comparisonIsoApp a).inv
    exact PseudoPullback.comparisonIsoApp.inv.isHomLift a
  apply IsHomLift.of_fac (Over.forget X) _ _ (fiberObj a).snd.2 rfl
  change (fstBaseIso a).inv =
    (sndBaseIso a).inv ≫ (comparisonIsoApp a).inv.left ≫ 𝟙 _
  have hh : (comparisonIsoApp a).inv.left =
      (sndBaseIso a).hom ≫ 𝟙 (baseObj a) ≫ (fstBaseIso a).inv :=
    IsHomLift.fac' (Over.forget Y) (𝟙 (baseObj a)) (comparisonIsoApp a).inv
  rw [hh]
  simp

/-- The unit uses the stored base transport and the inverse of the stored
comparison; it selects no object or isomorphism. -/
def unitApp (a : (apex f g).total) :
    a ≅ (BasedFunctor.comp (forward f g) (backward f g)).obj a :=
  PseudoPullback.mkIso (fstBaseIso a).symm (Iso.refl _) (secondIso f g a)
    (unit_fst_lift f g a) (unit_snd_lift f g a)
    ⟨by
      apply Over.OverMorphism.ext
      change (𝟙 _) ≫ (𝟙 _) =
        (comparisonIsoApp a).hom.left ≫ (comparisonIsoApp a).inv.left
      have h := congrArg (fun k ↦ k.left) (comparisonIsoApp a).hom_inv_id
      change (comparisonIsoApp a).hom.left ≫ (comparisonIsoApp a).inv.left = 𝟙 _ at h
      simpa only [Category.id_comp] using h.symm⟩

private theorem unit_naturality {a b : (apex f g).total} (k : a ⟶ b) :
    k ≫ (unitApp f g b).hom =
      (unitApp f g a).hom ≫ (BasedFunctor.comp (forward f g) (backward f g)).map k := by
  apply PseudoPullback.hom_ext
  · change fstMap k ≫ 𝟙 _ = 𝟙 _ ≫ fstMap k
    simp
  · apply Over.OverMorphism.ext
    have h := congrArg (fun z ↦ z.left)
      ((BasedNatIso.toNatIso (PseudoPullback.comparisonIso
        (toBasedFunctor (FiberedCategoryOver.Groupoids.overMap g))
        (toBasedFunctor (FiberedCategoryOver.Groupoids.overMap f)))).inv.naturality k)
    exact h

/-- Explicit quasi-inverse data for the fibre-product/slice comparison. -/
def comparison : BasedFunctor.QuasiInverse (forward f g) where
  inverse := backward f g
  unitIso := BasedNatIso.ofComponents (unitApp f g) (unit_naturality f g)
    (by
      intro a
      apply IsHomLift.of_fac _ _ _ rfl rfl
      change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp)
  counitIso := BasedNatIso.ofComponents (counitApp f g)
    (by
      intro a b k
      apply Over.OverMorphism.ext
      change k.left ≫ 𝟙 _ = 𝟙 _ ≫ k.left
      simp)
    (by
      intro a
      apply IsHomLift.of_fac _ _ _ rfl rfl
      change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp)

/-- Canonical slice tests are represented by the ordinary fibre product with
its specified projection. No general composition theorem is used. -/
theorem isRepresentable : IsRepresentable (apex f g) :=
  ⟨model f g, ⟨Bicategory.InducedBicategory.equivalenceMk
    (comparison f g).toEquivalence⟩⟩

end overMapPullback

/-- If the base category has fibre products, then the canonical morphism
`overMap f : slice X ⟶ slice Y` induced by `f : X ⟶ Y` is relatively representable. -/
theorem overMap {C : Type u} [Category.{v} C]
    [Limits.HasPullbacks C] {X Y : C} (f : X ⟶ Y) :
    relativelyRepresentable (overMap f) := by
  intro U G
  obtain ⟨e⟩ := slice.eval.isomorphic_overMap G
  let t := Bicategory.InducedBicategory.equivalenceMk
    (baseChangeTestComparison (FiberedCategoryOver.Groupoids.overMap f) e).toEquivalence
  let c := Bicategory.InducedBicategory.equivalenceMk
    (overMapPullback.comparison f (slice.eval G)).toEquivalence
  exact ⟨overMapPullback.model f (slice.eval G), ⟨t.trans c⟩⟩

/-- The slice base change of a relatively representable canonical slice morphism
along `G : slice U ⟶ slice Y` is representable. -/
theorem overMap.baseChange_isRepresentable
    {C : Type u} [Category.{v} C] [Limits.HasPullbacks C] {X Y : C} (f : X ⟶ Y)
    {U : C} (G : slice U ⟶ slice Y) :
    IsRepresentable (baseChange (FiberedCategoryOver.Groupoids.overMap f) G) :=
  relativelyRepresentable.overMap f G

end CategoryTheory.FiberedCategoryOver.Groupoids.relativelyRepresentable
