module

public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.TwoFibreProduct.Isomorphism.Collapse.Computations

/-!
# The collapse unit

This leaf constructs the explicit unit from a literal two-fibre-product object to its
deterministic reconstruction.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Opposite CategoryOfElements
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.TwoFibreProduct.Isomorphism

variable (X : FiberedCategoryOver C) {U : C} (x y : X.p.Fiber U)

namespace collapse

private theorem isHomLift_eqToHom_iff {A : Type*} [Category A]
    (p : A ⥤ C) {R T : C} (h : R = T) {a b : A} (f : a ⟶ b) :
    p.IsHomLift (eqToHom h) f ↔ p.IsHomLift (𝟙 R) f := by
  cases h
  rfl

namespace unitComponent

/-- The reconstructed object's base is the domain of the literal slice object. -/
@[simp, stacks 04SI "unit target base readout"]
theorem targetBase (Q : (source X x y).obj) :
    BasedCategory.PseudoPullback.baseObj
        (((collapse X x y) ⋙ (inverse X x y)).obj Q) =
      (isomSection.slice X x y Q).left := by
  change BasedCategory.PseudoPullback.baseObj
      ((inverse X x y).toFunctor.obj ((collapse X x y).obj Q)) = _
  rw [collapse.inverse.obj]
  rfl

/-- The reconstructed middle object is the left Yoneda value at the literal slice object. -/
@[simp, stacks 04SI "unit target first readout"]
theorem targetFst (Q : (source X x y).obj) :
    BasedCategory.PseudoPullback.fstObj
        (((collapse X x y) ⋙ (inverse X x y)).obj Q) =
      (yonedaMap X x).obj (isomSection.slice X x y Q) := by
  change BasedCategory.PseudoPullback.fstObj
      ((inverse X x y).toFunctor.obj ((collapse X x y).obj Q)) = _
  rw [collapse.inverse.obj_middle]
  rw [collapse.obj_projection]
  rfl

/-- The reconstructed slice object is the literal slice object. -/
@[simp, stacks 04SI "unit target second readout"]
theorem targetSnd (Q : (source X x y).obj) :
    BasedCategory.PseudoPullback.sndObj
        (((collapse X x y) ⋙ (inverse X x y)).obj Q) =
      isomSection.slice X x y Q := by
  change BasedCategory.PseudoPullback.sndObj
      ((inverse X x y).toFunctor.obj ((collapse X x y).obj Q)) = _
  rw [collapse.inverse.obj_slice]
  rw [collapse.obj_projection]
  rfl

/-- The base comparison from a literal source object to the deterministic reconstruction of its
collapsed section. -/
@[stacks 04SI "unit base comparison"]
noncomputable def base (Q : (source X x y).obj) :
    BasedCategory.PseudoPullback.baseObj Q ≅
      BasedCategory.PseudoPullback.baseObj
        (((collapse X x y) ⋙ (inverse X x y)).obj Q) :=
  (BasedCategory.PseudoPullback.sndBaseIso Q).symm

/-- The middle-object comparison from a literal source object to its deterministic
reconstruction. -/
@[stacks 04SI "unit first comparison"]
noncomputable def fst (Q : (source X x y).obj) :
    BasedCategory.PseudoPullback.fstObj Q ≅
      BasedCategory.PseudoPullback.fstObj
        (((collapse X x y) ⋙ (inverse X x y)).obj Q) :=
  isomSection.leftIso X x y Q

/-- The slice component is unchanged by collapse followed by deterministic reconstruction. -/
@[stacks 04SI "unit second comparison"]
noncomputable def snd (Q : (source X x y).obj) :
    BasedCategory.PseudoPullback.sndObj Q ≅
      BasedCategory.PseudoPullback.sndObj
        (((collapse X x y) ⋙ (inverse X x y)).obj Q) :=
  Iso.refl _
/- Data audit: reconstruction stores the displayed base, middle object, and slice object directly.
The unit therefore uses the source object's stored base isomorphism, the projected outer
comparison, and a reflexive slice comparison; the computation theorems above are readouts only. -/

/-- The middle-object comparison lies over the displayed base comparison. -/
@[stacks 04SI "unit first verticality"]
theorem fst.isHomLift (Q : (source X x y).obj) :
    X.p.IsHomLift (base X x y Q).hom (fst X x y Q).hom := by
  change X.p.IsHomLift (BasedCategory.PseudoPullback.sndBaseIso Q).inv
    (isomSection.leftIso X x y Q).hom
  rw [show (BasedCategory.PseudoPullback.sndBaseIso Q).inv =
      eqToHom (BasedCategory.PseudoPullback.fiberObj Q).snd.2.symm by rfl]
  apply (isHomLift_eqToHom_iff X.p (BasedCategory.PseudoPullback.fiberObj Q).snd.2.symm
    (isomSection.leftIso X x y Q).hom).2
  have hbase : (isomSection.slice X x y Q).left =
      BasedCategory.PseudoPullback.baseObj Q :=
    (BasedCategory.PseudoPullback.fiberObj Q).snd.2
  exact hbase ▸ isomSection.leftIso.hom.isHomLift X x y Q

/-- The unchanged slice component lies over the displayed base comparison. -/
@[stacks 04SI "unit second verticality"]
theorem snd.isHomLift (Q : (source X x y).obj) :
    (FiberedCategoryOver.TwoFibreProduct.Isomorphism.slice U).p.IsHomLift
      (base X x y Q).hom (snd X x y Q).hom := by
  change (FiberedCategoryOver.TwoFibreProduct.Isomorphism.slice U).p.IsHomLift
    (BasedCategory.PseudoPullback.sndBaseIso Q).inv (𝟙 _)
  rw [show (BasedCategory.PseudoPullback.sndBaseIso Q).inv =
      eqToHom (BasedCategory.PseudoPullback.fiberObj Q).snd.2.symm by rfl]
  apply (isHomLift_eqToHom_iff
    (FiberedCategoryOver.TwoFibreProduct.Isomorphism.slice U).p
    (BasedCategory.PseudoPullback.fiberObj Q).snd.2.symm (𝟙 _)).2
  have hbase : (isomSection.slice X x y Q).left =
      BasedCategory.PseudoPullback.baseObj Q :=
    (BasedCategory.PseudoPullback.fiberObj Q).snd.2
  have hi : (FiberedCategoryOver.TwoFibreProduct.Isomorphism.slice U).p.IsHomLift
      (𝟙 ((isomSection.slice X x y Q).left)) (𝟙 (BasedCategory.PseudoPullback.sndObj Q)) := by
    exact CategoryTheory.IsHomLift.id rfl
  exact hbase ▸ hi

/-- The deterministic unit components respect the two outer comparison morphisms. -/
@[stacks 04SI "unit comparison compatibility"]
theorem compatibility (Q : (source X x y).obj) :
    CommSq
      ((diagonal X).toFunctor.map (fst X x y Q).hom)
      (BasedCategory.PseudoPullback.comparison Q)
      (BasedCategory.PseudoPullback.comparison
        (((collapse X x y) ⋙ (inverse X x y)).obj Q))
      ((yonedaPair X x y).toFunctor.map (snd X x y Q).hom) := by
  constructor
  apply BasedCategory.PseudoPullback.hom_ext
  · change (isomSection.leftIso X x y Q).hom ≫ 𝟙 _ =
      (isomSection.leftIso X x y Q).hom ≫ (yonedaMap X x).map (𝟙 _)
    simp only [Functor.map_id, Category.comp_id]
  · change (isomSection.leftIso X x y Q).hom ≫
        (inverse.rightAmbientIso X x y ((collapse X x y).obj Q)).hom =
      (isomSection.rightIso X x y Q).hom ≫ (yonedaMap X y).map (𝟙 _)
    simp only [Functor.map_id, Category.comp_id]
    let a := (Functor.FiberPseudofunctor.mapIso X.p
      (isomSection.slice X x y Q).hom).app x
    let b := (Functor.FiberPseudofunctor.mapIso X.p
      (isomSection.slice X x y Q).hom).app y
    have hsection : inverse.sectionIso X x y ((collapse X x y).obj Q) =
        Functor.Fiber.isoMk (isomSection.chosenIso X x y Q)
          (hhom := isomSection.chosenIso.isHomLift X x y Q) := by
      apply Iso.ext
      change a.inv ≫ (a.hom ≫
          (Functor.Fiber.isoMk (isomSection.chosenIso X x y Q)
            (hhom := isomSection.chosenIso.isHomLift X x y Q)).hom ≫ b.inv) ≫
          b.hom = _
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
        Category.comp_id]
    let inclusion := (Functor.Fiber.fiberInclusion :
      X.p.Fiber (isomSection.slice X x y Q).left ⥤ X.total)
    let l := inclusion.mapIso
      (CartesianBasedFunctor.Yoneda.Slice.Chosen.sectionIso X.p x
        (isomSection.slice X x y Q))
    let r := inclusion.mapIso
      (CartesianBasedFunctor.Yoneda.Slice.Chosen.sectionIso X.p y
        (isomSection.slice X x y Q))
    change (isomSection.leftIso X x y Q).hom ≫
        (l.hom ≫ inclusion.map
          (inverse.sectionIso X x y ((collapse X x y).obj Q)).hom ≫ r.inv) = _
    rw [hsection]
    change (isomSection.leftIso X x y Q).hom ≫
        (l.hom ≫ (isomSection.chosenIso X x y Q).hom ≫ r.inv) = _
    change (isomSection.leftIso X x y Q).hom ≫
        (l.hom ≫ (l.inv ≫ (isomSection.leftIso X x y Q).inv ≫
          (isomSection.rightIso X x y Q).hom ≫ r.hom) ≫ r.inv) = _
    have hcancel {A B E F G : X.total}
        (i : A ≅ B) (j : B ≅ E) (k : A ≅ F) (m : F ≅ G) :
        i.hom ≫ (j.hom ≫ (j.inv ≫ i.inv ≫ k.hom ≫ m.hom) ≫ m.inv) =
          k.hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
        Category.comp_id]
    exact hcancel (isomSection.leftIso X x y Q) l
      (isomSection.rightIso X x y Q) r

end unitComponent

/-- A literal two-fibre-product object is explicitly isomorphic to the deterministic
reconstruction of its collapsed isomorphism section. -/
@[stacks 04SI "collapse unit component"]
noncomputable def unitComponent (Q : (source X x y).obj) :
    Q ≅ ((collapse X x y) ⋙ (inverse X x y)).obj Q :=
  BasedCategory.PseudoPullback.mkIso (unitComponent.base X x y Q)
    (unitComponent.fst X x y Q) (unitComponent.snd X x y Q)
    (unitComponent.fst.isHomLift X x y Q)
    (unitComponent.snd.isHomLift X x y Q)
    (unitComponent.compatibility X x y Q)

namespace unitComponent.hom

/-- The base map of the explicit unit component. -/
@[simp, stacks 04SI "unit forward base readout"]
theorem base (Q : (source X x y).obj) :
    BasedCategory.PseudoPullback.baseMap (unitComponent X x y Q).hom =
      (unitComponent.base X x y Q).hom := rfl

/-- The first map of the explicit unit component. -/
@[simp, stacks 04SI "unit forward first readout"]
theorem fst (Q : (source X x y).obj) :
    BasedCategory.PseudoPullback.fstMap (unitComponent X x y Q).hom =
      (unitComponent.fst X x y Q).hom := rfl

/-- The second map of the explicit unit component. -/
@[simp, stacks 04SI "unit forward second readout"]
theorem snd (Q : (source X x y).obj) :
    BasedCategory.PseudoPullback.sndMap (unitComponent X x y Q).hom =
      (unitComponent.snd X x y Q).hom := rfl

end unitComponent.hom

namespace unitComponent.inv

/-- The base map of the inverse unit component. -/
@[simp, stacks 04SI "unit inverse base readout"]
theorem base (Q : (source X x y).obj) :
    BasedCategory.PseudoPullback.baseMap (unitComponent X x y Q).inv =
      (unitComponent.base X x y Q).inv := rfl

/-- The first map of the inverse unit component. -/
@[simp, stacks 04SI "unit inverse first readout"]
theorem fst (Q : (source X x y).obj) :
    BasedCategory.PseudoPullback.fstMap (unitComponent X x y Q).inv =
      (unitComponent.fst X x y Q).inv := rfl

/-- The second map of the inverse unit component. -/
@[simp, stacks 04SI "unit inverse second readout"]
theorem snd (Q : (source X x y).obj) :
    BasedCategory.PseudoPullback.sndMap (unitComponent X x y Q).inv =
      (unitComponent.snd X x y Q).inv := rfl

end unitComponent.inv

namespace unitComponent

/-- The explicit collapse unit components are natural in literal source morphisms. -/
@[stacks 04SI "unit component naturality"]
theorem naturality {Q R : (source X x y).obj} (f : Q ⟶ R) :
    f ≫ (collapse.unitComponent X x y R).hom =
      (collapse.unitComponent X x y Q).hom ≫
        ((collapse X x y) ⋙ (inverse X x y)).map f := by
  apply BasedCategory.PseudoPullback.hom_ext
  · change BasedCategory.PseudoPullback.fstMap f ≫
        (isomSection.leftIso X x y R).hom =
      (isomSection.leftIso X x y Q).hom ≫
        (yonedaMap X x).map ((sourceProjection X x y).map f)
    have h := congrArg
      ((BasedCategory.PseudoPullback.fst X.toBasedCategory.toBase
        X.toBasedCategory.toBase).toFunctor.map)
      (BasedCategory.PseudoPullback.comm f).w
    simp only [Functor.map_comp] at h
    change BasedCategory.PseudoPullback.fstMap f ≫
        (isomSection.leftIso X x y R).hom =
      (isomSection.leftIso X x y Q).hom ≫
        (yonedaMap X x).map ((sourceProjection X x y).map f) at h
    exact h
  · change BasedCategory.PseudoPullback.sndMap f ≫ 𝟙 _ =
      𝟙 _ ≫ BasedCategory.PseudoPullback.sndMap f
    simp only [Category.comp_id, Category.id_comp]

/-- Every collapse unit component is vertical over the identity slice arrow. -/
@[stacks 04SI "unit component verticality"]
theorem isHomLift (Q : (source X x y).obj) :
    (sourceSetoids X x y).p.IsHomLift
      (𝟙 ((sourceSetoids X x y).p.obj Q))
      (collapse.unitComponent X x y Q).hom := by
  change (sourceProjection X x y).IsHomLift
    ((sourceProjection X x y).map (collapse.unitComponent X x y Q).hom)
    (collapse.unitComponent X x y Q).hom
  infer_instance

end unitComponent

/-- The explicit unit from the identity on the literal source to collapse followed by its
deterministic inverse. -/
@[stacks 04SI "collapse unit isomorphism"]
noncomputable def unitIso :
    𝟭 (sourceSetoids X x y).toBasedCategory ≅
      collapse X x y ⋙ inverse X x y :=
  BasedNatIso.ofComponents (unitComponent X x y)
    (unitComponent.naturality X x y) (unitComponent.isHomLift X x y)

namespace unitIso.hom

/-- The forward component of the packaged collapse unit. -/
@[simp, stacks 04SI "unit isomorphism forward readout"]
theorem app (Q : (source X x y).obj) :
    (unitIso X x y).hom.app Q = (unitComponent X x y Q).hom := rfl

end unitIso.hom

namespace unitIso.inv

/-- The inverse component of the packaged collapse unit. -/
@[simp, stacks 04SI "unit isomorphism inverse readout"]
theorem app (Q : (source X x y).obj) :
    (unitIso X x y).inv.app Q = (unitComponent X x y Q).inv := rfl

end unitIso.inv
end collapse
end FiberedCategoryOver.TwoFibreProduct.Isomorphism
end CategoryTheory
