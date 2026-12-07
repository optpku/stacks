module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.CategoryTheory.Fibered.Groupoids.SliceBaseChange
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Composition
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.BaseChange
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.Slice
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map

/-!
# Scheme representations of slice base changes

A scheme represents a slice base change when its slice fibration is equivalent
to the two-fibre-product apex and the equivalence respects the projection.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

/-- A slice 2-fibre product of `f` along `y : GroupoidsOver.slice U ⟶ Y` is
represented by a scheme `W` over `B` with structure morphism `π : W ⟶ U` when
the apex is equivalent to `GroupoidsOver.slice W` and the projection triangle
identifies `overMap π` with `TwoFibreProduct.fst`. -/
def RepresentsSchemeBaseChange {B : Scheme.{u}} {X Y : GroupoidsOver B}
    (f : X ⟶ Y) {U : Over B} (y : GroupoidsOver.slice U ⟶ Y) (W : Over B)
    (π : W ⟶ U) : Prop :=
  ∃ e : TwoFibreProduct.apex.{u + 1, u, u + 1, u} y f ≌ GroupoidsOver.slice W,
    Nonempty
      (e.hom ≫ overMap π ≅ TwoFibreProduct.fst.{u + 1, u, u + 1, u} y f)

/-- A representing scheme is equivalent to the slice 2-fibre product. -/
theorem RepresentsSchemeBaseChange.apex_equivalence {B : Scheme.{u}}
    {X Y : GroupoidsOver B} {f : X ⟶ Y} {U : Over B}
    {y : GroupoidsOver.slice U ⟶ Y} {W : Over B} {π : W ⟶ U}
    (h : RepresentsSchemeBaseChange f y W π) :
    Nonempty (TwoFibreProduct.apex.{u + 1, u, u + 1, u} y f ≌
      GroupoidsOver.slice W) := by
  obtain ⟨e, _⟩ := h
  exact ⟨e⟩

/-- The structure morphism of a representing scheme recovers the projection of
the slice 2-fibre product. -/
theorem RepresentsSchemeBaseChange.projection_triangle {B : Scheme.{u}}
    {X Y : GroupoidsOver B} {f : X ⟶ Y} {U : Over B}
    {y : GroupoidsOver.slice U ⟶ Y} {W : Over B} {π : W ⟶ U}
    (h : RepresentsSchemeBaseChange f y W π) :
    ∃ e : TwoFibreProduct.apex.{u + 1, u, u + 1, u} y f ≌ GroupoidsOver.slice W,
      Nonempty
        (e.hom ≫ overMap π ≅ TwoFibreProduct.fst.{u + 1, u, u + 1, u} y f) :=
  h

/-- Representing a slice 2-fibre product by a scheme means the apex is
equivalent to that scheme's slice, with `overMap π` identified to
`TwoFibreProduct.fst`. -/
theorem RepresentsSchemeBaseChange.iff {B : Scheme.{u}} {X Y : GroupoidsOver B}
    {f : X ⟶ Y} {U : Over B} {y : GroupoidsOver.slice U ⟶ Y} {W : Over B}
    {π : W ⟶ U} :
    RepresentsSchemeBaseChange f y W π ↔
      ∃ e : TwoFibreProduct.apex.{u + 1, u, u + 1, u} y f ≌ GroupoidsOver.slice W,
        Nonempty
          (e.hom ≫ overMap π ≅ TwoFibreProduct.fst.{u + 1, u, u + 1, u} y f) :=
  Iff.rfl

/-- The scheme/space comparison commutes with the actual projection, by
definitional equality of postcomposition on the category of elements. -/
@[simp]
theorem ofOverSliceEquiv_projection {B : Scheme.{u}} {W U : Over B} (π : W ⟶ U) :
    AlgebraicSpace.toGroupoids.map (AlgebraicSpace.ofOverMap π) ≫
        (AlgebraicSpace.ofOverSliceEquiv U).hom =
      (AlgebraicSpace.ofOverSliceEquiv W).hom ≫ overMap π := rfl

/-- A scheme model supplies a space model with exactly the same scheme and
projection. The equivalence is composed with the explicit Yoneda/slice
comparison; no representative or inverse is selected from an existence theorem. -/
theorem RepresentsSchemeBaseChange.toSpace {B : Scheme.{u}}
    {X Y : GroupoidsOver B} {f : X ⟶ Y} {U : Over B}
    {y : GroupoidsOver.slice U ⟶ Y} {W : Over B} {π : W ⟶ U}
    (h : RepresentsSchemeBaseChange f y W π) :
    RepresentsBaseChange f y (AlgebraicSpace.ofOver W) (AlgebraicSpace.ofOverMap π) := by
  rcases h with ⟨e, ⟨he⟩⟩
  let c := AlgebraicSpace.ofOverSliceEquiv W
  refine ⟨e.trans c.symm, ⟨?_⟩⟩
  change (e.hom ≫ c.inv) ≫
      (AlgebraicSpace.toGroupoids.map (AlgebraicSpace.ofOverMap π) ≫
        (AlgebraicSpace.ofOverSliceEquiv U).hom) ≅ _
  rw [ofOverSliceEquiv_projection]
  exact (α_ _ _ _) ≪≫
    Bicategory.whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso c.counit _ ≪≫ (λ_ _)) ≪≫ he

section SchemeModels

set_option backward.isDefEq.respectTransparency false

private theorem lift_comp {C D E : Type*} [Category C] [Category D] [Category E]
    (p : C ⥤ D) (q : D ⥤ E) {R S : D} {a b : C}
    {f : R ⟶ S} {φ : a ⟶ b} (h : p.IsHomLift f φ) :
    (p ⋙ q).IsHomLift (q.map f) φ := by
  cases h
  exact Functor.IsHomLift.map _

private theorem lift_id_of_eq {D C : Type*} [Category D] [Category C]
    (p q : D ⥤ C) (h : p = q) {a b : D} {φ : a ⟶ b}
    (hφ : p.IsHomLift (𝟙 (p.obj a)) φ) : q.IsHomLift (𝟙 (q.obj a)) φ := by
  cases h
  exact hφ

-- Rebase both projections of a supplied equivalence, retaining its actual inverse.
private def forgetSliceEquiv {C : Type (u + 1)} [Category.{u} C] {U : C}
    {A D : FiberedCategoryOver.Groupoids.{u + 1,u,u + 1,u} (Over U)} (e : A ≌ D)
    (p : A.total ⥤ C) [Functor.IsFibered.InGroupoids p]
    (hp : A.p ⋙ Over.forget U = p) :
    ofFunctor p ≌ comp D (Over.forget U) := by
  let H : (ofFunctor p).toBasedCategory ⥤ᵇ
      (comp D (Over.forget U)).toBasedCategory :=
    { toFunctor := e.hom.hom.toFunctor
      w := by
        change (e.hom.hom.toFunctor ⋙ D.p) ⋙ Over.forget U = p
        rw [e.hom.hom.w, hp] }
  let I : (comp D (Over.forget U)).toBasedCategory ⥤ᵇ
      (ofFunctor p).toBasedCategory :=
    { toFunctor := e.inv.hom.toFunctor
      w := by
        change e.inv.hom.toFunctor ⋙ p = D.p ⋙ Over.forget U
        rw [← hp]
        change (e.inv.hom.toFunctor ⋙ A.p) ⋙ Over.forget U = _
        rw [e.inv.hom.w] }
  let unit : BasedFunctor.id _ ≅ BasedFunctor.comp H I :=
    BasedNatIso.ofComponents
      (fun a ↦ (BasedNatIso.toNatIso (toBasedFunctorIso e.unit)).app a)
      (fun f ↦ e.unit.hom.hom.naturality f)
      (by
        intro a
        change A.total at a
        have hh : (A.p ⋙ Over.forget U).IsHomLift
            (𝟙 ((A.p ⋙ Over.forget U).obj a)) (e.unit.hom.hom.app a) := by
          convert lift_comp A.p (Over.forget U) (e.unit.hom.hom.isHomLift' a)
            using 1 <;> rfl
        have hh' := lift_id_of_eq _ p hp hh
        convert hh' using 1 <;> rfl)

  let counit : BasedFunctor.comp I H ≅ BasedFunctor.id _ :=
    BasedNatIso.ofComponents
      (fun a ↦ (BasedNatIso.toNatIso (toBasedFunctorIso e.counit)).app a)
      (fun f ↦ e.counit.hom.hom.naturality f)
      (by
        intro a
        convert lift_comp D.p (Over.forget U) (e.counit.hom.hom.isHomLift' a)
          using 1 <;> rfl)
  exact Bicategory.InducedBicategory.equivalenceMk
    (BasedFunctor.QuasiInverse.toEquivalence
      ({ inverse := I, unitIso := unit, counitIso := counit } : BasedFunctor.QuasiInverse H))

private def flattenSliceEquiv {C : Type (u + 1)} [Category.{u} C] {U : C} (V : Over U) :
    comp (slice V) (Over.forget U) ≌ slice V.left := by
  let H : (comp (slice V) (Over.forget U)).toBasedCategory ⥤ᵇ
      (slice V.left).toBasedCategory :=
    { toFunctor := Over.iteratedSliceForward V, w := rfl }
  let I : (slice V.left).toBasedCategory ⥤ᵇ
      (comp (slice V) (Over.forget U)).toBasedCategory :=
    { toFunctor := Over.iteratedSliceBackward V, w := rfl }
  let unit : BasedFunctor.id _ ≅ BasedFunctor.comp H I :=
    BasedNatIso.ofComponents
      (fun a ↦ (Over.iteratedSliceEquiv V).unitIso.app a)
      (fun f ↦ (Over.iteratedSliceEquiv V).unitIso.hom.naturality f)
      (by
        intro a
        change ((Over.forget V) ⋙ Over.forget U).IsHomLift _ _
        convert (Functor.IsHomLift.map (p := (Over.forget V) ⋙ Over.forget U)
          ((Over.iteratedSliceEquiv V).unitIso.app a).hom) using 1 <;> rfl)
  let counit : BasedFunctor.comp I H ≅ BasedFunctor.id _ :=
    BasedNatIso.ofComponents
      (fun a ↦ (Over.iteratedSliceEquiv V).counitIso.app a)
      (fun f ↦ (Over.iteratedSliceEquiv V).counitIso.hom.naturality f)
      (by
        intro a
        convert (Functor.IsHomLift.map (p := Over.forget V.left)
          ((Over.iteratedSliceEquiv V).counitIso.app a).hom) using 1 <;> rfl)
  exact Bicategory.InducedBicategory.equivalenceMk
    (BasedFunctor.QuasiInverse.toEquivalence
      ({ inverse := I, unitIso := unit, counitIso := counit } : BasedFunctor.QuasiInverse H))

/-- A supplied relative slice equivalence gives the absolute scheme model
with its actual projection. Rebase the given inverse and flatten the iterated
slice; no representation is selected from an existence proof. -/
theorem representsSchemeBaseChange_of_equivalence {B : Scheme.{u}}
    {X Y : GroupoidsOver B} {f : X ⟶ Y} {U : Over B}
    {y : GroupoidsOver.slice U ⟶ Y} {V : Over U}
    (e : baseChange f y ≌ slice V) :
    RepresentsSchemeBaseChange f y V.left V.hom := by
  let eC := (forgetSliceEquiv e
    (FiberedCategoryOver.Groupoids.p (TwoFibreProduct.apex.{u + 1,u,u + 1,u} y f))
    (toBasedFunctor (TwoFibreProduct.fst.{u + 1,u,u + 1,u} y f)).w).trans
      (flattenSliceEquiv V)
  change TwoFibreProduct.apex.{u + 1,u,u + 1,u} y f ≌ GroupoidsOver.slice V.left at eC
  refine ⟨eC, ⟨?_⟩⟩
  let t := eqToIso e.hom.hom.w
  let r (a : (FiberedCategoryOver.Groupoids.total (TwoFibreProduct.apex.{u + 1,u,u + 1,u} y f))) :
      (eC.hom ≫ overMap V.hom).hom.obj a ≅ (e.hom.hom.obj a).left :=
    Over.isoMk (Iso.refl _) (by
      change (𝟙 _) ≫ (e.hom.hom.obj a).left.hom =
        (e.hom.hom.obj a).hom.left ≫ V.hom
      simpa only [Category.id_comp] using (Over.w (e.hom.hom.obj a).hom).symm)
  refine Bicategory.InducedBicategory.isoMk (BasedNatIso.ofComponents
    (fun a ↦ r a ≪≫ t.app a) ?_ ?_)
  · intro a b k
    apply Over.OverMorphism.ext
    change (e.hom.hom.map k).left.left ≫ (𝟙 _ ≫ (t.hom.app b).left) =
      (𝟙 _ ≫ (t.hom.app a).left) ≫
        ((TwoFibreProduct.fst.{u + 1,u,u + 1,u} y f).hom.map k).left
    have ht := congrArg (fun m ↦ m.left) (t.hom.naturality k)
    change (e.hom.hom.map k).left.left ≫ (t.hom.app b).left =
      (t.hom.app a).left ≫
        ((TwoFibreProduct.fst.{u + 1,u,u + 1,u} y f).hom.map k).left at ht
    simpa only [Category.id_comp] using ht
  · intro a
    apply IsHomLift.of_fac'
      (ha := (eC.hom ≫ overMap V.hom).hom.w_obj a)
      (hb := (TwoFibreProduct.fst.{u + 1,u,u + 1,u} y f).hom.w_obj a)
    change (Over.forget U).map ((r a).hom ≫ (t.app a).hom) = _
    rw [Functor.map_comp]
    change (𝟙 _) ≫ (Over.forget U).map ((t.app a).hom) = _
    simp [t, eqToHom_app]

/-- Relative scheme representability supplies a scheme model and its projection
triangle. The slice equivalence is rebased and the iterated slice is flattened
using explicit forward and inverse functors. -/
theorem relativelyRepresentable_schemeBaseChange {B : Scheme.{u}} {X Y : GroupoidsOver B} {f : X ⟶ Y}
    (h : relativelyRepresentable f) {U : Over B} (y : GroupoidsOver.slice U ⟶ Y) :
    ∃ (W : Over B) (π : W ⟶ U), Groupoids.Hom.RepresentsSchemeBaseChange f y W π := by
  obtain ⟨V, ⟨e⟩⟩ := h y
  exact ⟨V.left, V.hom, representsSchemeBaseChange_of_equivalence e⟩

/-- The scheme fibre product is the base-change model of two canonical slice
maps, including the first projection to the test scheme. -/
theorem representsSchemeBaseChange_overMap {B : Scheme.{u}} {V U T : Over B}
    (f : V ⟶ U) (g : T ⟶ U) [Limits.HasPullback g f] :
    RepresentsSchemeBaseChange (overMap f) (overMap g)
      (Limits.pullback g f) (Limits.pullback.fst g f) := by
  exact representsSchemeBaseChange_of_equivalence
    (Bicategory.InducedBicategory.equivalenceMk
      (relativelyRepresentable.overMapPullback.comparison f g).toEquivalence)

/-- For an arbitrary slice test, terminal-object evaluation supplies its
actual scheme arrow. The fixed fibre product with that arrow is a model, with
its first projection; no relatively-representable witness is selected. -/
theorem representsSchemeBaseChange_overMap_test {B : Scheme.{u}} {V U T : Over B}
    (f : V ⟶ U) (y : GroupoidsOver.slice T ⟶ GroupoidsOver.slice U)
    [Limits.HasPullback (slice.eval y) f] :
    RepresentsSchemeBaseChange (overMap f) y (Limits.pullback (slice.eval y) f)
      (Limits.pullback.fst (slice.eval y) f) := by
  obtain ⟨e⟩ := slice.eval.isomorphic_overMap y
  let t := Bicategory.InducedBicategory.equivalenceMk
    (relativelyRepresentable.baseChangeTestComparison (overMap f) e).toEquivalence
  let c := Bicategory.InducedBicategory.equivalenceMk
    (relativelyRepresentable.overMapPullback.comparison f (slice.eval y)).toEquivalence
  exact representsSchemeBaseChange_of_equivalence (t.trans c)

/-- Passing the canonical scheme fibre product to algebraic spaces retains
that same fibre product and the same projection. -/
theorem representsBaseChange_overMap {B : Scheme.{u}} {V U T : Over B}
    (f : V ⟶ U) (g : T ⟶ U) [Limits.HasPullback g f] :
    RepresentsBaseChange (overMap f) (overMap g)
      (AlgebraicSpace.ofOver (Limits.pullback g f))
      (AlgebraicSpace.ofOverMap (Limits.pullback.fst g f)) :=
  (representsSchemeBaseChange_overMap f g).toSpace

/-- The arbitrary-test scheme model gives the same algebraic-space model and
projection, without changing the chosen fibre product. -/
theorem representsBaseChange_overMap_test {B : Scheme.{u}} {V U T : Over B}
    (f : V ⟶ U) (y : GroupoidsOver.slice T ⟶ GroupoidsOver.slice U)
    [Limits.HasPullback (slice.eval y) f] :
    RepresentsBaseChange (overMap f) y
      (AlgebraicSpace.ofOver (Limits.pullback (slice.eval y) f))
      (AlgebraicSpace.ofOverMap (Limits.pullback.fst (slice.eval y) f)) :=
  (representsSchemeBaseChange_overMap_test f y).toSpace

/-- Scheme-representable morphisms are representable by algebraic spaces.
This direction retains every scheme model and its actual projection. -/
theorem relativelyRepresentable_toSpaces {B : Scheme.{u}} {X Y : GroupoidsOver B}
    {f : X ⟶ Y} (h : FiberedCategoryOver.Groupoids.relativelyRepresentable f) :
    relativelyRepresentableByAlgebraicSpaces f := by
  intro U y
  obtain ⟨W, π, hπ⟩ := relativelyRepresentable_schemeBaseChange h y
  exact ⟨AlgebraicSpace.ofOver W, AlgebraicSpace.ofOverMap π, hπ.toSpace⟩

end SchemeModels

end AlgebraicGeometry.Groupoids.Hom
