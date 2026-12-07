module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Limits.Types.Filtered
public import ReasLib.CategoryTheory.Fibered.Groupoids.Base
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreservingOnObjects
public import ReasLib.CategoryTheory.Fibered.Fiber.DirectedSystem

/-!
# Limit-preserving categories fibred in groupoids

A category fibred in groupoids over `(Sch/S)_fppf` is limit preserving when every directed
inverse limit of affine schemes over `S` induces an equivalence of fibre categories, encoded
operationally by descent of fibre objects up to isomorphism and by colimits of fibre Hom-types.
The Hom diagrams and cocones below specialize `Functor.Fiber.DirectedSystem`; their
objects, transition maps, and cocone legs retain the same chosen cartesian lifts.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits TypeCat
open CategoryTheory.Functor
open CategoryTheory.Functor.Fiber
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.Groupoids.Hom.LimitPreservingOnObjects
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids

variable {S : Scheme.{u}}

/-- Iterated restriction along successive bonding maps of a directed inverse system agrees
with restriction along the composite bonding map. -/
def restrictObj_stage {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} {i i' i'' : I} (x : X.p.Fiber (D.obj i))
    (hi : i ≤ i') (hi' : i' ≤ i'') (hii : i ≤ i'') :
    restrictObj (restrictObj x (stageHom hi)) (stageHom hi') ≅
      restrictObj x (stageHom hii) :=
  DirectedSystem.restrictObj_stage X.p x hi hi' hii

/-- The forward map of `restrictObj_stage` is the composite of `restrictObj_comp` with the
identification of the composite bonding map. -/
theorem restrictObj_stage_hom {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} {i i' i'' : I} (x : X.p.Fiber (D.obj i))
    (hi : i ≤ i') (hi' : i' ≤ i'') (hii : i ≤ i'') :
    (restrictObj_stage x hi hi' hii).hom =
      (restrictObj_comp x (stageHom hi) (stageHom hi')).hom ≫
        (restrictObj_eq x
          ((D.map_comp (homOfLE (OrderDual.toDual_le_toDual.mpr hi'))
              (homOfLE (OrderDual.toDual_le_toDual.mpr hi))).symm.trans
            (congrArg D.map (Subsingleton.elim _ _)))).hom := rfl

/-- Restriction of a stage fibre object to the cone point agrees with restriction along the
cone projection of that stage. -/
def restrictObj_cone {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} {i i' : I} (c : Cone D) (x : X.p.Fiber (D.obj i))
    (hi : i ≤ i') :
    restrictObj (restrictObj x (stageHom hi)) (c.π.app i') ≅
      restrictObj x (c.π.app i) :=
  DirectedSystem.restrictObj_cone X.p c x hi

/-- The forward map of `restrictObj_cone` is the composite of `restrictObj_comp` with the
cone-compatibility identification. -/
theorem restrictObj_cone_hom {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} {i i' : I} (c : Cone D) (x : X.p.Fiber (D.obj i))
    (hi : i ≤ i') :
    (restrictObj_cone c x hi).hom =
      (restrictObj_comp x (stageHom hi) (c.π.app i')).hom ≫
        (restrictObj_eq x
          (Cone.w c (homOfLE (OrderDual.toDual_le_toDual.mpr hi)))).hom := rfl

/-- The transition map of fibre Hom-types along a later bonding map of the inverse system. -/
def restrictHomAlongStage {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} {i : I} (x y : X.p.Fiber (D.obj i))
    {j j' : Set.Ici i} (f : j ⟶ j')
    (φ : restrictObj x (stageHom j.2) ⟶ restrictObj y (stageHom j.2)) :
    restrictObj x (stageHom j'.2) ⟶ restrictObj y (stageHom j'.2) :=
  DirectedSystem.restrictHomAlongStage X.p x y f φ

/-- `restrictHomAlongStage` transports a fibre morphism by restriction along the bonding map
and the iterated-restriction comparison. -/
theorem restrictHomAlongStage_apply {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} {i : I} (x y : X.p.Fiber (D.obj i))
    {j j' : Set.Ici i} (f : j ⟶ j')
    (φ : restrictObj x (stageHom j.2) ⟶ restrictObj y (stageHom j.2)) :
    restrictHomAlongStage x y f φ =
      (restrictObj_stage x j.2 (leOfHom f) j'.2).inv ≫
        restrictHom φ (stageHom (leOfHom f)) ≫
        (restrictObj_stage y j.2 (leOfHom f) j'.2).hom := rfl

/-- The transition map on fibre morphisms along an identity stage morphism is the identity. -/
theorem homFunctor_map_id {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} {i : I} (x y : X.p.Fiber (D.obj i)) (j : Set.Ici i) :
    TypeCat.ofHom (restrictHomAlongStage x y (𝟙 j)) =
      𝟙 (restrictObj x (stageHom j.2) ⟶ restrictObj y (stageHom j.2)) := by
  apply ConcreteCategory.hom_ext
  intro φ
  exact DirectedSystem.restrictHomAlongStage_id X.p x y j φ

/-- Transition maps on fibre morphisms respect composition of stage morphisms. -/
theorem homFunctor_map_comp {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} {i : I} (x y : X.p.Fiber (D.obj i))
    {j j' j'' : Set.Ici i} (f : j ⟶ j') (g : j' ⟶ j'') :
    TypeCat.ofHom (restrictHomAlongStage x y (f ≫ g)) =
      TypeCat.ofHom (restrictHomAlongStage x y f) ≫
        TypeCat.ofHom (restrictHomAlongStage x y g) := by
  apply ConcreteCategory.hom_ext
  intro φ
  exact DirectedSystem.restrictHomAlongStage_comp X.p x y f g φ

/-- The directed diagram of fibre Hom-types of restrictions of a stage pair `x, y` along
bonding maps `T_{i'} ⟶ T_i`. -/
def homFunctor {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} {i : I} (x y : X.p.Fiber (D.obj i)) :
    Set.Ici i ⥤ Type u :=
  DirectedSystem.homFunctor X.p x y

/-- The object map of `homFunctor` is the fibre Hom-type after restriction along the bonding
map of that stage. -/
theorem homFunctor_obj {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} {i : I} (x y : X.p.Fiber (D.obj i)) (j : Set.Ici i) :
    (homFunctor x y).obj j =
      (restrictObj x (stageHom j.2) ⟶ restrictObj y (stageHom j.2)) := rfl

/-- The cocone leg sending a later-stage fibre morphism to its restriction along the cone
projection. -/
def restrictHomToLimit {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} (c : Cone D) {i : I} (x y : X.p.Fiber (D.obj i))
    (j : Set.Ici i)
    (φ : restrictObj x (stageHom j.2) ⟶ restrictObj y (stageHom j.2)) :
    restrictObj x (c.π.app i) ⟶ restrictObj y (c.π.app i) :=
  DirectedSystem.restrictHomToLimit X.p c x y j φ

/-- `restrictHomToLimit` is restriction along the cone projection, transported by
`restrictObj_cone`. -/
theorem restrictHomToLimit_apply {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} (c : Cone D) {i : I} (x y : X.p.Fiber (D.obj i))
    (j : Set.Ici i)
    (φ : restrictObj x (stageHom j.2) ⟶ restrictObj y (stageHom j.2)) :
    restrictHomToLimit c x y j φ =
      (restrictObj_cone c x j.2).inv ≫
        restrictHom φ (c.π.app j.1) ≫ (restrictObj_cone c y j.2).hom := rfl

/-- Restriction of fibre morphisms to the cone point commutes with stage transitions. -/
theorem homCocone_naturality {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} (c : Cone D) {i : I} (x y : X.p.Fiber (D.obj i))
    {j j' : Set.Ici i} (f : j ⟶ j') :
    (homFunctor x y).map f ≫ TypeCat.ofHom (restrictHomToLimit c x y j') =
      TypeCat.ofHom (restrictHomToLimit c x y j) ≫
        𝟙 (restrictObj x (c.π.app i) ⟶ restrictObj y (c.π.app i)) := by
  apply ConcreteCategory.hom_ext
  intro φ
  exact DirectedSystem.restrictHomToLimit_naturality X.p c x y f φ

/-- The canonical cocone from the directed Hom-diagram of a stage pair to the fibre Hom-type
over the cone point. -/
def homCocone {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} (c : Cone D) {i : I} (x y : X.p.Fiber (D.obj i)) :
    Cocone (homFunctor x y) :=
  DirectedSystem.homCocone X.p c x y

/-- The vertex of `homCocone` is the fibre Hom-type of the restrictions of `x` and `y` to the
cone point. -/
theorem homCocone_pt {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} (c : Cone D) {i : I} (x y : X.p.Fiber (D.obj i)) :
    (homCocone c x y).pt =
      (restrictObj x (c.π.app i) ⟶ restrictObj y (c.π.app i)) := rfl

/-- The components of `homCocone.ι` are `restrictHomToLimit`. -/
theorem homCocone_ι_app {X : GroupoidsOver S} {I : Type u} [Preorder I]
    {D : OrderDual I ⥤ Over S} (c : Cone D) {i : I} (x y : X.p.Fiber (D.obj i))
    (j : Set.Ici i) :
    (homCocone c x y).ι.app j = TypeCat.ofHom (restrictHomToLimit c x y j) := rfl

/-- A category fibred in groupoids over `(Sch/S)_fppf` is limit preserving when directed
affine inverse limits induce equivalences of fibre categories. -/
class LimitPreserving (X : GroupoidsOver S) : Prop where
  /-- Every fibre object over the affine limit is isomorphic to the restriction of a fibre
  object over some affine stage. -/
  exists_stage : ∀ {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ Over S) (c : Cone D), IsLimit c →
    (∀ i : I, IsAffine (D.obj i).left) → IsAffine c.pt.left →
    ∀ x : X.p.Fiber c.pt, ∃ (i : I) (xi : X.p.Fiber (D.obj i)),
      IsIsomorphic (restrictObj xi (c.π.app i)) x
  /-- Fibre Hom-types over the affine limit are the directed colimit of stage Hom-types. -/
  hom_isColimit : ∀ {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ Over S) (c : Cone D), IsLimit c →
    (∀ i : I, IsAffine (D.obj i).left) → IsAffine c.pt.left →
    ∀ (i : I) (x y : X.p.Fiber (D.obj i)),
      Nonempty (IsColimit (homCocone c x y))

namespace LimitPreserving

/-- Limit preservation means object descent from some affine stage together with the Hom-colimit
condition, both taken over directed affine inverse systems. -/
theorem spec (X : GroupoidsOver S) [LimitPreserving X]
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ Over S) (c : Cone D) (hc : IsLimit c)
    (hD : ∀ i : I, IsAffine (D.obj i).left) (hpt : IsAffine c.pt.left) :
    (∀ x : X.p.Fiber c.pt, ∃ (i : I) (xi : X.p.Fiber (D.obj i)),
        IsIsomorphic (restrictObj xi (c.π.app i)) x) ∧
      ∀ (i : I) (x y : X.p.Fiber (D.obj i)),
        Nonempty (IsColimit (homCocone c x y)) := by
  exact ⟨LimitPreserving.exists_stage D c hc hD hpt,
    LimitPreserving.hom_isColimit D c hc hD hpt⟩

/-- Being limit preserving is equivalent to object descent and Hom-colimits on every directed
affine inverse system over `S`. -/
theorem iff (X : GroupoidsOver S) :
    LimitPreserving X ↔
      (∀ {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
        (D : OrderDual I ⥤ Over S) (c : Cone D), IsLimit c →
        (∀ i : I, IsAffine (D.obj i).left) → IsAffine c.pt.left →
        ∀ x : X.p.Fiber c.pt, ∃ (i : I) (xi : X.p.Fiber (D.obj i)),
          IsIsomorphic (restrictObj xi (c.π.app i)) x) ∧
      ∀ {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
        (D : OrderDual I ⥤ Over S) (c : Cone D), IsLimit c →
        (∀ i : I, IsAffine (D.obj i).left) → IsAffine c.pt.left →
        ∀ (i : I) (x y : X.p.Fiber (D.obj i)),
          Nonempty (IsColimit (homCocone c x y)) := by
  constructor
  · intro h
    exact ⟨h.exists_stage, h.hom_isColimit⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, h₂⟩

/-- A limit-preserving category fibred in groupoids has object descent along directed affine
inverse limits. -/
theorem exists_stage_apply {X : GroupoidsOver S} [LimitPreserving X]
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ Over S) (c : Cone D) (hc : IsLimit c)
    (hD : ∀ i : I, IsAffine (D.obj i).left) (hpt : IsAffine c.pt.left)
    (x : X.p.Fiber c.pt) :
    ∃ (i : I) (xi : X.p.Fiber (D.obj i)),
      IsIsomorphic (restrictObj xi (c.π.app i)) x :=
  LimitPreserving.exists_stage D c hc hD hpt x

/-- A limit-preserving category fibred in groupoids has Hom-colimits along directed affine
inverse limits. -/
theorem hom_isColimit_apply {X : GroupoidsOver S} [LimitPreserving X]
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ Over S) (c : Cone D) (hc : IsLimit c)
    (hD : ∀ i : I, IsAffine (D.obj i).left) (hpt : IsAffine c.pt.left)
    (i : I) (x y : X.p.Fiber (D.obj i)) :
    Nonempty (IsColimit (homCocone c x y)) :=
  LimitPreserving.hom_isColimit D c hc hD hpt i x y

private theorem sliceId_fiber_subsingleton (V : Over S) :
    Subsingleton ((GroupoidsOver.slice (Over.mk (𝟙 S))).p.Fiber V) := by
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨A, f, rfl⟩ := Over.mk_surjective x
  obtain ⟨B, g, rfl⟩ := Over.mk_surjective y
  change A = V at hx
  change B = V at hy
  subst A
  subst B
  have hfg : f = g := Over.mkIdTerminal.hom_ext _ _
  cases hfg
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The identity slice `Over.mk (𝟙 S)` is limit preserving. -/
instance sliceId : LimitPreserving (GroupoidsOver.slice (Over.mk (𝟙 S))) where
  exists_stage D c hc hD hpt x := by
    obtain ⟨i⟩ := ‹Nonempty _›
    let xi : (GroupoidsOver.slice (Over.mk (𝟙 S))).p.Fiber (D.obj i) :=
      ⟨Over.mk (Over.homMk (D.obj i).hom), rfl⟩
    exact ⟨i, xi, ⟨eqToIso ((sliceId_fiber_subsingleton c.pt).elim _ _)⟩⟩
  hom_isColimit D c hc hD hpt i x y := by
    letI (V : Over S) := sliceId_fiber_subsingleton V
    letI (V : Over S) :
        IsDiscrete ((GroupoidsOver.slice (Over.mk (𝟙 S))).p.Fiber V) := by
      change IsDiscrete ((Over.forget (Over.mk (𝟙 S))).Fiber V)
      infer_instance
    letI : Subsingleton (homCocone c x y).pt := by
      change Subsingleton (restrictObj x (c.π.app i) ⟶ restrictObj y (c.π.app i))
      infer_instance
    letI (j : Set.Ici i) : Subsingleton ((homFunctor x y).obj j) := by
      change Subsingleton (restrictObj x (stageHom j.2) ⟶ restrictObj y (stageHom j.2))
      infer_instance
    refine ⟨Types.FilteredColimit.isColimitOf _ (homCocone c x y) ?_ ?_⟩
    · intro φ
      exact ⟨⟨i, le_rfl⟩, eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _⟩
    · intro j j' φ ψ h
      obtain ⟨k, hjk, hj'k⟩ := exists_ge_ge j.1 j'.1
      exact ⟨⟨k, j.2.trans hjk⟩, homOfLE hjk, homOfLE hj'k, Subsingleton.elim _ _⟩

/-- Read a slice-fibre object as an arrow from its specified base object. -/
private def sliceFiberArrow {U V : Over S}
    (x : (GroupoidsOver.slice U).p.Fiber V) : V ⟶ U :=
  eqToHom x.2.symm ≫ x.1.hom

set_option backward.isDefEq.respectTransparency false in
private theorem sliceFiberArrow_injective (U V : Over S) :
    Function.Injective (sliceFiberArrow (U := U) (V := V)) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  obtain ⟨A, f, rfl⟩ := Over.mk_surjective x
  obtain ⟨B, g, rfl⟩ := Over.mk_surjective y
  change A = V at hx
  change B = V at hy
  subst A
  subst B
  have hfg : f = g := by
    change 𝟙 V ≫ f = 𝟙 V ≫ g at h
    simpa only [Category.id_comp] using h
  cases hfg
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sliceFiberArrow_restrict {U V W : Over S}
    (x : (GroupoidsOver.slice U).p.Fiber V) (f : W ⟶ V) :
    sliceFiberArrow (restrictObj x f) = f ≫ sliceFiberArrow x := by
  let x₀ : {a : Over U // a.left = V} := x
  let r : {a : Over U // a.left = W} := restrictObj x f
  let φ : r.1 ⟶ x₀.1 := IsPreFibered.pullbackMap x.property f
  letI : (Over.forget U).IsHomLift f φ :=
    (IsPreFibered.pullbackMap.IsCartesian x.property f).toIsHomLift
  have hφ : φ.left = eqToHom r.2 ≫ f ≫ eqToHom x₀.2.symm :=
    IsHomLift.fac' (Over.forget U) f φ
  change eqToHom r.2.symm ≫ r.1.hom = f ≫ (eqToHom x₀.2.symm ≫ x₀.1.hom)
  rw [← Over.w φ, hφ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical slice of a scheme locally of finite presentation over `S` is limit
preserving. -/
instance slice {U : Over S} [LocallyOfFinitePresentation U.hom] :
    LimitPreserving (GroupoidsOver.slice U) where
  exists_stage D c hc hD hpt x := by
    letI (j : _) : IsAffine (D.obj j).left := hD j
    have ht := isColimitOfPreserves (yoneda.obj U) hc.op
    obtain ⟨j, f, hf⟩ := Types.jointly_surjective_of_isColimit ht (sliceFiberArrow x)
    let xi : (GroupoidsOver.slice U).p.Fiber (D.obj j.unop) := ⟨Over.mk f, rfl⟩
    refine ⟨j.unop, xi, ⟨eqToIso (sliceFiberArrow_injective U c.pt ?_)⟩⟩
    rw [sliceFiberArrow_restrict]
    simpa [xi, sliceFiberArrow] using hf
  hom_isColimit D c hc hD hpt i x y := by
    letI (j : _) : IsAffine (D.obj j).left := hD j
    letI (V : Over S) : IsDiscrete ((GroupoidsOver.slice U).p.Fiber V) := by
      change IsDiscrete ((Over.forget U).Fiber V)
      infer_instance
    letI : Subsingleton (homCocone c x y).pt := by
      change Subsingleton (restrictObj x (c.π.app i) ⟶ restrictObj y (c.π.app i))
      infer_instance
    letI (j : Set.Ici i) : Subsingleton ((homFunctor x y).obj j) := by
      change Subsingleton (restrictObj x (stageHom j.2) ⟶ restrictObj y (stageHom j.2))
      infer_instance
    have ht := isColimitOfPreserves (yoneda.obj U) hc.op
    refine ⟨Types.FilteredColimit.isColimitOf _ (homCocone c x y) ?_ ?_⟩
    · intro φ
      have heq := congrArg sliceFiberArrow (IsDiscrete.eq_of_hom φ)
      rw [sliceFiberArrow_restrict, sliceFiberArrow_restrict] at heq
      obtain ⟨j, f, hf⟩ :=
        (Types.FilteredColimit.isColimit_eq_iff' ht (sliceFiberArrow x)
          (sliceFiberArrow y)).mp heq
      have hi : i ≤ j.unop := leOfHom f.unop
      have hstage : D.map f.unop = stageHom hi :=
        congrArg D.map (Subsingleton.elim _ _)
      have hres : sliceFiberArrow (restrictObj x (stageHom hi)) =
          sliceFiberArrow (restrictObj y (stageHom hi)) := by
        rw [sliceFiberArrow_restrict, sliceFiberArrow_restrict, ← hstage]
        exact hf
      exact ⟨⟨j.unop, hi⟩, eqToHom (sliceFiberArrow_injective U (D.obj j.unop) hres),
        Subsingleton.elim _ _⟩
    · intro j j' φ ψ h
      obtain ⟨k, hjk, hj'k⟩ := exists_ge_ge j.1 j'.1
      exact ⟨⟨k, j.2.trans hjk⟩, homOfLE hjk, homOfLE hj'k, Subsingleton.elim _ _⟩

/-- Limit preservation of a category fibred in groupoids implies that its structure morphism
to `(Sch/S)_fppf` is limit preserving on objects. -/
instance toLimitPreservingOnObjects {X : GroupoidsOver S} [LimitPreserving X] :
    Hom.LimitPreservingOnObjects (baseProjection.{u + 1, u, u + 1} X) where
  exists_solution D c hc hD hpt i prob := by
    have hbase (V : Over S) :
        Subsingleton ((base.{u + 1, u, u + 1} (Over S)).p.Fiber V) := by
      constructor
      intro x y
      apply Subtype.ext
      apply ULift.ext
      exact x.2.trans y.2.symm
    obtain ⟨k, xk, ⟨e⟩⟩ := LimitPreserving.exists_stage D c hc hD hpt prob.x
    obtain ⟨j, hij, hkj⟩ := exists_ge_ge i k
    letI := hbase (D.obj j)
    let cand : Candidate prob :=
      { i' := j
        hi := hij
        x' := restrictObj xk (stageHom hkj)
        β := restrictObj_cone c xk hkj ≪≫ e
        γ' := eqToIso (Subsingleton.elim _ _) }
    letI : IsDiscrete ((base.{u + 1, u, u + 1} (Over S)).p.Fiber c.pt) := by
      change IsDiscrete ((Cat.ObjULift.down.{u + 1, u, u + 1} (Over S)).Fiber c.pt)
      infer_instance
    refine ⟨cand, ?_⟩
    exact ⟨Subsingleton.elim _ _⟩

end LimitPreserving

end AlgebraicGeometry.Groupoids
