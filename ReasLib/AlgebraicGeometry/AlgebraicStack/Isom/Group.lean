module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import ReasLib.CategoryTheory.Monoidal.Cartesian.PseudoTorsor
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Isom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Product
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Isom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Group and action structures on Isom algebraic spaces

The diagonal Isom space `Isom_X(y, y)` is a group algebraic space over `T` via
identity, composition, and inversion of fibre isomorphisms. Off the diagonal,
`Isom_X(x, y)` carries the postcomposition action of `Isom_X(y, y)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Functor Limits
open FiberedCategoryOver.Groupoids
open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Isom

universe uC vC uP vP
private theorem presheafHom_map_id {C : Type uC} [Category.{vC} C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP})
    {U : C} (x : F.obj (.mk (op U))) {W W' : (Over U)ᵒᵖ} (f : W ⟶ W') :
    (F.presheafHom x x).map f (𝟙 _) = 𝟙 _ := by
  change Pseudofunctor.LocallyDiscreteOpToCat.pullHom (𝟙 _)
    f.unop.left W'.unop.hom W'.unop.hom f.unop.w f.unop.w = 𝟙 _
  let e := F.mapComp' W.unop.hom.op.toLoc f.unop.left.op.toLoc
    W'.unop.hom.op.toLoc (by
      simpa only [op_comp, Quiver.Hom.comp_toLoc] using
        congrArg (fun k => k.op.toLoc) f.unop.w)
  exact (congrArg
    (fun k => e.hom.toNatTrans.app x ≫ k ≫ e.inv.toNatTrans.app x)
    ((F.map f.unop.left.op.toLoc).toFunctor.map_id _)).trans
      ((congrArg (fun k => e.hom.toNatTrans.app x ≫ k)
        (Category.id_comp (e.inv.toNatTrans.app x))).trans
          (Cat.Hom.hom_inv_id_toNatTrans_app e x))


/-- Composition of fibre isomorphisms, as a pointwise operation on
`Functor.isomorphismPresheaf`. -/
def isomComp {S : Scheme.{u}} {X : GroupoidsOver S} {T : Over S}
    {x y z : X.p.Fiber T} {W : (Over T)ᵒᵖ}
    (φ : (Functor.isomorphismPresheaf X.p x y).obj W)
    (ψ : (Functor.isomorphismPresheaf X.p y z).obj W) :
    (Functor.isomorphismPresheaf X.p x z).obj W := by
  letI : IsIso φ.1 := φ.property
  letI : IsIso ψ.1 := ψ.property
  refine ⟨φ.1 ≫ ψ.1, ?_⟩
  change IsIso (φ.1 ≫ ψ.1)
  infer_instance

/-- Inversion of a fibre isomorphism, as a pointwise operation on
`Functor.isomorphismPresheaf`. -/
def isomInv {S : Scheme.{u}} {X : GroupoidsOver S} {T : Over S}
    {x y : X.p.Fiber T} {W : (Over T)ᵒᵖ}
    (φ : (Functor.isomorphismPresheaf X.p x y).obj W) :
    (Functor.isomorphismPresheaf X.p y x).obj W :=
  have : IsIso φ.1 := φ.property
  ⟨_root_.CategoryTheory.inv φ.1, by
    change IsIso (_root_.CategoryTheory.inv φ.1)
    infer_instance⟩

/-- Composition of fibre isomorphisms on `isomOverLeft` sections. -/
def isomOverLeftComp {S : Scheme.{u}} {X : GroupoidsOver S} {T : Over S}
    {x y z : X.p.Fiber T} {W : (Over T.left)ᵒᵖ}
    (φ : (isomOverLeft x y).obj W) (ψ : (isomOverLeft y z).obj W) :
    (isomOverLeft x z).obj W :=
  isomComp φ ψ

/-- Inversion of fibre isomorphisms on `isomOverLeft` sections. -/
def isomOverLeftInv {S : Scheme.{u}} {X : GroupoidsOver S} {T : Over S}
    {x y : X.p.Fiber T} {W : (Over T.left)ᵒᵖ}
    (φ : (isomOverLeft x y).obj W) : (isomOverLeft y x).obj W :=
  isomInv φ

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of sections commutes with composition of fibre isomorphisms. -/
theorem isomOverLeftComp_map {S : Scheme.{u}} {X : GroupoidsOver S} {T : Over S}
    {x y z : X.p.Fiber T} {W W' : (Over T.left)ᵒᵖ} (f : W ⟶ W')
    (φ : (isomOverLeft x y).obj W) (ψ : (isomOverLeft y z).obj W) :
    (isomOverLeft x z).map f (isomOverLeftComp φ ψ) =
      isomOverLeftComp ((isomOverLeft x y).map f φ) ((isomOverLeft y z).map f ψ) := by
  apply Subtype.ext
  let g := T.iteratedSliceEquiv.inverse.map f.unop
  let h := (T.iteratedSliceEquiv.inverse.obj W'.unop).hom
  change Pseudofunctor.LocallyDiscreteOpToCat.pullHom (φ.1 ≫ ψ.1) g.left h h g.w g.w =
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ.1 g.left h h g.w g.w ≫
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom ψ.1 g.left h h g.w g.w
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  simp only [Functor.map_comp, Category.assoc,
    ← reassoc_of% Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app,
    Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of sections commutes with inversion of fibre isomorphisms. -/
theorem isomOverLeftInv_map {S : Scheme.{u}} {X : GroupoidsOver S} {T : Over S}
    {x y : X.p.Fiber T} {W W' : (Over T.left)ᵒᵖ} (f : W ⟶ W')
    (φ : (isomOverLeft x y).obj W) :
    (isomOverLeft y x).map f (isomOverLeftInv φ) =
      isomOverLeftInv ((isomOverLeft x y).map f φ) := by
  apply Subtype.ext
  letI : IsIso φ.1 := φ.property
  let g := T.iteratedSliceEquiv.inverse.map f.unop
  let h := (T.iteratedSliceEquiv.inverse.obj W'.unop).hom
  letI : IsIso (Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ.1 g.left h h g.w g.w) :=
    ((isomOverLeft x y).map f φ).property
  change Pseudofunctor.LocallyDiscreteOpToCat.pullHom (CategoryTheory.inv φ.1)
      g.left h h g.w g.w =
    CategoryTheory.inv (Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ.1 g.left h h g.w g.w)
  apply IsIso.eq_inv_of_hom_inv_id
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  simp only [Category.assoc, ← reassoc_of% Cat.Hom₂.comp_app,
    Iso.inv_hom_id, Cat.Hom₂.id_app, Category.id_comp,
    ← Functor.map_comp_assoc, IsIso.hom_inv_id]
  change ((Functor.fiberPseudofunctor X.p).presheafHom x x).map g.op (𝟙 _) = 𝟙 _
  exact presheafHom_map_id (Functor.fiberPseudofunctor X.p) x g.op

/-- Identity isomorphism of `y` as a section of `Isom_X(y, y)` over `T`. -/
def identitySliceSection {S : Scheme.{u}} {X : GroupoidsOver S} {T : Over S}
    (y : X.p.Fiber T) :
    (Functor.isomorphismPresheaf X.p y y).obj (op (Over.mk (𝟙 T))) :=
  ⟨(Functor.fiberPseudofunctor X.p).presheafHomObjHomEquiv (𝟙 y), by
    let e := (Cat.Hom.toNatIso
      ((Functor.fiberPseudofunctor X.p).mapId (.mk (op T)))).symm.app y
    exact (e.symm ≪≫ (Iso.refl _ ≪≫ e)).isIso_hom⟩

/-- Identity isomorphism of `y`, transported to a section of `isomOverLeft y y`
over `T`. -/
def identitySection {S : Scheme.{u}} {X : GroupoidsOver S} {T : Over S}
    (y : X.p.Fiber T) :
    (isomOverLeft y y).obj (op (Over.mk (𝟙 T.left))) :=
  (Functor.isomorphismPresheaf X.p y y).map
    (T.iteratedSliceEquiv.unitIso.app (Over.mk (𝟙 T))).inv.op
    (identitySliceSection y)

/-- The identity section of `Isom_X(y, y)` as a morphism from `T`. -/
def oneLeft {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) :
    selfSpace T ⟶ isomSpace y y :=
  yonedaEquiv.symm (identitySection y)

private theorem homCongr_id {C : Type uC} [Category.{vC} C]
    {A B : C} (e : A ≅ B) : Iso.homCongr e e (𝟙 A) = 𝟙 B := by
  change e.inv ≫ 𝟙 A ≫ e.hom = 𝟙 B
  simp only [Category.id_comp, Iso.inv_hom_id]

/-- The unit section evaluates to the identity in every fibre. -/
theorem oneLeft_app_val {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) (W : (Over T.left)ᵒᵖ)
    (s : (selfSpace T).functorOfPoints.obj W) :
    ((oneLeft y).app W s).1 = 𝟙 _ := by
  let F := Functor.fiberPseudofunctor X.p
  let a := (T.iteratedSliceEquiv.unitIso.app (Over.mk (𝟙 T))).inv
  let g := T.iteratedSliceEquiv.inverse.map s
  have hId : F.presheafHomObjHomEquiv (𝟙 y) = 𝟙 _ :=
    homCongr_id ((Cat.Hom.toNatIso (F.mapId (.mk (op T)))).symm.app y)
  change (F.presheafHom y y).map g.op
    ((F.presheafHom y y).map a.op (F.presheafHomObjHomEquiv (𝟙 y))) = 𝟙 _
  exact (congrArg (fun k => (F.presheafHom y y).map g.op
    ((F.presheafHom y y).map a.op k)) hId).trans
      ((congrArg (fun k => (F.presheafHom y y).map g.op k)
        (presheafHom_map_id F y a.op)).trans (presheafHom_map_id F y g.op))

/-- The unit morphism of `Isom_X(y, y)` over `T`. -/
def oneHom {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) :
    𝟙_ (Over (selfSpace T)) ⟶ isomOver y y :=
  Over.homMk (oneLeft y) (by
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro s
    apply Over.OverMorphism.ext
    change W.unop.hom = s.left
    exact (Over.w s).symm.trans (Category.comp_id s.left))

/-- The underlying algebraic-space map of `oneHom y` is `oneLeft y`. -/
theorem oneHom_left {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) :
    (oneHom y).left = oneLeft y :=
  rfl

/-- The unit evaluates to the identity after any morphism into the tensor unit. -/
theorem oneHom_comp_app_val {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) {R : Over (selfSpace T)}
    (k : R ⟶ 𝟙_ (Over (selfSpace T))) (W : (Over T.left)ᵒᵖ)
    (p : R.left.functorOfPoints.obj W) :
    ((k ≫ oneHom y).left.app W p).1 = 𝟙 _ :=
  oneLeft_app_val y W (k.left.app W p)

private theorem isomOver_hom_ext {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {T : Over S} {x y : X.p.Fiber T} {R : Over (selfSpace T)}
    {f g : R ⟶ isomOver x y}
    (h : ∀ (W : (Over T.left)ᵒᵖ) (p : R.left.functorOfPoints.obj W),
      (f.left.app W p).1 = (g.left.app W p).1) : f = g := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext W
  apply ConcreteCategory.hom_ext
  intro p
  exact Subtype.ext (h W p)

/-- Multiplication of `Isom_X(y, y)` on the explicit product of functors of
points, by composition of fibre isomorphisms: a pair `(φ, ψ)` is sent
to `ψ ≫ φ`. -/
def mulOnProduct {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) :
    AlgebraicSpace.product (isomSpace y y) (isomSpace y y) ⟶ isomSpace y y where
  app W := ↾fun p ↦
    isomOverLeftComp
      ((AlgebraicSpace.productSnd (isomSpace y y) (isomSpace y y)).app W p)
      ((AlgebraicSpace.productFst (isomSpace y y) (isomSpace y y)).app W p)
  naturality := by
    intro W W' f
    apply ConcreteCategory.hom_ext
    intro p
    exact (congrArg₂ isomOverLeftComp
      ((AlgebraicSpace.productSnd (isomSpace y y) (isomSpace y y)).naturality_apply f p)
      ((AlgebraicSpace.productFst (isomSpace y y) (isomSpace y y)).naturality_apply f p)).trans
        (isomOverLeftComp_map f _ _).symm

/-- The component of `mulOnProduct y` sends a pair `(φ, ψ)` to `ψ ≫ φ`. -/
theorem mulOnProduct_app {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {T : Over S} (y : X.p.Fiber T) (W : (Over T.left)ᵒᵖ)
    (p : (AlgebraicSpace.product (isomSpace y y) (isomSpace y y)).functorOfPoints.obj W) :
    (mulOnProduct y).app W p =
      isomOverLeftComp
        ((AlgebraicSpace.productSnd (isomSpace y y) (isomSpace y y)).app W p)
        ((AlgebraicSpace.productFst (isomSpace y y) (isomSpace y y)).app W p) :=
  rfl

/-- The pairing of cartesian projections of `isomOver y y ⊗ isomOver y y` into
the explicit product of functors of points. -/
def tensorToProduct {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) :
    (isomOver y y ⊗ isomOver y y).left ⟶
      AlgebraicSpace.product (isomSpace y y) (isomSpace y y) :=
  AlgebraicSpace.productLift
    (fst (isomOver y y) (isomOver y y)).left
    (snd (isomOver y y) (isomOver y y)).left

/-- The multiplication morphism of `Isom_X(y, y)` over `T`. -/
def mulHom {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) :
    isomOver y y ⊗ isomOver y y ⟶ isomOver y y :=
  Over.homMk (tensorToProduct y ≫ mulOnProduct y) (by
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro s
    apply Over.OverMorphism.ext
    rfl)

/-- The underlying algebraic-space map of `mulHom y` is the composite of
`tensorToProduct y` with composition of isomorphisms. -/
theorem mulHom_left {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) :
    (mulHom y).left = tensorToProduct y ≫ mulOnProduct y :=
  rfl

/-- Inversion on `Isom_X(y, y)`, by inversion of fibre isomorphisms. -/
def invLeft {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) :
    isomSpace y y ⟶ isomSpace y y where
  app W := ↾fun φ ↦ isomOverLeftInv φ
  naturality := by
    intro W W' f
    apply ConcreteCategory.hom_ext
    intro p
    exact (isomOverLeftInv_map f p).symm

/-- The inverse morphism of `Isom_X(y, y)` over `T`. -/
def invHom {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) :
    isomOver y y ⟶ isomOver y y :=
  Over.homMk (invLeft y) (by
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro s
    apply Over.OverMorphism.ext
    rfl)

/-- The underlying algebraic-space map of `invHom y` is `invLeft y`. -/
theorem invHom_left {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) :
    (invHom y).left = invLeft y :=
  rfl

/-- Inversion after any morphism is pointwise inversion of fibre isomorphisms. -/
theorem invHom_comp_app {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) {R : Over (selfSpace T)}
    (k : R ⟶ isomOver y y) (W : (Over T.left)ᵒᵖ)
    (p : R.left.functorOfPoints.obj W) :
    (k ≫ invHom y).left.app W p = isomOverLeftInv (k.left.app W p) :=
  rfl

/-- Multiplication after any morphism is pointwise composition in reverse order. -/
theorem mulHom_comp_app {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) {R : Over (selfSpace T)}
    (k : R ⟶ isomOver y y ⊗ isomOver y y) (W : (Over T.left)ᵒᵖ)
    (p : R.left.functorOfPoints.obj W) :
    ((k ≫ mulHom y).left).app W p =
      isomOverLeftComp ((k ≫ snd _ _).left.app W p)
        ((k ≫ fst _ _).left.app W p) := by
  change isomOverLeftComp
    ((AlgebraicSpace.productSnd _ _).app W ((tensorToProduct y).app W (k.left.app W p)))
    ((AlgebraicSpace.productFst _ _).app W ((tensorToProduct y).app W (k.left.app W p))) = _
  have h₁ := congrArg (fun f => f.app W (k.left.app W p))
    (AlgebraicSpace.productSnd_lift
      (fst (isomOver y y) (isomOver y y)).left
      (snd (isomOver y y) (isomOver y y)).left)
  have h₂ := congrArg (fun f => f.app W (k.left.app W p))
    (AlgebraicSpace.productFst_lift
      (fst (isomOver y y) (isomOver y y)).left
      (snd (isomOver y y) (isomOver y y)).left)
  exact congrArg₂ isomOverLeftComp h₁ h₂


/-- The canonical group-object structure on `Isom_X(y, y)` over `T`. -/
instance instGrpObj_isomOver {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {T : Over S} (y : X.p.Fiber T) :
    GrpObj (isomOver y y) where
  one := oneHom y
  mul := mulHom y
  inv := invHom y
  one_mul := by
    apply isomOver_hom_ext
    intro W p
    rw [mulHom_comp_app, whiskerRight_snd, whiskerRight_fst, leftUnitor_hom]
    exact (congrArg (fun k => ((snd (𝟙_ (Over (selfSpace T))) (isomOver y y)).left.app W p).1 ≫ k)
      (oneHom_comp_app_val y (fst _ _) W p)).trans (Category.comp_id _)
  mul_one := by
    apply isomOver_hom_ext
    intro W p
    rw [mulHom_comp_app, whiskerLeft_snd, whiskerLeft_fst, rightUnitor_hom]
    exact (congrArg (fun k => k ≫ ((fst (isomOver y y) (𝟙_ (Over (selfSpace T)))).left.app W p).1)
      (oneHom_comp_app_val y (snd _ _) W p)).trans (Category.id_comp _)
  mul_assoc := by
    apply Over.OverMorphism.ext
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro p
    rw [mulHom_comp_app, whiskerRight_snd, whiskerRight_fst, mulHom_comp_app]
    rw [← Category.assoc (α_ _ _ _).hom (_ ◁ mulHom y) (mulHom y), mulHom_comp_app]
    simp only [Category.assoc, whiskerLeft_snd, whiskerLeft_fst]
    rw [← Category.assoc (α_ _ _ _).hom (snd _ _) (mulHom y), mulHom_comp_app]
    simp only [Category.assoc, associator_hom_snd_snd,
      associator_hom_snd_fst, associator_hom_fst]
    apply Subtype.ext
    exact (Category.assoc _ _ _).symm
  left_inv := by
    apply isomOver_hom_ext
    intro W p
    letI : IsIso p.1 := p.property
    rw [mulHom_comp_app, lift_snd, lift_fst]
    change p.1 ≫ CategoryTheory.inv p.1 =
      ((toUnit (isomOver y y) ≫ oneHom y).left.app W p).1
    exact (IsIso.hom_inv_id p.1).trans (oneHom_comp_app_val y _ W p).symm
  right_inv := by
    apply isomOver_hom_ext
    intro W p
    letI : IsIso p.1 := p.property
    rw [mulHom_comp_app, lift_snd, lift_fst]
    change CategoryTheory.inv p.1 ≫ p.1 =
      ((toUnit (isomOver y y) ≫ oneHom y).left.app W p).1
    exact (IsIso.inv_hom_id p.1).trans (oneHom_comp_app_val y _ W p).symm

/-- The group algebraic space `Isom_X(y, y)` over `T`. -/
def automorphismGroup {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (y : X.p.Fiber T) :
    GroupAlgebraicSpace (selfSpace T) :=
  ⟨isomOver y y⟩

/-- Postcomposition of an isomorphism `x ⟶ y` by an automorphism of `y`, on
the explicit product of functors of points. -/
def smulOnProduct {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (x y : X.p.Fiber T) :
    AlgebraicSpace.product (isomSpace y y) (isomSpace x y) ⟶ isomSpace x y where
  app W := ↾fun p ↦
    isomOverLeftComp
      ((AlgebraicSpace.productSnd (isomSpace y y) (isomSpace x y)).app W p)
      ((AlgebraicSpace.productFst (isomSpace y y) (isomSpace x y)).app W p)
  naturality := by
    intro W W' f
    apply ConcreteCategory.hom_ext
    intro p
    exact (congrArg₂ isomOverLeftComp
      ((AlgebraicSpace.productSnd (isomSpace y y) (isomSpace x y)).naturality_apply f p)
      ((AlgebraicSpace.productFst (isomSpace y y) (isomSpace x y)).naturality_apply f p)).trans
        (isomOverLeftComp_map f _ _).symm

/-- The component of `smulOnProduct x y` is postcomposition of the `Isom_X(x, y)`
section by the `Isom_X(y, y)` section. -/
theorem smulOnProduct_app {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {T : Over S} (x y : X.p.Fiber T) (W : (Over T.left)ᵒᵖ)
    (p : (AlgebraicSpace.product (isomSpace y y) (isomSpace x y)).functorOfPoints.obj W) :
    (smulOnProduct x y).app W p =
      isomOverLeftComp
        ((AlgebraicSpace.productSnd (isomSpace y y) (isomSpace x y)).app W p)
        ((AlgebraicSpace.productFst (isomSpace y y) (isomSpace x y)).app W p) :=
  rfl

/-- The pairing of cartesian projections of `isomOver y y ⊗ isomOver x y` into
the explicit product of functors of points. -/
def smulTensorToProduct {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (x y : X.p.Fiber T) :
    (isomOver y y ⊗ isomOver x y).left ⟶
      AlgebraicSpace.product (isomSpace y y) (isomSpace x y) :=
  AlgebraicSpace.productLift
    (fst (isomOver y y) (isomOver x y)).left
    (snd (isomOver y y) (isomOver x y)).left

/-- The action morphism of `Isom_X(y, y)` on `Isom_X(x, y)` over `T`. -/
def smulHom {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (x y : X.p.Fiber T) :
    isomOver y y ⊗ isomOver x y ⟶ isomOver x y :=
  Over.homMk (smulTensorToProduct x y ≫ smulOnProduct x y) (by
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro s
    apply Over.OverMorphism.ext
    rfl)

/-- The underlying algebraic-space map of `smulHom x y` is the composite of
`smulTensorToProduct x y` with postcomposition of isomorphisms. -/
theorem smulHom_left {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (x y : X.p.Fiber T) :
    (smulHom x y).left = smulTensorToProduct x y ≫ smulOnProduct x y :=
  rfl

/-- The action after any morphism is pointwise postcomposition. -/
theorem smulHom_comp_app {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (x y : X.p.Fiber T) {R : Over (selfSpace T)}
    (k : R ⟶ isomOver y y ⊗ isomOver x y) (W : (Over T.left)ᵒᵖ)
    (p : R.left.functorOfPoints.obj W) :
    (k ≫ smulHom x y).left.app W p =
      isomOverLeftComp ((k ≫ snd _ _).left.app W p)
        ((k ≫ fst _ _).left.app W p) := by
  change isomOverLeftComp
    ((AlgebraicSpace.productSnd _ _).app W ((smulTensorToProduct x y).app W (k.left.app W p)))
    ((AlgebraicSpace.productFst _ _).app W ((smulTensorToProduct x y).app W (k.left.app W p))) = _
  have h₁ := congrArg (fun f => f.app W (k.left.app W p))
    (AlgebraicSpace.productSnd_lift
      (fst (isomOver y y) (isomOver x y)).left
      (snd (isomOver y y) (isomOver x y)).left)
  have h₂ := congrArg (fun f => f.app W (k.left.app W p))
    (AlgebraicSpace.productFst_lift
      (fst (isomOver y y) (isomOver x y)).left
      (snd (isomOver y y) (isomOver x y)).left)
  exact congrArg₂ isomOverLeftComp h₁ h₂

/-- The canonical module-object structure of `Isom_X(y, y)` on `Isom_X(x, y)`. -/
instance instModObj_isomOver {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {T : Over S} (x y : X.p.Fiber T) :
    ModObj (isomOver y y) (isomOver x y) where
  smul := smulHom x y
  one_smul := by
    change (oneHom y ▷ isomOver x y) ≫ smulHom x y = (λ_ (isomOver x y)).hom
    apply isomOver_hom_ext
    intro W p
    rw [smulHom_comp_app, whiskerRight_snd, whiskerRight_fst, leftUnitor_hom]
    exact (congrArg (fun k => ((snd (𝟙_ (Over (selfSpace T))) (isomOver x y)).left.app W p).1 ≫ k)
      (oneHom_comp_app_val y (fst _ _) W p)).trans (Category.comp_id _)
  mul_smul := by
    change (mulHom y ▷ isomOver x y) ≫ smulHom x y =
      (α_ (isomOver y y) (isomOver y y) (isomOver x y)).hom ≫
        (isomOver y y ◁ smulHom x y) ≫ smulHom x y
    apply isomOver_hom_ext
    intro W p
    rw [smulHom_comp_app, whiskerRight_snd, whiskerRight_fst, mulHom_comp_app]
    rw [← Category.assoc (α_ _ _ _).hom (_ ◁ smulHom x y) (smulHom x y), smulHom_comp_app]
    simp only [Category.assoc, whiskerLeft_snd, whiskerLeft_fst]
    rw [← Category.assoc (α_ _ _ _).hom (snd _ _) (smulHom x y), smulHom_comp_app]
    simp only [Category.assoc, associator_hom_snd_snd,
      associator_hom_snd_fst, associator_hom_fst]
    exact (Category.assoc _ _ _).symm

/-- The module structure of `automorphismGroup y` on `isomOver x y`. -/
instance instModObj_automorphismGroup {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {T : Over S} (x y : X.p.Fiber T) :
    ModObj (automorphismGroup y).X (isomOver x y) :=
  instModObj_isomOver x y

/-- The action of `Isom_X(y, y)` on `Isom_X(x, y)` over `T`. -/
def action {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (x y : X.p.Fiber T) :
    GroupAlgebraicSpace.Action (automorphismGroup y) :=
  GroupAlgebraicSpace.Action.of (automorphismGroup y) (isomOver x y)

/-- The underlying object of `action x y` is `isomOver x y`. -/
theorem action_X {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {T : Over S} (x y : X.p.Fiber T) :
    (action x y).X = isomOver x y :=
  rfl

/-- The carrier of the automorphism group algebraic space of `y` is its Isom space over `T`. -/
@[stacks 04YP]
theorem automorphismGroup_X {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {T : Over S} (y : X.p.Fiber T) :
    (automorphismGroup y).X = isomOver y y :=
  rfl

/-- The postcomposition action on `Isom_X(x, y)` is a pseudo-torsor under the automorphism
group algebraic space of `y` over `T`. -/
@[stacks 04YP, instance]
instance instIsPseudoTorsor_action {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {T : Over S} (x y : X.p.Fiber T) :
    Mod.IsPseudoTorsor (action x y) := by
  constructor
  rw [ModObj.isIso_leftSMul_iff]
  change ∀ (R : Over (selfSpace T)) (a b : R ⟶ isomOver x y),
    ∃! g : R ⟶ isomOver y y, g • a = b
  intro R a b
  let gLeft : R.left ⟶ isomSpace y y :=
    { app W := ↾fun p ↦
        isomOverLeftComp (isomOverLeftInv (a.left.app W p)) (b.left.app W p)
      naturality := by
        intro W W' f
        apply ConcreteCategory.hom_ext
        intro p
        change isomOverLeftComp
          (isomOverLeftInv (a.left.app W' (R.left.functorOfPoints.map f p)))
          (b.left.app W' (R.left.functorOfPoints.map f p)) =
            (isomOverLeft y y).map f
              (isomOverLeftComp (isomOverLeftInv (a.left.app W p)) (b.left.app W p))
        rw [isomOverLeftComp_map, isomOverLeftInv_map,
          a.left.naturality_apply, b.left.naturality_apply]
        rfl }
  let g : R ⟶ isomOver y y := Over.homMk gLeft (by
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro p
    apply Over.OverMorphism.ext
    change W.unop.hom = (R.hom.app W p).left
    exact (Over.w (R.hom.app W p)).symm.trans (Category.comp_id _))
  refine ⟨g, ?_, ?_⟩
  · change lift g a ≫ smulHom x y = b
    apply isomOver_hom_ext
    intro W p
    letI : IsIso (a.left.app W p).1 := (a.left.app W p).property
    rw [smulHom_comp_app, lift_snd, lift_fst]
    change (a.left.app W p).1 ≫
      (CategoryTheory.inv (a.left.app W p).1 ≫ (b.left.app W p).1) = (b.left.app W p).1
    exact IsIso.hom_inv_id_assoc _ _
  · intro g' hg'
    change lift g' a ≫ smulHom x y = b at hg'
    apply isomOver_hom_ext
    intro W p
    letI : IsIso (a.left.app W p).1 := (a.left.app W p).property
    have h := congrArg (fun f : R ⟶ isomOver x y => (f.left.app W p).1) hg'
    rw [smulHom_comp_app, lift_snd, lift_fst] at h
    change (g'.left.app W p).1 =
      CategoryTheory.inv (a.left.app W p).1 ≫ (b.left.app W p).1
    exact (IsIso.eq_inv_comp _).2 h

end AlgebraicGeometry.AlgebraicStack.Isom
