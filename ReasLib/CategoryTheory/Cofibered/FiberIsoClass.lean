module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Types.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import ReasLib.CategoryTheory.Cofibered.InGroupoids
public import ReasLib.CategoryTheory.Cofibered.Fiber
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pushforward

/-!
# Fiberwise isomorphism-class functors of cofibered categories

A category cofibered in groupoids `p : F ⥤ C` determines a covariant functor sending `U` to the
isomorphism classes of the fibre `p.Fiber U`, with action by pushforward. A morphism of cofibered
categories induces a natural transformation of these functors.
-/

@[expose] public section

universe u v uF vF

namespace CategoryTheory

open Opposite
open Functor Fiber
open scoped BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {F : Type uF} [Category.{vF} F]

/-- Opposing an explicit vertical isomorphism preserves its represented fibre class. -/
private theorem fromOpFiber_class_eq (p : F ⥤ C) {U : C}
    {x y : p.op.Fiber (op U)} (e : x.val ≅ y.val)
    [p.op.IsHomLift (𝟙 (op U)) e.hom] [p.op.IsHomLift (𝟙 (op U)) e.inv] :
    (Quotient.mk'' (Functor.fromOpFiber p x) :
      isomorphismClasses.obj (Cat.of (p.Fiber U))) =
        Quotient.mk'' (Functor.fromOpFiber p y) := by
  apply Quotient.sound
  refine ⟨{ hom := Functor.fromOpFiberHom p ⟨e.inv, inferInstance⟩
            inv := Functor.fromOpFiberHom p ⟨e.hom, inferInstance⟩
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · apply Functor.Fiber.hom_ext
    change e.inv.unop ≫ e.hom.unop = 𝟙 _
    simpa only [unop_comp, unop_id] using congrArg Quiver.Hom.unop e.hom_inv_id
  · apply Functor.Fiber.hom_ext
    change e.hom.unop ≫ e.inv.unop = 𝟙 _
    simpa only [unop_comp, unop_id] using congrArg Quiver.Hom.unop e.inv_hom_id

/-- Pushforward induces a map between the isomorphism classes of the standard fibres. -/
noncomputable def Functor.fiberIsoClassMap (p : F ⥤ C) [IsFibered.InGroupoids p.op]
    {U V : C} (f : U ⟶ V) :
    isomorphismClasses.obj (Cat.of (p.Fiber U)) ⟶
      isomorphismClasses.obj (Cat.of (p.Fiber V)) :=
  TypeCat.ofHom (Functor.pushforwardFiberFunctor p (Functor.cleavageOp p) f).isoClassesMap

/-- Pushforward on fibrewise isomorphism classes preserves the identity base arrow. -/
theorem Functor.fiberIsoClassMap.id (p : F ⥤ C) [IsFibered.InGroupoids p.op] (U : C) :
    Functor.fiberIsoClassMap p (𝟙 U) = 𝟙 (isomorphismClasses.obj (Cat.of (p.Fiber U))) := by
  apply TypeCat.homEquiv.injective
  funext q
  refine Quotient.inductionOn q fun x => ?_
  let χ := Functor.cleavageOp p
  let z := Functor.toOpFiber p x
  letI : p.op.IsStronglyCartesian (𝟙 (op U)) (χ.cartesianHom (𝟙 (op U)) z) :=
    (χ.reindexLift (𝟙 (op U)) z).isStronglyCartesian
  letI : p.op.IsHomLift (𝟙 (op U)) (𝟙 z.val) := IsHomLift.id z.property
  let e := IsCartesian.domainUniqueUpToIso p.op (𝟙 (op U)) (𝟙 z.val)
    (χ.cartesianHom (𝟙 (op U)) z)
  letI : p.op.IsHomLift (𝟙 (op U)) e.hom := by
    dsimp [e]
    infer_instance
  letI : p.op.IsHomLift (𝟙 (op U)) e.inv := by
    dsimp [e]
    infer_instance
  exact fromOpFiber_class_eq p e

/-- Pushforward on fibrewise isomorphism classes preserves composition of base arrows. -/
theorem Functor.fiberIsoClassMap.comp (p : F ⥤ C) [IsFibered.InGroupoids p.op]
    {U V W : C} (f : U ⟶ V) (g : V ⟶ W) :
    Functor.fiberIsoClassMap p (f ≫ g) =
      Functor.fiberIsoClassMap p f ≫ Functor.fiberIsoClassMap p g := by
  apply TypeCat.homEquiv.injective
  funext q
  refine Quotient.inductionOn q fun x => ?_
  let χ := Functor.cleavageOp p
  let z := Functor.toOpFiber p x
  letI : p.op.IsStronglyCartesian (f ≫ g).op (χ.cartesianHom (f ≫ g).op z) :=
    (χ.reindexLift (f ≫ g).op z).isStronglyCartesian
  letI : p.op.IsStronglyCartesian f.op (χ.cartesianHom f.op z) :=
    (χ.reindexLift f.op z).isStronglyCartesian
  letI : p.op.IsStronglyCartesian g.op
      (χ.cartesianHom g.op (χ.reindexObj f.op z)) :=
    (χ.reindexLift g.op (χ.reindexObj f.op z)).isStronglyCartesian
  letI : p.op.IsStronglyCartesian (f ≫ g).op
      (χ.cartesianHom g.op (χ.reindexObj f.op z) ≫ χ.cartesianHom f.op z) := by
    simpa only [op_comp] using
      (inferInstance : p.op.IsStronglyCartesian (g.op ≫ f.op)
        (χ.cartesianHom g.op (χ.reindexObj f.op z) ≫ χ.cartesianHom f.op z))
  let e := IsCartesian.domainUniqueUpToIso p.op (f ≫ g).op
    (χ.cartesianHom g.op (χ.reindexObj f.op z) ≫ χ.cartesianHom f.op z)
    (χ.cartesianHom (f ≫ g).op z)
  letI : p.op.IsHomLift (𝟙 (op W)) e.hom := by
    dsimp [e]
    infer_instance
  letI : p.op.IsHomLift (𝟙 (op W)) e.inv := by
    dsimp [e]
    infer_instance
  have h := fromOpFiber_class_eq p
    (x := χ.reindexObj (f ≫ g).op z)
    (y := χ.reindexObj g.op (χ.reindexObj f.op z)) e
  exact h

/-- The covariant functor of fibrewise isomorphism classes of a category cofibered in groupoids. -/
noncomputable def Functor.fiberIsoClassFunctor (p : F ⥤ C) [IsFibered.InGroupoids p.op] :
    C ⥤ Type uF where
  obj U := isomorphismClasses.obj (Cat.of (p.Fiber U))
  map := Functor.fiberIsoClassMap p
  map_id := Functor.fiberIsoClassMap.id p
  map_comp := Functor.fiberIsoClassMap.comp p

/-- The value of `fiberIsoClassFunctor p` at `U` is the type of isomorphism classes in the fibre
over `U`. -/
@[simp]
theorem Functor.fiberIsoClassFunctor.obj (p : F ⥤ C) [IsFibered.InGroupoids p.op] (U : C) :
    (Functor.fiberIsoClassFunctor p).obj U =
      isomorphismClasses.obj (Cat.of (p.Fiber U)) := rfl

/-- Represented classes in `fiberIsoClassFunctor p` match those in `fiberIsoClassPresheaf p.op`
after identifying `p.Fiber U` with the opposite fibre. -/
theorem Functor.fiberIsoClassFunctor.mk_iff_presheaf
    (p : F ⥤ C) [IsFibered.InGroupoids p.op] {U : C} (x y : p.Fiber U) :
    (Quotient.mk'' x : (Functor.fiberIsoClassFunctor p).obj U) = Quotient.mk'' y ↔
      (Quotient.mk'' (Functor.toOpFiber p x) :
          (Functor.fiberIsoClassPresheaf p.op).obj (op (op U))) =
        Quotient.mk'' (Functor.toOpFiber p y) := sorry

/-- Pushforward of a represented fibrewise isomorphism class may be computed using any cleavage. -/
theorem Functor.fiberIsoClassFunctor.map_mk
    (p : F ⥤ C) [IsFibered.InGroupoids p.op] (χ : p.op.Cleavage)
    {U V : C} (f : U ⟶ V) (x : p.Fiber U) :
    (Functor.fiberIsoClassFunctor p).map f (Quotient.mk'' x) =
      Quotient.mk'' (Functor.pushforwardFiberObj p χ f x) := by
  let χ₀ := Functor.cleavageOp p
  let z := Functor.toOpFiber p x
  letI : p.op.IsStronglyCartesian f.op (χ₀.cartesianHom f.op z) :=
    (χ₀.reindexLift f.op z).isStronglyCartesian
  letI : p.op.IsStronglyCartesian f.op (χ.cartesianHom f.op z) :=
    (χ.reindexLift f.op z).isStronglyCartesian
  let e := IsCartesian.domainUniqueUpToIso p.op f.op (χ.cartesianHom f.op z)
    (χ₀.cartesianHom f.op z)
  letI : p.op.IsHomLift (𝟙 (op V)) e.hom := by
    dsimp [e]
    infer_instance
  letI : p.op.IsHomLift (𝟙 (op V)) e.inv := by
    dsimp [e]
    infer_instance
  have h := fromOpFiber_class_eq p
    (x := χ₀.reindexObj f.op z) (y := χ.reindexObj f.op z) e
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- A lift of a base morphism computes its action on fibrewise isomorphism classes. -/
theorem Functor.fiberIsoClassFunctor.map_eq_of_isHomLift
    (p : F ⥤ C) [IsFibered.InGroupoids p.op] {U V : C} (f : U ⟶ V)
    {x : p.Fiber U} {y : p.Fiber V} (φ : x.val ⟶ y.val) [p.IsHomLift f φ] :
    (Functor.fiberIsoClassFunctor p).map f (Quotient.mk'' x) = Quotient.mk'' y := by
  let χ := Functor.cleavageOp p
  rw [Functor.fiberIsoClassFunctor.map_mk p χ f x]
  let ι := χ.pushforwardHom f x
  letI : p.IsStronglyCocartesian f ι := χ.pushforwardHom_isStronglyCocartesian f x
  obtain ⟨θ, ⟨hθ, _⟩, _⟩ :=
    IsStronglyCocartesian.universal_property p f ι (𝟙 V) f (Category.comp_id f).symm φ
  let η : Functor.pushforwardFiberObj p χ f x ⟶ y := ⟨θ, hθ⟩
  letI : IsIso η := @IsGroupoid.all_isIso (p.Fiber V) _
    (IsFibered.InGroupoids.fiberIsGroupoid_of_cofibered p V) _ _ η
  exact Quotient.sound ⟨asIso η⟩

variable {X Y : CofiberedCategoryOver.Groupoids.{u, v, uF, vF} C}

/-- A morphism of categories cofibered in groupoids induces a natural transformation of
fibrewise isomorphism-class functors. -/
noncomputable def CofiberedCategoryOver.Groupoids.fiberIsoClassFunctorMap (φ : X ⟶ Y) :
    Functor.fiberIsoClassFunctor X.p ⟶ Functor.fiberIsoClassFunctor Y.p where
  app U :=
    TypeCat.ofHom
      ((CofiberedCategoryOver.Groupoids.toBasedFunctor φ).fiberFunctor U).isoClassesMap
  naturality := sorry

/-- The component of `fiberIsoClassFunctorMap` at `U` is the map induced by the fibre functor. -/
theorem CofiberedCategoryOver.Groupoids.fiberIsoClassFunctorMap_app (φ : X ⟶ Y) (U : C) :
    (CofiberedCategoryOver.Groupoids.fiberIsoClassFunctorMap φ).app U =
      TypeCat.ofHom
        ((CofiberedCategoryOver.Groupoids.toBasedFunctor φ).fiberFunctor U).isoClassesMap := rfl

/-- On a represented fibre class, `fiberIsoClassFunctorMap` applies the induced fibre functor. -/
theorem CofiberedCategoryOver.Groupoids.fiberIsoClassFunctorMap_app_mk
    (φ : X ⟶ Y) (U : C) (x : X.p.Fiber U) :
    (CofiberedCategoryOver.Groupoids.fiberIsoClassFunctorMap φ).app U (Quotient.mk'' x) =
      Quotient.mk''
        (((CofiberedCategoryOver.Groupoids.toBasedFunctor φ).fiberFunctor U).obj x) := rfl

end CategoryTheory
