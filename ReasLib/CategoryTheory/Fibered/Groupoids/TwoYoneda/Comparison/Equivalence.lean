module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.Groupoids.TwoYoneda.Comparison.Construction
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Yoneda.Section.Construction
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice

/-!
# Equivalence induced by two-Yoneda evaluation

This file proves that evaluation at the identity is an equivalence on every fiber and hence on
the total categories. It separately packages the result as a bicategorical equivalence when the
source and target lie in one saturated `BasedCategory C` owner.
-/

@[expose] public section

universe v u vS uS vAux uAux

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]

namespace TwoYoneda.splitToOriginal

/- Data audit: the comparison uses the canonical based slice sections and the cartesian
certificates stored in the cleavage. The inverse, unit, and counit are assembled explicitly;
no equivalence property is used to select any of these data. Fiber restrictions continue to
use the standard `BasedFunctor.fiberFunctor` owner. -/

open Functor
open scoped BasedFunctor

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CleavageComparison

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {p : S ⥤ C}

/-- The standard-fiber representative of a total object. -/
abbrev fiberObj (x : S) : p.Fiber (p.obj x) := Fiber.mk rfl

/-- The split object determined by the selected pullbacks of `x`. -/
noncomputable def obj (χ : p.Cleavage) (x : S) : splitCategory p :=
  ⟨p.obj x, Functor.Cleavage.SliceSection.based (BasedCategory.ofFunctor p) χ
    (p.obj x) (fiberObj x)⟩

/-- A morphism induces a map of pullback sections by the cartesian universal property.
The choice made by `IsCartesian.map` uses the certificate stored in `χ`. -/
noncomputable def component (χ : p.Cleavage) {x y : S} (φ : x ⟶ y)
    (a : Over (p.obj x)) :
    (χ.reindexObj a.hom (fiberObj x)).1 ⟶
      (χ.reindexObj (a.hom ≫ p.map φ) (fiberObj y)).1 := by
  letI : p.IsStronglyCartesian a.hom (χ.cartesianHom a.hom (fiberObj x)) :=
    (χ.reindexLift a.hom (fiberObj x)).isStronglyCartesian
  letI : p.IsStronglyCartesian (a.hom ≫ p.map φ)
      (χ.cartesianHom (a.hom ≫ p.map φ) (fiberObj y)) :=
    (χ.reindexLift (a.hom ≫ p.map φ) (fiberObj y)).isStronglyCartesian
  letI : p.IsHomLift a.hom (χ.cartesianHom a.hom (fiberObj x)) :=
    (χ.reindexLift a.hom (fiberObj x)).isStronglyCartesian.toIsHomLift
  letI : p.IsHomLift (p.map φ) φ := IsHomLift.map p φ
  letI : p.IsHomLift (a.hom ≫ p.map φ) (χ.cartesianHom a.hom (fiberObj x) ≫ φ) :=
    IsHomLift.comp p a.hom (p.map φ) (χ.cartesianHom a.hom (fiberObj x)) φ
  exact IsCartesian.map p (a.hom ≫ p.map φ)
    (χ.cartesianHom (a.hom ≫ p.map φ) (fiberObj y))
    (χ.cartesianHom a.hom (fiberObj x) ≫ φ)

/-- The component is vertical. -/
theorem component_isHomLift (χ : p.Cleavage) {x y : S} (φ : x ⟶ y)
    (a : Over (p.obj x)) : p.IsHomLift (𝟙 a.left) (component χ φ a) := by
  let h₁ : p.IsHomLift a.hom (χ.cartesianHom a.hom (fiberObj x)) :=
    (χ.reindexLift a.hom (fiberObj x)).isStronglyCartesian.toIsHomLift
  let h₂ : p.IsHomLift (a.hom ≫ p.map φ) (χ.cartesianHom a.hom (fiberObj x) ≫ φ) :=
    @IsHomLift.comp C S _ _ p _ _ _ _ _ _ a.hom (p.map φ)
      (χ.cartesianHom a.hom (fiberObj x)) φ h₁ (IsHomLift.map p φ)
  let hc : p.IsCartesian (a.hom ≫ p.map φ)
      (χ.cartesianHom (a.hom ≫ p.map φ) (fiberObj y)) :=
    @IsStronglyCartesian.isCartesian_of_isStronglyCartesian C S _ _ p _ _ _ _ _ _
      (χ.reindexLift (a.hom ≫ p.map φ) (fiberObj y)).isStronglyCartesian
  dsimp [component]
  exact @IsCartesian.map_isHomLift C S _ _ p _ _ _ _ _ _ hc _ _ h₂

/-- The component is the unique vertical factor through the selected target lift. -/
@[reassoc]
theorem component_fac (χ : p.Cleavage) {x y : S} (φ : x ⟶ y)
    (a : Over (p.obj x)) :
    component χ φ a ≫ χ.cartesianHom (a.hom ≫ p.map φ) (fiberObj y) =
      χ.cartesianHom a.hom (fiberObj x) ≫ φ := by
  letI : p.IsStronglyCartesian (a.hom ≫ p.map φ)
      (χ.cartesianHom (a.hom ≫ p.map φ) (fiberObj y)) :=
    (χ.reindexLift (a.hom ≫ p.map φ) (fiberObj y)).isStronglyCartesian
  letI : p.IsHomLift a.hom (χ.cartesianHom a.hom (fiberObj x)) :=
    (χ.reindexLift a.hom (fiberObj x)).isStronglyCartesian.toIsHomLift
  letI : p.IsHomLift (p.map φ) φ := IsHomLift.map p φ
  dsimp [component]
  exact IsCartesian.fac _ _ _ _

/-- The cartesian factors defining the inverse are natural in the slice variable. -/
theorem component_naturality (χ : p.Cleavage) {x y : S} (φ : x ⟶ y)
    {a b : Over (p.obj x)} (g : a ⟶ b) :
    ((obj χ x).2 : BasedCategory.Yoneda.hom p (p.obj x)).map g ≫ component χ φ b =
      component χ φ a ≫
        ((TwoYoneda.map p (p.map φ)).obj
          ((obj χ y).2 : BasedCategory.Yoneda.hom p (p.obj y))).map g := by
  change Functor.Cleavage.SliceSection.map χ (fiberObj x) g ≫ component χ φ b =
    component χ φ a ≫ Functor.Cleavage.SliceSection.map χ (fiberObj y)
      ((Over.map (p.map φ)).map g)
  letI := component_isHomLift χ φ a
  letI := component_isHomLift χ φ b
  letI := Functor.Cleavage.SliceSection.map_isHomLift χ (fiberObj x) g
  letI : p.IsHomLift g.left
      (Functor.Cleavage.SliceSection.map χ (fiberObj y) ((Over.map (p.map φ)).map g)) :=
    Functor.Cleavage.SliceSection.map_isHomLift χ (fiberObj y) ((Over.map (p.map φ)).map g)
  letI : p.IsStronglyCartesian (b.hom ≫ p.map φ)
      (χ.cartesianHom (b.hom ≫ p.map φ) (fiberObj y)) :=
    (χ.reindexLift (b.hom ≫ p.map φ) (fiberObj y)).isStronglyCartesian
  apply IsStronglyCartesian.ext p (b.hom ≫ p.map φ)
    (χ.cartesianHom (b.hom ≫ p.map φ) (fiberObj y)) g.left
  calc
    _ = χ.cartesianHom a.hom (fiberObj x) ≫ φ := by
      erw [Category.assoc, component_fac, ← Category.assoc,
        Functor.Cleavage.SliceSection.map_comp_cartesian]
    _ = _ := by
      symm
      erw [Category.assoc, Functor.Cleavage.SliceSection.map_comp_cartesian, component_fac]

/-- The vertical comparison of sections induced by a total-category morphism. -/
noncomputable def transformation (χ : p.Cleavage) {x y : S} (φ : x ⟶ y) :
    ((obj χ x).2 : BasedCategory.Yoneda.hom p (p.obj x)) ⟶
      (TwoYoneda.map p (p.map φ)).obj
        ((obj χ y).2 : BasedCategory.Yoneda.hom p (p.obj y)) where
  toNatTrans :=
    { app := component χ φ
      naturality := by
        intro a b g
        exact component_naturality χ φ g }
  isHomLift' a := component_isHomLift χ φ a

/-- The inverse on arrows retains the base arrow and the cartesian comparison of sections. -/
noncomputable def map (χ : p.Cleavage) {x y : S} (φ : x ⟶ y) : obj χ x ⟶ obj χ y :=
  ⟨p.map φ, transformation χ φ⟩

/-- Transport in the selected pullback source commutes with its cartesian arrow. -/
theorem cartesianHom_congr (χ : p.Cleavage) {U V : C} (x : p.Fiber U)
    {f g : V ⟶ U} (h : f = g) :
    eqToHom (congrArg (fun k ↦ (χ.reindexObj k x).1) h) ≫ χ.cartesianHom g x =
      χ.cartesianHom f x := by
  cases h
  exact Category.id_comp _

/-- Components of equality-induced based transformations are equality-induced arrows. -/
theorem based_eqToHom_app {U : C} {F G : BasedCategory.Yoneda.hom p U}
    (h : F = G) (a : Over U) :
    (eqToHom h : F ⟶ G).toNatTrans.app a =
      eqToHom (congrArg (fun K : BasedCategory.Yoneda.hom p U ↦ K.obj a) h) := by
  cases h
  rfl

/-- Vertical composition computes componentwise. -/
theorem based_comp_app {U : C} {F G H : BasedCategory.Yoneda.hom p U}
    (α : F ⟶ G) (β : G ⟶ H) (a : Over U) :
    (α ≫ β).app a = α.app a ≫ β.app a := rfl

/-- The factor for an identity is the endpoint transport of its pullback object. -/
theorem component_id (χ : p.Cleavage) (x : S) (a : Over (p.obj x)) :
    component χ (𝟙 x) a = eqToHom (congrArg
      (fun k ↦ (χ.reindexObj k (fiberObj x)).1)
      (show a.hom = a.hom ≫ p.map (𝟙 x) by rw [p.map_id, Category.comp_id])) := by
  let h : a.hom = a.hom ≫ p.map (𝟙 x) := by rw [p.map_id, Category.comp_id]
  letI := component_isHomLift χ (𝟙 x) a
  letI : p.IsHomLift (𝟙 a.left)
      (eqToHom (congrArg (fun k ↦ (χ.reindexObj k (fiberObj x)).1) h)) :=
    IsHomLift.eqToHom_domain_lift_id _ (χ.reindexLift a.hom (fiberObj x)).sourceObj
  letI : p.IsStronglyCartesian (a.hom ≫ p.map (𝟙 x))
      (χ.cartesianHom (a.hom ≫ p.map (𝟙 x)) (fiberObj x)) :=
    (χ.reindexLift (a.hom ≫ p.map (𝟙 x)) (fiberObj x)).isStronglyCartesian
  apply IsCartesian.ext p (a.hom ≫ p.map (𝟙 x))
    (χ.cartesianHom (a.hom ≫ p.map (𝟙 x)) (fiberObj x))
  erw [component_fac, cartesianHom_congr, Category.comp_id]
  exact h

/-- Components compose by cartesian uniqueness, including the endpoint transport. -/
theorem component_comp (χ : p.Cleavage) {x y z : S} (φ : x ⟶ y) (ψ : y ⟶ z)
    (a : Over (p.obj x)) :
    component χ (φ ≫ ψ) a = component χ φ a ≫
      component χ ψ ((Over.map (p.map φ)).obj a) ≫
        eqToHom (congrArg (fun k ↦ (χ.reindexObj k (fiberObj z)).1)
          (show (a.hom ≫ p.map φ) ≫ p.map ψ = a.hom ≫ p.map (φ ≫ ψ) by
            rw [p.map_comp, Category.assoc])) := by
  let h : (a.hom ≫ p.map φ) ≫ p.map ψ = a.hom ≫ p.map (φ ≫ ψ) := by
    rw [p.map_comp, Category.assoc]
  letI := component_isHomLift χ (φ ≫ ψ) a
  letI := component_isHomLift χ φ a
  letI : p.IsHomLift (𝟙 a.left) (component χ ψ ((Over.map (p.map φ)).obj a)) :=
    component_isHomLift χ ψ ((Over.map (p.map φ)).obj a)
  letI : p.IsHomLift (𝟙 a.left)
      (eqToHom (congrArg (fun k ↦ (χ.reindexObj k (fiberObj z)).1) h)) :=
    IsHomLift.eqToHom_domain_lift_id _
      (χ.reindexLift ((a.hom ≫ p.map φ) ≫ p.map ψ) (fiberObj z)).sourceObj
  letI : p.IsStronglyCartesian (a.hom ≫ p.map (φ ≫ ψ))
      (χ.cartesianHom (a.hom ≫ p.map (φ ≫ ψ)) (fiberObj z)) :=
    (χ.reindexLift (a.hom ≫ p.map (φ ≫ ψ)) (fiberObj z)).isStronglyCartesian
  apply IsCartesian.ext p (a.hom ≫ p.map (φ ≫ ψ))
    (χ.cartesianHom (a.hom ≫ p.map (φ ≫ ψ)) (fiberObj z))
  erw [component_fac, Category.assoc, Category.assoc, cartesianHom_congr, component_fac]
  · change χ.cartesianHom a.hom (fiberObj x) ≫ φ ≫ ψ =
      component χ φ a ≫ χ.cartesianHom (a.hom ≫ p.map φ) (fiberObj y) ≫ ψ
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k ↦ k ≫ ψ) (component_fac χ φ a)).symm.trans (Category.assoc _ _ _))
  · exact h

/-- Cartesian uniqueness gives the identity law in the split total category. -/
theorem map_id (χ : p.Cleavage) (x : S) : map χ (𝟙 x) = 𝟙 (obj χ x) := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (p.map_id x)
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext a
  dsimp [map, transformation]
  dsimp only [obj, splitCategory, splitModel] at *
  erw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
    Functor.toPseudofunctor'_mapId, Cat.eqToHom_app]
  · erw [based_eqToHom_app, based_eqToHom_app, eqToHom_trans]
    exact component_id χ x a
  · exact ((presheaf p).map_id _).symm

/-- Cartesian uniqueness gives the composition law in the split total category. -/
theorem map_comp (χ : p.Cleavage) {x y z : S} (φ : x ⟶ y) (ψ : y ⟶ z) :
    map χ (φ ≫ ψ) = map χ φ ≫ map χ ψ := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (p.map_comp φ ψ)
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext a
  dsimp [map, transformation]
  dsimp only [obj, splitCategory, splitModel] at *
  erw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Functor.toPseudofunctor'_mapComp, Cat.eqToHom_app]
  · repeat erw [based_comp_app]
    repeat erw [based_eqToHom_app]
    dsimp only [Functor.toPseudofunctor', presheaf, TwoYoneda.map,
      BasedCategory.precomposition, BasedCategory.whiskerLeft]
    rw [Category.assoc, Category.assoc, eqToHom_trans]
    exact component_comp χ φ ψ a
  · exact ((presheaf p).map_comp _ _).symm

end CleavageComparison

/-- The explicit inverse to identity evaluation, for a specified cleavage.
It sends `x` to the section `f ↦ f* x`; no equivalence property is used to select its data. -/
noncomputable def originalToSplitOfCleavage (p : S ⥤ C) (χ : p.Cleavage) :
    BasedCategory.ofFunctor p ⥤ᵇ splitModel p where
  toFunctor :=
    { obj := CleavageComparison.obj χ
      map := CleavageComparison.map χ
      map_id := CleavageComparison.map_id χ
      map_comp := CleavageComparison.map_comp χ }
  w := rfl

/-- Choose the cleavage once from fibredness, then use its explicit pullback sections. -/
noncomputable def originalToSplit (p : S ⥤ C) [p.IsFibered] :
    BasedCategory.ofFunctor p ⥤ᵇ splitModel p :=
  originalToSplitOfCleavage p (Functor.Cleavage.ofIsFibered p)

/-- The explicit inverse retains the base of a total object. -/
@[simp]
theorem originalToSplitOfCleavage_obj_base (p : S ⥤ C) (χ : p.Cleavage) (x : S) :
    ((originalToSplitOfCleavage p χ).obj x).1 = p.obj x := rfl

/-- The section stored by the explicit inverse evaluates to the selected pullback. -/
@[simp]
theorem originalToSplitOfCleavage_obj_pullback (p : S ⥤ C) (χ : p.Cleavage)
    (x : S) (a : Over (p.obj x)) :
    (((originalToSplitOfCleavage p χ).obj x).2 :
      BasedCategory.Yoneda.hom p (p.obj x)).obj a =
      (χ.reindexObj a.hom (CleavageComparison.fiberObj x)).1 := rfl

/-- The inverse sends a total arrow to its original base arrow. -/
@[simp]
theorem originalToSplitOfCleavage_map_base (p : S ⥤ C) (χ : p.Cleavage)
    {x y : S} (φ : x ⟶ y) :
    ((originalToSplitOfCleavage p χ).map φ).1 = p.map φ := rfl

namespace CleavageComparison

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {p : S ⥤ C}

/-- Cartesianity over a displayed base arrow follows by eliminating its lift equality.
This uses the groupoid-fibration field directly, without a placeholder recognition theorem. -/
theorem cartesianOfLift [Functor.IsFibered.InGroupoids p]
    {U V : C} (f : V ⟶ U) {x y : S} (φ : x ⟶ y) (h : p.IsHomLift f φ) :
    p.IsCartesian f φ := by
  cases h
  exact Functor.IsFibered.InGroupoids.all_isCartesian φ

/-- A based slice functor takes a slice arrow to an arrow over its underlying map. -/
theorem based_map_isHomLift {U : C} (F : BasedCategory.Yoneda.hom p U)
    {a b : Over U} (g : a ⟶ b) : p.IsHomLift g.left (F.map g) :=
  @BasedFunctor.preserves_isHomLift C _ (BasedCategory.ofFunctor (Over.forget U))
    (BasedCategory.ofFunctor p) F _ _ _ _ g.left g (IsHomLift.map _ _)

/-- Identity evaluation detects arrows: cartesian cancellation first at the identity slice,
then at each slice object, recovers the entire based transformation. -/
theorem evaluation_map_injective [Functor.IsFibered.InGroupoids p]
    {X Y : splitCategory p} {φ ψ : X ⟶ Y}
    (h : (splitToOriginal p).map φ = (splitToOriginal p).map ψ) : φ = ψ := by
  have hb : φ.base = ψ.base := by
    letI : (splitModel p).p.IsHomLift φ.base φ := IsHomLift.map (splitModel p).p φ
    letI : (splitModel p).p.IsHomLift ψ.base ψ := IsHomLift.map (splitModel p).p ψ
    letI : p.IsHomLift φ.base ((splitToOriginal p).map φ) :=
      BasedFunctor.preserves_isHomLift (splitToOriginal p) φ.base φ
    letI : p.IsHomLift ψ.base ((splitToOriginal p).map φ) :=
      h.symm ▸ BasedFunctor.preserves_isHomLift (splitToOriginal p) ψ.base ψ
    exact (IsHomLift.fac p φ.base ((splitToOriginal p).map φ)).trans
      (IsHomLift.fac p ψ.base ((splitToOriginal p).map φ)).symm
  rcases X with ⟨U, F⟩
  rcases Y with ⟨V, G⟩
  rcases φ with ⟨f, η⟩
  rcases ψ with ⟨g, θ⟩
  dsimp at hb
  subst g
  apply Pseudofunctor.CoGrothendieck.Hom.ext
    (⟨f, η⟩ : (⟨U, F⟩ : splitCategory p) ⟶ ⟨V, G⟩) ⟨f, θ⟩ rfl
  change η = θ ≫ eqToHom rfl
  rw [eqToHom_refl, Category.comp_id]
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext a
  have hi : η.app (Over.mk (𝟙 U)) = θ.app (Over.mk (𝟙 U)) := by
    letI : p.IsHomLift (𝟙 U) (η.app (Over.mk (𝟙 U))) := η.isHomLift' (Over.mk (𝟙 U))
    letI : p.IsHomLift (𝟙 U) (θ.app (Over.mk (𝟙 U))) := θ.isHomLift' (Over.mk (𝟙 U))
    letI := based_map_isHomLift G (Over.mapIdentityToIdentity f)
    letI := cartesianOfLift (p := p) f (G.map (Over.mapIdentityToIdentity f))
      (based_map_isHomLift G (Over.mapIdentityToIdentity f))
    apply IsCartesian.ext p f (G.map (Over.mapIdentityToIdentity f))
    exact h
  let t := (Over.map f).map (Over.mkIdTerminal.from a)
  letI : p.IsHomLift (𝟙 ((Over.map f).obj a).left) (η.app a) := η.isHomLift' a
  letI : p.IsHomLift (𝟙 ((Over.map f).obj a).left) (θ.app a) := θ.isHomLift' a
  letI := based_map_isHomLift G t
  letI := cartesianOfLift (p := p) t.left (G.map t) (based_map_isHomLift G t)
  apply IsCartesian.ext p t.left (G.map t)
  exact (η.toNatTrans.naturality (Over.mkIdTerminal.from a)).symm.trans
    ((congrArg (fun k ↦ F.map (Over.mkIdTerminal.from a) ≫ k) hi).trans
      (θ.toNatTrans.naturality (Over.mkIdTerminal.from a)))

/-- Evaluation on a vertical inclusion is the component at the identity slice. -/
theorem evaluation_ι_map {U : C} {F G : BasedCategory.Yoneda.hom p U} (η : F ⟶ G) :
    (splitToOriginal p).map
      ((Pseudofunctor.CoGrothendieck.ι (presheaf p).toPseudofunctor' U).map η) =
      η.app (Over.mk (𝟙 U)) := by
  rw [splitToOriginal.map]
  dsimp only [Pseudofunctor.CoGrothendieck.ι]
  erw [Functor.toPseudofunctor'_mapId, Cat.eqToHom_app]
  · erw [based_comp_app, based_eqToHom_app]
    have ht : Over.mapIdentityToIdentity (𝟙 U) =
        eqToHom (congrArg (fun K : Over U ⥤ Over U ↦ K.obj (Over.mk (𝟙 U)))
          (Over.mapId_eq U)) := Over.mkIdTerminal.hom_ext _ _
    rw [ht, eqToHom_map, Category.assoc, eqToHom_trans]
    simp only [eqToHom_refl, Category.comp_id]
  · exact ((presheaf p).map_id _).symm

/-- Identity evaluation as a fiber object, using only the based projection equation. -/
abbrev valueFiber {U : C} (F : BasedCategory.Yoneda.hom p U) : p.Fiber U :=
  ⟨F.obj (Over.mk (𝟙 U)), F.w_obj (Over.mk (𝟙 U))⟩

/-- Compare a slice functor with the pullbacks of its identity value. Both directions are
cartesian factors, with certificates from the cleavage and the groupoid-fibration field. -/
noncomputable def localUnitApp [Functor.IsFibered.InGroupoids p]
    (χ : p.Cleavage) {U : C} (F : BasedCategory.Yoneda.hom p U) (a : Over U) :
    F.obj a ≅ (χ.reindexObj a.hom (valueFiber F)).1 := by
  letI : p.IsStronglyCartesian a.hom
      (χ.cartesianHom a.hom (valueFiber F)) :=
    (χ.reindexLift a.hom (valueFiber F)).isStronglyCartesian
  have h : p.IsHomLift a.hom (F.map (Over.mkIdTerminal.from a)) :=
    @BasedFunctor.preserves_isHomLift C _ (BasedCategory.ofFunctor (Over.forget U))
      (BasedCategory.ofFunctor p) F _ _ _ _ a.hom (Over.mkIdTerminal.from a)
      (Over.mkIdTerminal.from.isStronglyCartesian a).toIsHomLift
  exact @IsCartesian.domainUniqueUpToIso C S _ _ p _ _ _ _ a.hom
    (χ.cartesianHom a.hom (valueFiber F)) inferInstance _
    (F.map (Over.mkIdTerminal.from a))
    (cartesianOfLift (p := p) a.hom (F.map (Over.mkIdTerminal.from a)) h)

/-- The slice-unit component lies over the identity. -/
theorem localUnitApp_isHomLift [Functor.IsFibered.InGroupoids p]
    (χ : p.Cleavage) {U : C} (F : BasedCategory.Yoneda.hom p U) (a : Over U) :
    p.IsHomLift (𝟙 a.left) (localUnitApp χ F a).hom := by
  have h : p.IsHomLift a.hom (F.map (Over.mkIdTerminal.from a)) :=
    @BasedFunctor.preserves_isHomLift C _ (BasedCategory.ofFunctor (Over.forget U))
      (BasedCategory.ofFunctor p) F _ _ _ _ a.hom (Over.mkIdTerminal.from a)
      (Over.mkIdTerminal.from.isStronglyCartesian a).toIsHomLift
  let hc : p.IsCartesian a.hom (χ.cartesianHom a.hom (valueFiber F)) :=
    @IsStronglyCartesian.isCartesian_of_isStronglyCartesian C S _ _ p _ _ _ _ _ _
      (χ.reindexLift a.hom (valueFiber F)).isStronglyCartesian
  dsimp [localUnitApp]
  exact @IsCartesian.map_isHomLift C S _ _ p _ _ _ _ _ _ hc _ _ h

/-- The slice-unit component factors the arrow to the identity slice. -/
@[reassoc]
theorem localUnitApp_fac [Functor.IsFibered.InGroupoids p]
    (χ : p.Cleavage) {U : C} (F : BasedCategory.Yoneda.hom p U) (a : Over U) :
    (localUnitApp χ F a).hom ≫ χ.cartesianHom a.hom (valueFiber F) =
      F.map (Over.mkIdTerminal.from a) := by
  letI : p.IsStronglyCartesian a.hom (χ.cartesianHom a.hom (valueFiber F)) :=
    (χ.reindexLift a.hom (valueFiber F)).isStronglyCartesian
  letI : p.IsHomLift a.hom (F.map (Over.mkIdTerminal.from a)) :=
    @BasedFunctor.preserves_isHomLift C _ (BasedCategory.ofFunctor (Over.forget U))
      (BasedCategory.ofFunctor p) F _ _ _ _ a.hom (Over.mkIdTerminal.from a)
      (Over.mkIdTerminal.from.isStronglyCartesian a).toIsHomLift
  dsimp [localUnitApp]
  exact IsCartesian.fac _ _ _ _

/-- Naturality at the canonical based slice section, without bundling the fiber functor. -/
private theorem localUnitBased_naturality [Functor.IsFibered.InGroupoids p]
    (χ : p.Cleavage) {U : C} (F : BasedCategory.Yoneda.hom p U)
    {a b : Over U} (g : a ⟶ b) :
    F.map g ≫ (localUnitApp χ F b).hom =
      (localUnitApp χ F a).hom ≫ Functor.Cleavage.SliceSection.map χ (valueFiber F) g := by
  letI := localUnitApp_isHomLift χ F a
  letI := localUnitApp_isHomLift χ F b
  letI := Functor.Cleavage.SliceSection.map_isHomLift χ (valueFiber F) g
  letI : (Over.forget U).IsHomLift g.left g := IsHomLift.map _ _
  letI : p.IsHomLift g.left (F.map g) :=
    @BasedFunctor.preserves_isHomLift C _ (BasedCategory.ofFunctor (Over.forget U))
      (BasedCategory.ofFunctor p) F _ _ _ _ g.left g (IsHomLift.map _ _)
  letI : p.IsStronglyCartesian b.hom (χ.cartesianHom b.hom (valueFiber F)) :=
    (χ.reindexLift b.hom (valueFiber F)).isStronglyCartesian
  apply IsStronglyCartesian.ext p b.hom (χ.cartesianHom b.hom (valueFiber F)) g.left
  rw [Category.assoc, localUnitApp_fac, Category.assoc,
    Functor.Cleavage.SliceSection.map_comp_cartesian, localUnitApp_fac, ← F.toFunctor.map_comp]
  congr 1
  exact Over.mkIdTerminal.hom_ext _ _

/-- Naturality of the cartesian domain comparison. -/
theorem localUnitApp_naturality [Functor.IsFibered.InGroupoids p]
    (χ : p.Cleavage) {U : C} (F : BasedCategory.Yoneda.hom p U)
    {a b : Over U} (g : a ⟶ b) :
    F.map g ≫ (localUnitApp χ F b).hom =
      (localUnitApp χ F a).hom ≫
        ((BasedCategory.Yoneda.sectionOfCleavage χ U).obj
          ((BasedCategory.Yoneda.evaluation p U).obj F)).map g := by
  exact localUnitBased_naturality χ F g

/-- The slice-level comparison, retaining its explicit forward and inverse components. -/
noncomputable def localUnit [Functor.IsFibered.InGroupoids p]
    (χ : p.Cleavage) {U : C} (F : BasedCategory.Yoneda.hom p U) :
    F ≅ (BasedCategory.Yoneda.sectionOfCleavage χ U).obj
      ((BasedCategory.Yoneda.evaluation p U).obj F) :=
  BasedNatIso.ofComponents (localUnitApp χ F) (localUnitApp_naturality χ F)
    (localUnitApp_isHomLift χ F)

/-- Changing from a fiber representative to its underlying total object only transports the base. -/
theorem sectionObj_eq (χ : p.Cleavage) (U : C) (x : p.Fiber U) :
    (⟨U, (BasedCategory.Yoneda.sectionOfCleavage χ U).obj x⟩ : splitCategory p) =
      obj χ x.1 := by
  rcases x with ⟨x, rfl⟩
  rfl

/-- The fiber equality needed to compare the slice-level unit with the total inverse. -/
theorem unitTarget (χ : p.Cleavage) (X : splitCategory p) :
    (Pseudofunctor.CoGrothendieck.ι (presheaf p).toPseudofunctor' X.1).obj
      ((BasedCategory.Yoneda.sectionOfCleavage χ X.1).obj
        ((BasedCategory.Yoneda.evaluation p X.1).obj
          (X.2 : BasedCategory.Yoneda.hom p X.1))) =
      (originalToSplitOfCleavage p χ).obj ((splitToOriginal p).obj X) :=
  sectionObj_eq χ X.1 ((BasedCategory.Yoneda.evaluation p X.1).obj
    (X.2 : BasedCategory.Yoneda.hom p X.1))

/-- The same local comparison at the existing based section owner. -/
private noncomputable def localUnitBased [Functor.IsFibered.InGroupoids p]
    (χ : p.Cleavage) {U : C} (F : BasedCategory.Yoneda.hom p U) :
    F ≅ Functor.Cleavage.SliceSection.based (BasedCategory.ofFunctor p) χ U (valueFiber F) :=
  BasedNatIso.ofComponents (localUnitApp χ F) (localUnitBased_naturality χ F)
    (localUnitApp_isHomLift χ F)

/-- Transport from a standard-fiber representative at the canonical based section. -/
private theorem sectionBased_eq (χ : p.Cleavage) (U : C) (x : p.Fiber U) :
    (⟨U, Functor.Cleavage.SliceSection.based (BasedCategory.ofFunctor p) χ U x⟩ :
      splitCategory p) = obj χ x.1 := by
  rcases x with ⟨x, rfl⟩
  rfl

/-- The total unit is induced by the explicit slice comparison and endpoint transport. -/
noncomputable def unitApp [Functor.IsFibered.InGroupoids p]
    (χ : p.Cleavage) (X : splitCategory p) :
    X ≅ (originalToSplitOfCleavage p χ).obj ((splitToOriginal p).obj X) :=
  (Pseudofunctor.CoGrothendieck.ι (presheaf p).toPseudofunctor' X.1).mapIso
      (localUnitBased χ (X.2 : BasedCategory.Yoneda.hom p X.1)) ≪≫
    eqToIso (sectionBased_eq χ X.1 (valueFiber X.2))

/-- The total unit is vertical over the base. -/
theorem unitApp_isHomLift [Functor.IsFibered.InGroupoids p]
    (χ : p.Cleavage) (X : splitCategory p) :
    (splitModel p).p.IsHomLift (𝟙 X.1) (unitApp χ X).hom := by
  let h₁ : (splitModel p).p.IsHomLift (𝟙 X.1)
      ((Pseudofunctor.CoGrothendieck.ι (presheaf p).toPseudofunctor' X.1).map
        (localUnitBased χ (X.2 : BasedCategory.Yoneda.hom p X.1)).hom) :=
    IsHomLift.map (splitModel p).p
      ((Pseudofunctor.CoGrothendieck.ι (presheaf p).toPseudofunctor' X.1).map
        (localUnitBased χ (X.2 : BasedCategory.Yoneda.hom p X.1)).hom)
  let h₂ : (splitModel p).p.IsHomLift (𝟙 X.1) (eqToHom (sectionBased_eq χ X.1 (valueFiber X.2))) :=
    IsHomLift.eqToHom_domain_lift_id _ rfl
  exact @IsHomLift.comp_of_lift_id C (splitCategory p) _ _ (splitModel p).p X.1
    _ _ _ _ _ h₁ h₂

/-- The counit is the domain comparison of the selected lift of the identity with the identity
arrow. Its inverse is a cartesian factor, rather than an inverse selected from an `IsIso` proof. -/
noncomputable def counitApp (χ : p.Cleavage) (x : S) :
    (χ.reindexObj (𝟙 (p.obj x)) (fiberObj x)).1 ≅ x :=
  (Functor.Cleavage.Reindex.idAmbientIso χ (p.obj x) (fiberObj x)).symm

/-- The forward counit is the selected cartesian arrow over the identity. -/
@[simp]
theorem counitApp_hom (χ : p.Cleavage) (x : S) :
    (counitApp χ x).hom = χ.cartesianHom (𝟙 (p.obj x)) (fiberObj x) :=
  Functor.Cleavage.Reindex.idIsoApp.inv.eq_cartesianHom χ (p.obj x) (fiberObj x)

/-- Naturality of the identity-pullback comparison. -/
theorem counitApp_naturality (χ : p.Cleavage) {x y : S} (φ : x ⟶ y) :
    (splitToOriginal p).map ((originalToSplitOfCleavage p χ).map φ) ≫
        (counitApp χ y).hom = (counitApp χ x).hom ≫ φ := by
  rw [splitToOriginal.map]
  change (component χ φ (Over.mk (𝟙 (p.obj x))) ≫
      Functor.Cleavage.SliceSection.map χ (fiberObj y)
        (Over.mapIdentityToIdentity (p.map φ))) ≫ (counitApp χ y).hom =
    (counitApp χ x).hom ≫ φ
  erw [counitApp_hom, counitApp_hom, Category.assoc,
    Functor.Cleavage.SliceSection.map_comp_cartesian]
  exact component_fac χ φ (Over.mk (𝟙 (p.obj x)))

/-- Endpoint transport commutes with the identity-lift comparison. -/
theorem evaluation_sectionObj_eq (χ : p.Cleavage) {U : C} (x : p.Fiber U) :
    (splitToOriginal p).map (eqToHom (sectionObj_eq χ U x)) ≫ (counitApp χ x.1).hom =
      χ.cartesianHom (𝟙 U) x := by
  rcases x with ⟨x, rfl⟩
  change (splitToOriginal p).map (𝟙 (obj χ x)) ≫ (counitApp χ x).hom = _
  rw [(splitToOriginal p).toFunctor.map_id, Category.id_comp, counitApp_hom]
  rfl

/-- Evaluation of the representative transport at the canonical based section. -/
private theorem evaluation_sectionBased_eq (χ : p.Cleavage) {U : C} (x : p.Fiber U) :
    (splitToOriginal p).map (eqToHom (sectionBased_eq χ U x)) ≫ (counitApp χ x.1).hom =
      χ.cartesianHom (𝟙 U) x := by
  rcases x with ⟨x, rfl⟩
  change (splitToOriginal p).map (𝟙 (obj χ x)) ≫ (counitApp χ x).hom = _
  rw [(splitToOriginal p).toFunctor.map_id, Category.id_comp, counitApp_hom]
  rfl

/-- The explicit local unit and identity-pullback counit satisfy the evaluation triangle. -/
theorem unitApp_triangle [Functor.IsFibered.InGroupoids p] (χ : p.Cleavage)
    (X : splitCategory p) :
    (splitToOriginal p).map (unitApp χ X).hom ≫
      (counitApp χ ((splitToOriginal p).obj X)).hom = 𝟙 _ := by
  change (splitToOriginal p).map
    (((Pseudofunctor.CoGrothendieck.ι (presheaf p).toPseudofunctor' X.1).map
      (localUnitBased χ (X.2 : BasedCategory.Yoneda.hom p X.1)).hom) ≫
        eqToHom (sectionBased_eq χ X.1 (valueFiber X.2))) ≫ _ = _
  rw [(splitToOriginal p).toFunctor.map_comp, Category.assoc]
  erw [evaluation_sectionBased_eq χ (valueFiber X.2), evaluation_ι_map]
  change (localUnitApp χ X.2 (Over.mk (𝟙 X.1))).hom ≫
    χ.cartesianHom (𝟙 X.1) (valueFiber X.2) = _
  erw [localUnitApp_fac]
  have ht : Over.mkIdTerminal.from (Over.mk (𝟙 X.1)) = 𝟙 _ :=
    Over.mkIdTerminal.hom_ext _ _
  rw [ht, X.2.toFunctor.map_id]
  rfl

/-- Naturality of the total cartesian comparison follows from its evaluation triangle. -/
theorem unitApp_naturality [Functor.IsFibered.InGroupoids p]
    (χ : p.Cleavage) {X Y : splitCategory p} (φ : X ⟶ Y) :
    φ ≫ (unitApp χ Y).hom =
      (unitApp χ X).hom ≫
        (originalToSplitOfCleavage p χ).map ((splitToOriginal p).map φ) := by
  apply evaluation_map_injective
  apply (cancel_mono (counitApp χ ((splitToOriginal p).obj Y)).hom).mp
  rw [(splitToOriginal p).toFunctor.map_comp, Category.assoc, unitApp_triangle,
    Category.comp_id, (splitToOriginal p).toFunctor.map_comp, Category.assoc,
    counitApp_naturality, ← Category.assoc, unitApp_triangle, Category.id_comp]

end CleavageComparison

/- Data audit: the raw arrow component, both directions of the slice unit, and both directions
of the counit use the supplied cleavage certificates and the groupoid-fibration field directly.
The total comparison assembles the canonical based slice sections with these components.
Its laws follow from cartesian uniqueness and the evaluation triangle; no law proof is used
to select a carrier, map, or inverse. -/

/-- Explicit unit over the base, assembled from cartesian domain comparisons. -/
noncomputable def unitOfCleavage (p : S ⥤ C) [Functor.IsFibered.InGroupoids p]
    (χ : p.Cleavage) :
    𝟭 (splitModel p) ≅ splitToOriginal p ⋙ originalToSplitOfCleavage p χ :=
  BasedNatIso.ofComponents (CleavageComparison.unitApp χ)
    (CleavageComparison.unitApp_naturality χ) (CleavageComparison.unitApp_isHomLift χ)

/-- Explicit counit over the base, assembled from identity-pullback comparisons. -/
noncomputable def counitOfCleavage (p : S ⥤ C) (χ : p.Cleavage) :
    originalToSplitOfCleavage p χ ⋙ splitToOriginal p ≅ 𝟭 (BasedCategory.ofFunctor p) :=
  BasedNatIso.ofComponents (CleavageComparison.counitApp χ)
    (CleavageComparison.counitApp_naturality χ)
    (fun x ↦ Functor.Cleavage.Reindex.idAmbientIso.inv.isHomLift χ (p.obj x)
      (CleavageComparison.fiberObj x))

/-- Quasi-inverse data from a specified cleavage; the equivalence property is a consequence. -/
noncomputable def quasiInverseOfCleavage (p : S ⥤ C) [Functor.IsFibered.InGroupoids p]
    (χ : p.Cleavage) : BasedFunctor.QuasiInverse (splitToOriginal p) where
  inverse := originalToSplitOfCleavage p χ
  unitIso := unitOfCleavage p χ
  counitIso := counitOfCleavage p χ

/-- Evaluation is an equivalence over the base, witnessed by the cleavage construction. -/
@[stacks 076J]
instance isEquivalence (p : S ⥤ C) [Functor.IsFibered.InGroupoids p] :
    (splitToOriginal p).IsEquivalence :=
  ⟨⟨quasiInverseOfCleavage p (Functor.Cleavage.ofIsFibered p)⟩⟩

/-- Evaluation is an equivalence on each standard fiber. -/
instance fiberFunctor_isEquivalence
    (p : S ⥤ C) [Functor.IsFibered.InGroupoids p] (U : C) :
    (BasedFunctor.fiberFunctor (splitToOriginal p) U).IsEquivalence := by
  let χ := Functor.Cleavage.ofIsFibered p
  apply Functor.IsEquivalence.mk' ((originalToSplitOfCleavage p χ).fiberFunctor U)
  · exact (eqToIso (BasedFunctor.fiberFunctor.id (splitModel p) U)).symm ≪≫
      BasedNatIso.fiber (unitOfCleavage p χ) U ≪≫
      eqToIso (BasedFunctor.fiberFunctor.comp (splitToOriginal p)
        (originalToSplitOfCleavage p χ) U)
  · exact (eqToIso (BasedFunctor.fiberFunctor.comp (originalToSplitOfCleavage p χ)
        (splitToOriginal p) U)).symm ≪≫
      BasedNatIso.fiber (counitOfCleavage p χ) U ≪≫
      eqToIso (BasedFunctor.fiberFunctor.id (BasedCategory.ofFunctor p) U)

section SaturatedOwner

open scoped Bicategory

variable {Sₛ : Type (max uAux (max vAux (max u v)))}
  [Category.{max vAux (max u v)} Sₛ]

/-- The bicategorical equivalence with explicit pullback-section inverse. -/
@[stacks 076J "2-Yoneda equivalence with the original fibred category"]
noncomputable def equivalence
    (p : Sₛ ⥤ C) [Functor.IsFibered.InGroupoids p] :
    splitModel p ≌ BasedCategory.ofFunctor p :=
  (quasiInverseOfCleavage p (Functor.Cleavage.ofIsFibered p)).toEquivalence

namespace equivalence

/-- The forward morphism is identity evaluation. -/
@[simp]
theorem hom (p : Sₛ ⥤ C) [Functor.IsFibered.InGroupoids p] :
    (equivalence.{v, u, vAux, uAux} p).hom = splitToOriginal p := rfl

/-- The inverse is the explicit pullback-section functor. -/
@[simp]
theorem inv (p : Sₛ ⥤ C) [Functor.IsFibered.InGroupoids p] :
    (equivalence.{v, u, vAux, uAux} p).inv = originalToSplit p := rfl

/-- Adjointification adjusts the explicit unit against the explicit counit. -/
theorem unit (p : Sₛ ⥤ C) [Functor.IsFibered.InGroupoids p] :
    (equivalence.{v, u, vAux, uAux} p).unit =
      Bicategory.Equivalence.adjointifyUnit
        (unitOfCleavage p (Functor.Cleavage.ofIsFibered p))
        (counitOfCleavage p (Functor.Cleavage.ofIsFibered p)) := rfl

/-- Adjointification retains the explicit counit. -/
@[simp]
theorem counit (p : Sₛ ⥤ C) [Functor.IsFibered.InGroupoids p] :
    (equivalence.{v, u, vAux, uAux} p).counit =
      counitOfCleavage p (Functor.Cleavage.ofIsFibered p) := rfl

end equivalence
end SaturatedOwner
end TwoYoneda.splitToOriginal
end CategoryTheory
