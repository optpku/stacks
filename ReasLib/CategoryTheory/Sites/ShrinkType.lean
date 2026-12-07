module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.UnivLE
public import Mathlib.Logic.Small.Basic

/-!
# Universe-shrinking for type-valued sheaves

This file owns the concrete `Shrink` model of a universe of types and its
interaction with local properties of presheaf morphisms.  It is intentionally
independent of any particular Chapter 7 argument.
-/

@[expose] public section

open CategoryTheory

universe t w u v

namespace CategoryTheory.Sites

/-- Transport a morphism of `Type t` through the `Shrink.{w}` equivalences. -/
@[implicit_reducible]
noncomputable def typeShrinkMap
    [UnivLE.{t, w}] {X Y : Type t} (f : X ⟶ Y) :
    Shrink.{w} X → Shrink.{w} Y :=
  fun x => equivShrink Y (f ((equivShrink X).symm x))

/-- `typeShrinkMap` sends identity maps to identity functions. -/
theorem typeShrinkMap_id
    [UnivLE.{t, w}] (X : Type t) :
    typeShrinkMap (𝟙 X) = id := by
  funext x
  simp [typeShrinkMap]

/-- `typeShrinkMap` respects composition. -/
theorem typeShrinkMap_comp
    [UnivLE.{t, w}] {X Y Z : Type t} (f : X ⟶ Y) (g : Y ⟶ Z) :
    typeShrinkMap (f ≫ g) = typeShrinkMap g ∘ typeShrinkMap f := by
  funext x
  simp [typeShrinkMap, Function.comp_apply]

/-- The hom type used to view `Type t` concretely in the smaller universe
`Type w`. -/
@[implicit_reducible]
noncomputable def shrinkHom
    [UnivLE.{t, w}] (X Y : Type t) : Type w :=
  Shrink.{w} X → Shrink.{w} Y

/-- Shrink-carrier morphisms are function-like. -/
instance shrinkHomFunLike [UnivLE.{t, w}] (X Y : Type t) :
    FunLike (shrinkHom.{t, w} X Y) (Shrink.{w} X) (Shrink.{w} Y) where
  coe f := f
  coe_injective := by
    intro f g h
    exact h

/-- Convert a morphism of shrink carriers back to a map of the original types. -/
@[implicit_reducible]
noncomputable def shrinkHomToFunction
    [UnivLE.{t, w}] {X Y : Type t} (f : shrinkHom.{t, w} X Y) : X ⟶ Y :=
  TypeCat.ofHom fun x => (equivShrink Y).symm (f (equivShrink X x))

/-- Shrinking after converting a shrink-carrier map back to a type map is the
original map. -/
theorem typeShrinkMap_shrinkHomToFunction
    [UnivLE.{t, w}] {X Y : Type t} (f : shrinkHom.{t, w} X Y) :
    typeShrinkMap (shrinkHomToFunction f) = f := by
  funext x
  simp [typeShrinkMap, shrinkHomToFunction]

/-- Converting a shrunk type map back to an ordinary map recovers the original
morphism. -/
theorem shrinkHomToFunction_typeShrinkMap
    [UnivLE.{t, w}] {X Y : Type t} (f : X ⟶ Y) :
    shrinkHomToFunction (typeShrinkMap f) = f := by
  ext x
  simp [shrinkHomToFunction, typeShrinkMap]

/-- The `Shrink` carrier realizes `Type t` as a concrete category over
`Type w`. -/
@[implicit_reducible]
noncomputable def shrinkConcreteCategory [UnivLE.{t, w}] :
    ConcreteCategory.{w} (Type t) (shrinkHom.{t, w}) where
  hom f := typeShrinkMap f
  ofHom f := shrinkHomToFunction f
  hom_ofHom := typeShrinkMap_shrinkHomToFunction
  ofHom_hom := shrinkHomToFunction_typeShrinkMap
  id_apply := by
    intro X x
    exact congrFun (typeShrinkMap_id X) x
  comp_apply := by
    intro X Y Z f g x
    exact congrFun (typeShrinkMap_comp f g) x

/-- The canonical forgetful functor from `Type t` to the shrink carriers in
`Type w`.  The local concrete-category instance is a definitional pin for this
specific functor and is not exported as a global instance. -/
@[implicit_reducible]
noncomputable def shrinkForget [UnivLE.{t, w}] :
    Type t ⥤ Type w :=
  letI : ConcreteCategory.{w} (Type t) (shrinkHom.{t, w}) := shrinkConcreteCategory
  CategoryTheory.forget (Type t)

/-- `shrinkForget` maps a morphism by `typeShrinkMap`. -/
theorem shrinkForget_map_apply [UnivLE.{t, w}] {X Y : Type t}
    (f : X ⟶ Y) (x : Shrink.{w} X) :
    (shrinkForget.{t, w}).map f x = typeShrinkMap f x := by
  rfl

/-- The shrink-carrier forgetful functor reflects isomorphisms. -/
instance shrinkForget_reflectsIsomorphisms [UnivLE.{t, w}] :
    (shrinkForget.{t, w}).ReflectsIsomorphisms where
  reflects {X Y} f _ := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let h := ConcreteCategory.bijective_of_isIso ((shrinkForget.{t, w}).map f)
    constructor
    · intro x y hxy
      apply (equivShrink X).injective
      apply h.injective
      simpa [shrinkForget_map_apply, typeShrinkMap] using congrArg (equivShrink Y) hxy
    · intro y
      obtain ⟨x, hx⟩ := h.surjective (equivShrink Y y)
      refine ⟨(equivShrink X).symm x, ?_⟩
      apply (equivShrink Y).injective
      simpa [shrinkForget_map_apply, typeShrinkMap] using hx

/-- A sheaf of `Type t`-valued presheaves remains a sheaf after shrinking its
values into `Type w`. -/
theorem shrinkForget_isSheaf
    [UnivLE.{t, w}] {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {P : Cᵒᵖ ⥤ Type t}
    (hP : Presheaf.IsSheaf J P) :
    Presheaf.IsSheaf J (P ⋙ shrinkForget.{t, w}) := sorry

/-- Composition with `shrinkForget` preserves the sheaf condition. -/
instance shrinkForget_hasSheafCompose
    [UnivLE.{t, w}] {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) :
    J.HasSheafCompose (shrinkForget.{t, w}) := sorry

/-- Local injectivity is preserved after whiskering with `shrinkForget`. -/
theorem isLocallyInjective_whisker_shrinkForget
    [UnivLE.{t, w}] {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {P Q : Cᵒᵖ ⥤ Type t} (f : P ⟶ Q)
    (h_f : Presheaf.IsLocallyInjective J f) :
    Presheaf.IsLocallyInjective J
      (Functor.whiskerRight f (shrinkForget.{t, w})) := by
  letI := h_f
  constructor
  intro X x y hxy
  let x' := (equivShrink (P.obj X)).symm x
  let y' := (equivShrink (P.obj X)).symm y
  have hxy' : f.app X x' = f.app X y' := by
    change (shrinkForget.{t, w}).map (f.app X) x =
      (shrinkForget.{t, w}).map (f.app X) y at hxy
    rw [shrinkForget_map_apply, shrinkForget_map_apply] at hxy
    apply (equivShrink (Q.obj X)).injective
    simpa [x', y', typeShrinkMap] using hxy
  have hS := Presheaf.equalizerSieve_mem J f x' y' hxy'
  have hEq :
      Presheaf.equalizerSieve (F := P ⋙ shrinkForget.{t, w}) x y =
        Presheaf.equalizerSieve (F := P) x' y' := by
    ext Y g
    change ((shrinkForget.{t, w}).map (P.map g.op) x =
        (shrinkForget.{t, w}).map (P.map g.op) y) ↔
      (P.map g.op x' = P.map g.op y')
    rw [shrinkForget_map_apply, shrinkForget_map_apply]
    simp [x', y', typeShrinkMap]
  rw [hEq]
  exact hS

/-- Local surjectivity is preserved after whiskering with `shrinkForget`. -/
theorem isLocallySurjective_whisker_shrinkForget
    [UnivLE.{t, w}] {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {P Q : Cᵒᵖ ⥤ Type t} (f : P ⟶ Q)
    (h_f : Presheaf.IsLocallySurjective J f) :
    Presheaf.IsLocallySurjective J
      (Functor.whiskerRight f (shrinkForget.{t, w})) := by
  letI := h_f
  constructor
  intro X x
  let x' := (equivShrink (Q.obj (Opposite.op X))).symm x
  have hS := Presheaf.imageSieve_mem J f x'
  have hEq :
      Presheaf.imageSieve (Functor.whiskerRight f (shrinkForget.{t, w}))
          x =
        Presheaf.imageSieve f x' := by
    ext Y g
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨(equivShrink (P.obj (Opposite.op Y))).symm z, ?_⟩
      apply (equivShrink (Q.obj (Opposite.op Y))).injective
      change typeShrinkMap (f.app (Opposite.op Y)) z =
        typeShrinkMap (Q.map g.op) x at hz
      simpa [x', typeShrinkMap] using hz
    · rintro ⟨z, hz⟩
      refine ⟨equivShrink (P.obj (Opposite.op Y)) z, ?_⟩
      change typeShrinkMap (f.app (Opposite.op Y))
          (equivShrink (P.obj (Opposite.op Y)) z) =
        typeShrinkMap (Q.map g.op) x
      simpa [x', typeShrinkMap] using
        congrArg (equivShrink (Q.obj (Opposite.op Y))) hz
  rw [hEq]
  exact hS

/-- Local injectivity of a type-valued presheaf map follows from local
injectivity after shrinking its values. -/
theorem locallyInjective_of_shrink
    [UnivLE.{t, w}] {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {P Q : Cᵒᵖ ⥤ Type t} (f : P ⟶ Q)
    (h_f : Presheaf.IsLocallyInjective J
      (Functor.whiskerRight f (shrinkForget.{t, w}))) :
    Presheaf.IsLocallyInjective J f := by
  letI := h_f
  constructor
  intro X x y hxy
  have hxy' :
      (Functor.whiskerRight f (shrinkForget.{t, w})).app X
          (equivShrink (P.obj X) x) =
        (Functor.whiskerRight f (shrinkForget.{t, w})).app X
          (equivShrink (P.obj X) y) := by
    dsimp
    change (shrinkForget.{t, w}).map (f.app X) (equivShrink (P.obj X) x) =
      (shrinkForget.{t, w}).map (f.app X) (equivShrink (P.obj X) y)
    rw [shrinkForget_map_apply, shrinkForget_map_apply]
    simpa [typeShrinkMap] using congrArg (equivShrink (Q.obj X)) hxy
  have hS := Presheaf.equalizerSieve_mem J
    (Functor.whiskerRight f (shrinkForget.{t, w}))
    (equivShrink (P.obj X) x) (equivShrink (P.obj X) y) hxy'
  have hEq :
      Presheaf.equalizerSieve (F := P) x y =
        Presheaf.equalizerSieve (F := P ⋙ shrinkForget.{t, w})
          (equivShrink (P.obj X) x) (equivShrink (P.obj X) y) := by
    ext Y g
    change (P.map g.op x = P.map g.op y) ↔
      ((shrinkForget.{t, w}).map (P.map g.op) (equivShrink (P.obj X) x) =
        (shrinkForget.{t, w}).map (P.map g.op) (equivShrink (P.obj X) y))
    rw [shrinkForget_map_apply, shrinkForget_map_apply]
    simp [typeShrinkMap]
  rw [hEq]
  exact hS

/-- Local surjectivity of a type-valued presheaf map follows from local
surjectivity after shrinking its values. -/
theorem locallySurjective_of_shrink
    [UnivLE.{t, w}] {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {P Q : Cᵒᵖ ⥤ Type t} (f : P ⟶ Q)
    (h_f : Presheaf.IsLocallySurjective J
      (Functor.whiskerRight f (shrinkForget.{t, w}))) :
    Presheaf.IsLocallySurjective J f := by
  letI := h_f
  constructor
  intro X x
  have hS := Presheaf.imageSieve_mem J
    (Functor.whiskerRight f (shrinkForget.{t, w}))
    (equivShrink (Q.obj (Opposite.op X)) x)
  have hEq :
      Presheaf.imageSieve f x =
        Presheaf.imageSieve (Functor.whiskerRight f (shrinkForget.{t, w}))
          (equivShrink (Q.obj (Opposite.op X)) x) := by
    ext Y g
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨equivShrink (P.obj (Opposite.op Y)) z, ?_⟩
      change typeShrinkMap (f.app (Opposite.op Y))
          (equivShrink (P.obj (Opposite.op Y)) z) =
        typeShrinkMap (Q.map g.op)
          (equivShrink (Q.obj (Opposite.op X)) x)
      simpa [typeShrinkMap] using
        congrArg (equivShrink (Q.obj (Opposite.op Y))) hz
    · rintro ⟨z, hz⟩
      refine ⟨(equivShrink (P.obj (Opposite.op Y))).symm z, ?_⟩
      apply (equivShrink (Q.obj (Opposite.op Y))).injective
      change typeShrinkMap (f.app (Opposite.op Y)) z =
        typeShrinkMap (Q.map g.op)
          (equivShrink (Q.obj (Opposite.op X)) x) at hz
      simpa [typeShrinkMap] using hz
  rw [hEq]
  exact hS

/-- If weak equivalences are locally bijective in both type universes, then
`shrinkForget` preserves sheafification. -/
instance shrinkForget_preservesSheafification_of_WEqualsLocallyBijective
    [UnivLE.{t, w}] {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type t)] [HasWeakSheafify J (Type w)]
    [J.WEqualsLocallyBijective (Type t)] [J.WEqualsLocallyBijective (Type w)] :
    J.PreservesSheafification (shrinkForget.{t, w}) := by
  constructor
  intro P Q f hf
  have hinj := hf.isLocallyInjective
  have hsurj := hf.isLocallySurjective
  exact (J.W_iff_isLocallyBijective _).2
    ⟨isLocallyInjective_whisker_shrinkForget f hinj,
      isLocallySurjective_whisker_shrinkForget f hsurj⟩

end CategoryTheory.Sites
