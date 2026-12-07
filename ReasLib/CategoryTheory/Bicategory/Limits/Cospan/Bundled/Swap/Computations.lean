module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Swap.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Swap.Map
import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Computations
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for swapping bundled bicategorical cospans

This file exposes the generator-level action and involutivity of `Cospan.swap`. The bridge
statements to `CospanTransform.swap` and `CospanTransform.Hom.swap` keep downstream arguments
at the raw walking-cospan layer when that is more convenient.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]

namespace swap

/-- Swapping a bundled cospan exchanges its left endpoint with its right endpoint. -/
@[simp]
theorem obj.left (S : Cospan B) :
    ((Cospan.swap B).obj S).left = S.right := by
  rfl

/-- Swapping a bundled cospan exchanges its right endpoint with its left endpoint. -/
@[simp]
theorem obj.right (S : Cospan B) :
    ((Cospan.swap B).obj S).right = S.left := by
  rfl

/-- Swapping a bundled cospan preserves its common target. -/
@[simp]
theorem obj.base (S : Cospan B) :
    ((Cospan.swap B).obj S).base = S.base := by
  rfl

/-- The left leg of a swapped bundled cospan is its original right leg. -/
@[simp]
theorem obj.fst (S : Cospan B) :
    ((Cospan.swap B).obj S).fst = S.snd := by
  rfl

/-- The right leg of a swapped bundled cospan is its original left leg. -/
@[simp]
theorem obj.snd (S : Cospan B) :
    ((Cospan.swap B).obj S).snd = S.fst := by
  rfl

/-- Forgetting the bundled wrapper after swapping a cospan morphism gives the raw swapped
cospan transformation. -/
@[simp]
theorem map.toCospanTransform
    {S T : Cospan B} (ψ : S ⟶ T) :
    Hom.toCospanTransform ((Cospan.swap B).map ψ) =
      CospanTransform.swap (Hom.toCospanTransform ψ) := by
  rfl

/-- Swapping a bundled-cospan morphism exchanges its left component with its right
component. -/
@[simp]
theorem map.left {S T : Cospan B} (ψ : S ⟶ T) :
    Hom.left ((Cospan.swap B).map ψ) = Hom.right ψ := by
  rfl

/-- Swapping a bundled-cospan morphism exchanges its right component with its left
component. -/
@[simp]
theorem map.right {S T : Cospan B} (ψ : S ⟶ T) :
    Hom.right ((Cospan.swap B).map ψ) = Hom.left ψ := by
  rfl

/-- Swapping a bundled-cospan morphism preserves its common-target component. -/
@[simp]
theorem map.base {S T : Cospan B} (ψ : S ⟶ T) :
    Hom.base ((Cospan.swap B).map ψ) = Hom.base ψ := by
  rfl

/-- The left comparison of a swapped bundled-cospan morphism is its original right
comparison. -/
@[simp]
theorem map.leftIso {S T : Cospan B} (ψ : S ⟶ T) :
    Hom.leftIso ((Cospan.swap B).map ψ) = Hom.rightIso ψ := by
  rfl

/-- The right comparison of a swapped bundled-cospan morphism is its original left
comparison. -/
@[simp]
theorem map.rightIso {S T : Cospan B} (ψ : S ⟶ T) :
    Hom.rightIso ((Cospan.swap B).map ψ) = Hom.leftIso ψ := by
  rfl

/-- Forgetting the bundled wrapper after swapping a `2`-morphism gives the raw swapped
cospan modification. -/
@[simp]
theorem map₂.toModification
    {S T : Cospan B} {ψ φ : S ⟶ T} (Γ : ψ ⟶ φ) :
    Hom₂.toModification ((Cospan.swap B).map₂ Γ) =
      CospanTransform.Hom.swap (Hom₂.toModification Γ) := by
  rfl

/-- Swapping a bundled-cospan `2`-morphism exchanges its left cell with its right cell. -/
@[simp]
theorem map₂.left
    {S T : Cospan B} {ψ φ : S ⟶ T} (Γ : ψ ⟶ φ) :
    Hom₂.left ((Cospan.swap B).map₂ Γ) = Hom₂.right Γ := by
  rfl

/-- Swapping a bundled-cospan `2`-morphism exchanges its right cell with its left cell. -/
@[simp]
theorem map₂.right
    {S T : Cospan B} {ψ φ : S ⟶ T} (Γ : ψ ⟶ φ) :
    Hom₂.right ((Cospan.swap B).map₂ Γ) = Hom₂.left Γ := by
  rfl

/-- Swapping a bundled-cospan `2`-morphism preserves its common-target cell. -/
@[simp]
theorem map₂.base
    {S T : Cospan B} {ψ φ : S ⟶ T} (Γ : ψ ⟶ φ) :
    Hom₂.base ((Cospan.swap B).map₂ Γ) = Hom₂.base Γ := by
  rfl

/-- Bundled cospan swap preserves identity `1`-morphisms strictly. -/
@[simp]
theorem map.id (S : Cospan B) :
    (Cospan.swap B).map (𝟙 S) = 𝟙 ((Cospan.swap B).obj S) := by
  apply InducedBicategory.hom_ext
  exact CospanTransform.mk_components (CospanTransform.id S.snd S.fst)

/-- Bundled cospan swap preserves composition of `1`-morphisms strictly. -/
@[simp]
theorem map.comp {R S T : Cospan B} (ψ : R ⟶ S) (φ : S ⟶ T) :
    (Cospan.swap B).map (ψ ≫ φ) =
      (Cospan.swap B).map ψ ≫ (Cospan.swap B).map φ := by
  apply InducedBicategory.hom_ext
  exact CospanTransform.mk_components
    (CospanTransform.comp
      (CospanTransform.swap (Hom.toCospanTransform ψ))
      (CospanTransform.swap (Hom.toCospanTransform φ)))

/-- The identity comparison of bundled cospan swap is the equality isomorphism supplied by
its strict object. -/
theorem mapId.eqToIso (S : Cospan B) :
    (Cospan.swap B).mapId S = eqToIso ((Cospan.swap B).map_id S) := by
  rfl

/-- The composition comparison of bundled cospan swap is the equality isomorphism supplied
by its strict object. -/
theorem mapComp.eqToIso
    {R S T : Cospan B} (ψ : R ⟶ S) (φ : S ⟶ T) :
    (Cospan.swap B).mapComp ψ φ =
      eqToIso ((Cospan.swap B).map_comp ψ φ) := by
  rfl

/-- Swapping the endpoints and legs of a bundled cospan twice recovers the original
cospan. -/
@[simp, stacks 0040 "involutivity of bundled bicategorical cospan swap"]
theorem obj.involution (S : Cospan B) :
    (Cospan.swap B).obj ((Cospan.swap B).obj S) = S := by
  rfl

/-- Swapping a bundled-cospan morphism twice recovers the original morphism. -/
@[simp]
theorem map.involution {S T : Cospan B} (ψ : S ⟶ T) :
    (Cospan.swap B).map ((Cospan.swap B).map ψ) = ψ := by
  apply InducedBicategory.hom_ext
  exact CospanTransform.mk_components (Hom.toCospanTransform ψ)

private theorem transport_app {S T : Cospan B} {ψ φ : S ⟶ T} (h : ψ = φ)
    (a : LocallyDiscrete Limits.WalkingCospan) :
    (Hom₂.toModification (eqToHom h)).as.app a =
      eqToHom (congrArg (fun χ : S ⟶ T => (Hom.toCospanTransform χ).app a) h) := by
  cases h
  rfl

/-- After the canonical endpoint transports, swapping a bundled-cospan `2`-morphism twice
recovers the original `2`-morphism. -/
@[simp]
theorem map₂.involution
    {S T : Cospan B} {ψ φ : S ⟶ T} (Γ : ψ ⟶ φ) :
    eqToHom (map.involution ψ).symm ≫
        (Cospan.swap B).map₂ ((Cospan.swap B).map₂ Γ) ≫
      eqToHom (map.involution φ) = Γ := by
  apply InducedBicategory.hom₂_ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  rintro ⟨a⟩
  change (Hom₂.toModification (eqToHom (map.involution ψ).symm)).as.app ⟨a⟩ ≫
      (Hom₂.toModification ((Cospan.swap B).map₂ ((Cospan.swap B).map₂ Γ))).as.app ⟨a⟩ ≫
      (Hom₂.toModification (eqToHom (map.involution φ))).as.app ⟨a⟩ = _
  rw [transport_app, transport_app]
  cases a with
  | none =>
    change 𝟙 _ ≫ Hom₂.base Γ ≫ 𝟙 _ = Hom₂.base Γ
    simp only [Category.id_comp, Category.comp_id]
  | some a =>
    cases a with
    | left =>
      change 𝟙 _ ≫ Hom₂.left Γ ≫ 𝟙 _ = Hom₂.left Γ
      simp only [Category.id_comp, Category.comp_id]
    | right =>
      change 𝟙 _ ≫ Hom₂.right Γ ≫ 𝟙 _ = Hom₂.right Γ
      simp only [Category.id_comp, Category.comp_id]

end swap

/- This module introduces no data-bearing declaration. Its statements expose the direct
field swap, the strict comparison isomorphisms, and the canonical transports required by
involutivity on `2`-morphisms. -/

end CategoryTheory.Bicategory.Cospan
