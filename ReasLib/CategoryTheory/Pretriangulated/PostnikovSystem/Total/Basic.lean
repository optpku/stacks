module

public import ReasLib.CategoryTheory.DisplayedCategory.Total
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Displayed

/-!
# Total Category of Finite Postnikov Systems

This leaf packages finite rows and Postnikov systems on them into a
Grothendieck-style total category, using the generic displayed-category total.
The traditional component names are compatibility abbreviations. The forgetful functor is in
`Total.Forget`.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

/-- The total space of finite Postnikov systems of length `n`: an object consists of a finite
row and a Postnikov system on that row. -/
@[stacks 0D7Z "total category of finite Postnikov systems"]
abbrev Total (D : Type u) [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]
    (n : ℕ) :=
  DisplayedCategory.Total (PostnikovSystem.Morphism.displayedCategory D n)

namespace Total

variable {n : ℕ}

/-- The underlying finite row, under the traditional projection name. -/
abbrev base (P : Total D n) : ComposableArrows D n :=
  DisplayedCategory.Total.base P

/-- The carried Postnikov system, under the traditional projection name. -/
abbrev system (P : Total D n) : PostnikovSystem P.base := P.obj

/-- The traditional constructor, with the same row and system arguments. -/
abbrev mk (base : ComposableArrows D n) (system : PostnikovSystem base) : Total D n :=
  ⟨base, system⟩

/-- A row map and a compatible system morphism, owned by the generic total category. -/
@[stacks 0D7Z "morphism in the total category of finite Postnikov systems"]
abbrev Hom (P Q : Total D n) :=
  DisplayedCategory.Total.Hom (PostnikovSystem.Morphism.displayedCategory D n) P Q

/-- The underlying row map, under the traditional projection name. -/
abbrev Hom.base {P Q : Total D n} (f : Hom P Q) : P.base ⟶ Q.base :=
  DisplayedCategory.Total.Hom.base f

/-- The compatible system map, under the traditional projection name. -/
abbrev Hom.systemMap {P Q : Total D n} (f : Hom P Q) :
    PostnikovSystem.Morphism P.system Q.system f.base := f.displayed

/-- The traditional morphism constructor, with the same base and system-map arguments. -/
abbrev Hom.mk {P Q : Total D n} (base : P.base ⟶ Q.base)
    (systemMap : PostnikovSystem.Morphism P.system Q.system base) : Hom P Q :=
  ⟨base, systemMap⟩

namespace Hom

variable {P Q R : Total D n}

/-- The identity morphism of an object in the total category. -/
@[stacks 0D7Z]
abbrev id (P : Total D n) : Hom P P :=
  DisplayedCategory.Total.id (PostnikovSystem.Morphism.displayedCategory D n) P

/-- Composition of morphisms in the total category. -/
@[stacks 0D7Z]
abbrev comp (f : Hom P Q) (g : Hom Q R) : Hom P R :=
  DisplayedCategory.Total.comp f g

/-- The base component of an identity total morphism is an identity. -/
@[simp]
theorem id_base (P : Total D n) : (id P).base = 𝟙 P.base := rfl

/-- The system component of an identity total morphism is the canonical identity system map. -/
@[simp]
theorem id_systemMap (P : Total D n) :
    (id P).systemMap = PostnikovSystem.Morphism.id P.system := rfl

/-- Base components of total morphisms compose in the base category. -/
@[simp]
theorem comp_base (f : Hom P Q) (g : Hom Q R) :
    (comp f g).base = f.base ≫ g.base := rfl

/-- System components of total morphisms compose over the composite base map. -/
@[simp]
theorem comp_systemMap (f : Hom P Q) (g : Hom Q R) :
    (comp f g).systemMap =
      PostnikovSystem.Morphism.comp f.systemMap g.systemMap := rfl

/-- Total morphisms are determined by their base maps and stagewise auxiliary maps. -/
@[ext (iff := false)]
theorem ext {f g : Hom P Q} (hbase : f.base = g.base)
    (hsystem : ∀ i, f.systemMap.yMap i = g.systemMap.yMap i) : f = g := by
  cases f with
  | mk fb fm =>
    cases g with
    | mk gb gm =>
      change fb = gb at hbase
      cases hbase
      have hm : fm = gm := PostnikovSystem.Morphism.ext hsystem
      cases hm
      rfl

/-- Two total morphisms agree exactly when their base maps and every auxiliary-object
component agree. -/
@[simp, stacks 0D7Z]
theorem ext_iff {f g : Hom P Q} :
    f = g ↔ f.base = g.base ∧ ∀ i, f.systemMap.yMap i = g.systemMap.yMap i := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨hbase, hsystem⟩
    exact ext hbase hsystem

/-- The identity total morphism is a left identity for composition. -/
@[simp]
theorem id_comp (f : Hom P Q) : comp (id P) f = f :=
  DisplayedCategory.Total.id_comp f

/-- The identity total morphism is a right identity for composition. -/
@[simp]
theorem comp_id (f : Hom P Q) : comp f (id Q) = f :=
  DisplayedCategory.Total.comp_id f

/-- Composition of total morphisms is associative. -/
theorem comp_assoc {S : Total D n} (f : Hom P Q) (g : Hom Q R) (h : Hom R S) :
    comp (comp f g) h = comp f (comp g h) :=
  DisplayedCategory.Total.assoc f g h

end Hom

/-- The generic total-category instance, with the traditional `Hom` alias retained for field
notation. All data and laws are definitionally those of `DisplayedCategory.Total.category`. -/
@[stacks 0D7Z "category of finite Postnikov systems"]
instance instCategory : Category (Total D n) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.comp_assoc

/-- The base component of the categorical identity is an identity finite-row morphism. -/
@[simp]
theorem id_base (P : Total D n) : (𝟙 P : P ⟶ P).base = 𝟙 P.base := rfl

/-- The system component of the categorical identity is the identity Postnikov-system map. -/
@[simp]
theorem id_systemMap (P : Total D n) :
    (𝟙 P : P ⟶ P).systemMap = PostnikovSystem.Morphism.id P.system := rfl

/-- Base components of categorical composites compose in the category of finite rows. -/
@[simp]
theorem comp_base {P Q R : Total D n} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).base = f.base ≫ g.base := rfl

/-- System components of categorical composites are the composites of the system maps. -/
@[simp]
theorem comp_systemMap {P Q R : Total D n} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).systemMap =
      PostnikovSystem.Morphism.comp f.systemMap g.systemMap := rfl

/-- The auxiliary-object component of an identity total morphism is an identity. -/
@[simp, stacks 0D7Z "auxiliary evaluation of an identity"]
theorem id_yMap (P : Total D n) (i : Fin (n + 1)) :
    (𝟙 P : P ⟶ P).systemMap.yMap i = 𝟙 (P.system i) := rfl

/-- Auxiliary-object components of total morphisms compose pointwise. -/
@[simp, stacks 0D7Z "auxiliary evaluation of a composite"]
theorem comp_yMap {P Q R : Total D n} (f : P ⟶ Q) (g : Q ⟶ R)
    (i : Fin (n + 1)) :
    (f ≫ g).systemMap.yMap i = f.systemMap.yMap i ≫ g.systemMap.yMap i := rfl

end Total
end CategoryTheory.PostnikovSystem
