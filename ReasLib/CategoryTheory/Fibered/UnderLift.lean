module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Groupoid
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers

/-!
# Fibered categories of lifts along a base morphism

For a functor `p : 𝒳 ⥤ 𝒮`, a base morphism `f : U ⟶ V`, and a fibre object `x`
over `U`, the category `p.UnderLift f x` has as objects the morphisms `x ⟶ x'`
lying over `f`, and as morphisms the fibre morphisms over `V` making the
under-triangle commute.
-/

@[expose] public section

universe v₁ u₁ v₂ u₂

open CategoryTheory

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

/-- The category of lifts of a fibre object `x` along a base morphism `f`. Objects are
arrows out of `x` lying over `f`. -/
def UnderLift (p : 𝒳 ⥤ 𝒮) {U V : 𝒮} (f : U ⟶ V) (x : p.Fiber U) : Type max u₂ v₂ :=
  { a : Under (Fiber.fiberInclusion.obj x) // p.IsHomLift f a.hom }

namespace UnderLift

variable {p : 𝒳 ⥤ 𝒮} {U V : 𝒮} {f : U ⟶ V} {x : p.Fiber U}

/-- A lift is a total morphism lying over the given base arrow. -/
instance isHomLift (a : UnderLift p f x) : p.IsHomLift f a.val.hom := a.property

/-- The codomain object in the total category of a lift. -/
abbrev right (a : UnderLift p f x) : 𝒳 := a.val.right

/-- The underlying total morphism of a lift. -/
abbrev hom (a : UnderLift p f x) : Fiber.fiberInclusion.obj x ⟶ a.right := a.val.hom

/-- The codomain of a lift, as an object of the fibre over the codomain of `f`. -/
def codomain (a : UnderLift p f x) : p.Fiber V :=
  Fiber.mk (IsHomLift.codomain_eq p f a.hom)

end UnderLift

variable {p : 𝒳 ⥤ 𝒮} {U V : 𝒮} {f : U ⟶ V} {x : p.Fiber U}

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms of lifts are morphisms in the fibre over the codomain of `f` that fill the
under-triangle. -/
instance underLiftCategory : Category.{v₂} (UnderLift p f x) where
  Hom a b :=
    { η : UnderLift.codomain a ⟶ UnderLift.codomain b //
      a.val.hom ≫ Fiber.fiberInclusion.map η = b.val.hom }
  id a := ⟨𝟙 (UnderLift.codomain a), by
    change a.val.hom ≫ 𝟙 a.val.right = a.val.hom
    exact Category.comp_id _⟩
  comp η θ := ⟨η.val ≫ θ.val, by
    rw [Functor.map_comp, ← Category.assoc, η.property, θ.property]⟩
  id_comp η := Subtype.ext (Category.id_comp η.val)
  comp_id η := Subtype.ext (Category.comp_id η.val)
  assoc η θ ι := Subtype.ext (Category.assoc η.val θ.val ι.val)

namespace UnderLift

variable {p : 𝒳 ⥤ 𝒮} {U V : 𝒮} {f : U ⟶ V} {x : p.Fiber U}

/-- Package a total morphism lying over `f` as an object of the lift category. -/
def ofHom (f : U ⟶ V) (x : p.Fiber U) {y : 𝒳}
    (φ : Fiber.fiberInclusion.obj x ⟶ y) [h : p.IsHomLift f φ] :
    UnderLift p f x :=
  ⟨Under.mk φ, Under.mk_hom φ ▸ h⟩

/-- The packaged lift recovers the supplied total morphism. -/
theorem ofHom_hom (f : U ⟶ V) (x : p.Fiber U) {y : 𝒳}
    (φ : Fiber.fiberInclusion.obj x ⟶ y) [p.IsHomLift f φ] :
    (ofHom f x φ).hom = φ := rfl

/-- The fibre-codomain of a packaged lift is the target of the supplied morphism. -/
theorem ofHom_right (f : U ⟶ V) (x : p.Fiber U) {y : 𝒳}
    (φ : Fiber.fiberInclusion.obj x ⟶ y) [p.IsHomLift f φ] :
    (ofHom f x φ).right = y := rfl

/-- Build a morphism of lifts from a fibre morphism filling the under-triangle. -/
def homMk {a b : UnderLift p f x} (η : a.codomain ⟶ b.codomain)
    (w : a.hom ≫ Fiber.fiberInclusion.map η = b.hom) : a ⟶ b :=
  ⟨η, w⟩

/-- `homMk` recovers the supplied fibre morphism. -/
theorem homMk_val {a b : UnderLift p f x} (η : a.codomain ⟶ b.codomain)
    (w : a.hom ≫ Fiber.fiberInclusion.map η = b.hom) :
    (homMk η w).val = η := rfl

/-- The forgetful functor from the lift category to the total category. -/
def forget : UnderLift p f x ⥤ 𝒳 where
  obj a := a.right
  map η := Fiber.fiberInclusion.map η.val
  map_id a := Fiber.fiberInclusion.map_id a.codomain
  map_comp η θ := Fiber.fiberInclusion.map_comp η.val θ.val

/-- The forgetful functor sends a lift to the codomain of its underlying arrow. -/
theorem forget_obj (a : UnderLift p f x) : forget.obj a = a.right := rfl

/-- The forgetful functor sends a morphism of lifts to the underlying total morphism. -/
theorem forget_map {a b : UnderLift p f x} (η : a ⟶ b) :
    forget.map η = Fiber.fiberInclusion.map η.val := rfl

/-- A lift is a total morphism lying over `f` whose codomain lies over the codomain of `f`. -/
theorem spec (a : UnderLift p f x) :
    p.IsHomLift f a.hom ∧ p.obj a.right = V :=
  ⟨inferInstance, IsHomLift.codomain_eq p f a.hom⟩

/-- A morphism of lifts is a fibre morphism over `𝟙 V` filling the under-triangle. -/
theorem hom_spec {a b : UnderLift p f x} (η : a ⟶ b) :
    p.IsHomLift (𝟙 V) (Fiber.fiberInclusion.map η.val) ∧
      a.hom ≫ Fiber.fiberInclusion.map η.val = b.hom :=
  ⟨inferInstance, η.property⟩

/-- The fibre-codomain of a lift is the codomain object of its underlying arrow. -/
theorem codomain_obj (a : UnderLift p f x) :
    Fiber.fiberInclusion.obj a.codomain = a.right := rfl

end UnderLift

/-- If `p` is fibred in groupoids, then the category of lifts along `f` is a groupoid. -/
instance underLiftIsGroupoid [IsFibered.InGroupoids p] :
    IsGroupoid (UnderLift p f x) where
  all_isIso {a b} η := by
    let ψ := IsFibered.InGroupoids.fiberInverse V η.val
    have hψ : b.hom ≫ Fiber.fiberInclusion.map ψ = a.hom :=
      calc
        b.hom ≫ Fiber.fiberInclusion.map ψ =
            (a.hom ≫ Fiber.fiberInclusion.map η.val) ≫ Fiber.fiberInclusion.map ψ :=
          congrArg (fun k ↦ k ≫ Fiber.fiberInclusion.map ψ) η.property.symm
        _ = a.hom ≫ Fiber.fiberInclusion.map (η.val ≫ ψ) :=
          (Category.assoc _ _ _).trans
            (congrArg (fun k ↦ a.hom ≫ k) (Fiber.fiberInclusion.map_comp η.val ψ).symm)
        _ = a.hom ≫ Fiber.fiberInclusion.map (𝟙 a.codomain) :=
          congrArg (fun k ↦ a.hom ≫ Fiber.fiberInclusion.map k)
            (IsFibered.InGroupoids.comp_fiberInverse V η.val)
        _ = a.hom :=
          (congrArg (fun k ↦ a.hom ≫ k) (Fiber.fiberInclusion.map_id a.codomain)).trans
            (Category.comp_id _)
    exact ⟨⟨UnderLift.homMk ψ hψ,
      Subtype.ext (IsFibered.InGroupoids.comp_fiberInverse V η.val),
      Subtype.ext (IsFibered.InGroupoids.fiberInverse_comp V η.val)⟩⟩

end CategoryTheory.Functor
