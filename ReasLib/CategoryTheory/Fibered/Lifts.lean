module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Groupoid
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers

/-!
# Categories of lifts along a base morphism

For a functor `p : 𝒳 ⥤ 𝒮`, a base morphism `f : R ⟶ S`, and an object `x` of the
fibre `p.Fiber S`, the category `p.ObjectLift f x` has as objects the morphisms
`x' ⟶ x` lying over `f`, and as morphisms the fibre morphisms over `R` making the
over-triangle commute. The type `p.lifts f x` records isomorphism classes of this
category.
-/

@[expose] public section

universe v₁ u₁ v₂ u₂

open CategoryTheory

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

/-- The category of lifts of a fibre object `x` along a base morphism `f`. Objects are
arrows to `x` lying over `f`. -/
def ObjectLift (p : 𝒳 ⥤ 𝒮) {R S : 𝒮} (f : R ⟶ S) (x : p.Fiber S) : Type max u₂ v₂ :=
  { a : Over (Fiber.fiberInclusion.obj x) // p.IsHomLift f a.hom }

namespace ObjectLift

variable {p : 𝒳 ⥤ 𝒮} {R S : 𝒮} {f : R ⟶ S} {x : p.Fiber S}

/-- A lift is a total morphism lying over the given base arrow. -/
instance isHomLift (a : ObjectLift p f x) : p.IsHomLift f a.val.hom := a.property

/-- The domain object in the total category of a lift. -/
abbrev left (a : ObjectLift p f x) : 𝒳 := a.val.left

/-- The underlying total morphism of a lift. -/
abbrev hom (a : ObjectLift p f x) : a.left ⟶ Fiber.fiberInclusion.obj x := a.val.hom

/-- The domain of a lift, as an object of the fibre over the domain of `f`. -/
def domain (a : ObjectLift p f x) : p.Fiber R :=
  Fiber.mk (IsHomLift.domain_eq p f a.hom)

end ObjectLift

variable {p : 𝒳 ⥤ 𝒮} {R S : 𝒮} {f : R ⟶ S} {x : p.Fiber S}

/-- Morphisms of lifts are morphisms in the fibre over the domain of `f` that fill the
over-triangle. -/
instance objectLiftCategory : Category.{v₂} (ObjectLift p f x) where
  Hom a b :=
    { η : ObjectLift.domain a ⟶ ObjectLift.domain b //
      Fiber.fiberInclusion.map η ≫ b.val.hom = a.val.hom }
  id a := ⟨𝟙 (ObjectLift.domain a), by simp⟩
  comp η θ := ⟨η.val ≫ θ.val, by
    rw [Functor.map_comp, Category.assoc, θ.property, η.property]⟩
  id_comp := by
    intro a b η
    exact Subtype.ext (Category.id_comp η.val)
  comp_id := by
    intro a b η
    exact Subtype.ext (Category.comp_id η.val)
  assoc := by
    intro a b c d η θ κ
    exact Subtype.ext (Category.assoc η.val θ.val κ.val)

namespace ObjectLift

variable {p : 𝒳 ⥤ 𝒮} {R S : 𝒮} {f : R ⟶ S} {x : p.Fiber S}

/-- Package a total morphism lying over `f` as an object of the lift category. -/
def ofHom (f : R ⟶ S) (x : p.Fiber S) {y : 𝒳}
    (φ : y ⟶ Fiber.fiberInclusion.obj x) [h : p.IsHomLift f φ] :
    ObjectLift p f x :=
  ⟨Over.mk φ, Over.mk_hom φ ▸ h⟩

/-- The packaged lift recovers the supplied total morphism. -/
theorem ofHom_hom (f : R ⟶ S) (x : p.Fiber S) {y : 𝒳}
    (φ : y ⟶ Fiber.fiberInclusion.obj x) [p.IsHomLift f φ] :
    (ofHom f x φ).hom = φ := rfl

/-- The fibre-domain of a packaged lift is the source of the supplied morphism. -/
theorem ofHom_left (f : R ⟶ S) (x : p.Fiber S) {y : 𝒳}
    (φ : y ⟶ Fiber.fiberInclusion.obj x) [p.IsHomLift f φ] :
    (ofHom f x φ).left = y := rfl

/-- Build a morphism of lifts from a fibre morphism filling the over-triangle. -/
def homMk {a b : ObjectLift p f x} (η : a.domain ⟶ b.domain)
    (w : Fiber.fiberInclusion.map η ≫ b.hom = a.hom) : a ⟶ b :=
  ⟨η, w⟩

/-- `homMk` recovers the supplied fibre morphism. -/
theorem homMk_val {a b : ObjectLift p f x} (η : a.domain ⟶ b.domain)
    (w : Fiber.fiberInclusion.map η ≫ b.hom = a.hom) :
    (homMk η w).val = η := rfl

/-- The forgetful functor from the lift category to the total category. -/
def forget : ObjectLift p f x ⥤ 𝒳 where
  obj a := a.left
  map η := Fiber.fiberInclusion.map η.val
  map_id := by intros; rfl
  map_comp := by intros; rfl

/-- The forgetful functor sends a lift to the domain of its underlying arrow. -/
theorem forget_obj (a : ObjectLift p f x) : forget.obj a = a.left := rfl

/-- The forgetful functor sends a morphism of lifts to the underlying total morphism. -/
theorem forget_map {a b : ObjectLift p f x} (η : a ⟶ b) :
    forget.map η = Fiber.fiberInclusion.map η.val := rfl

/-- A lift is a total morphism lying over `f` whose domain lies over the domain of `f`. -/
theorem spec (a : ObjectLift p f x) :
    p.IsHomLift f a.hom ∧ p.obj a.left = R :=
  ⟨inferInstance, IsHomLift.domain_eq p f a.hom⟩

/-- A morphism of lifts is a fibre morphism over `𝟙 R` filling the over-triangle. -/
theorem hom_spec {a b : ObjectLift p f x} (η : a ⟶ b) :
    p.IsHomLift (𝟙 R) (Fiber.fiberInclusion.map η.val) ∧
      Fiber.fiberInclusion.map η.val ≫ b.hom = a.hom :=
  ⟨inferInstance, η.property⟩

/-- The fibre-domain of a lift is the domain object of its underlying arrow. -/
theorem domain_obj (a : ObjectLift p f x) :
    Fiber.fiberInclusion.obj a.domain = a.left := rfl

end ObjectLift

/-- If `p` is cofibered in groupoids, then the category of lifts along `f` is a groupoid. -/
instance objectLiftIsGroupoid [IsFibered.InGroupoids p.op] :
    IsGroupoid (ObjectLift p f x) where
  all_isIso {a b} η := by
    have op_lift {U V : 𝒮} {y z : 𝒳} (g : U ⟶ V) (φ : y ⟶ z)
        (h : p.IsHomLift g φ) : p.op.IsHomLift g.op φ.op := by
      cases h
      exact IsHomLift.map (p := p.op) _
    have unop_lift {U V : 𝒮ᵒᵖ} {y z : 𝒳ᵒᵖ} (g : U ⟶ V) (φ : y ⟶ z)
        (h : p.op.IsHomLift g φ) : p.IsHomLift g.unop φ.unop := by
      cases h
      exact IsHomLift.map (p := p) _
    let a' : p.op.Fiber (Opposite.op R) :=
      ⟨Opposite.op a.left, congrArg Opposite.op a.domain.property⟩
    let b' : p.op.Fiber (Opposite.op R) :=
      ⟨Opposite.op b.left, congrArg Opposite.op b.domain.property⟩
    let η' : b' ⟶ a' :=
      ⟨(Fiber.fiberInclusion.map η.val).op, op_lift (𝟙 R) _ η.val.property⟩
    let θ' : a' ⟶ b' := IsFibered.InGroupoids.fiberInverse (Opposite.op R) η'
    let θ : b.domain ⟶ a.domain :=
      ⟨(Fiber.fiberInclusion.map θ').unop,
        unop_lift (𝟙 (Opposite.op R)) _ θ'.property⟩
    have hηθ : Fiber.fiberInclusion.map η.val ≫ Fiber.fiberInclusion.map θ =
        𝟙 a.left :=
      congrArg (fun δ : a' ⟶ a' ↦ (Fiber.fiberInclusion.map δ).unop)
        (IsFibered.InGroupoids.fiberInverse_comp (Opposite.op R) η')
    have hθη : Fiber.fiberInclusion.map θ ≫ Fiber.fiberInclusion.map η.val =
        𝟙 b.left :=
      congrArg (fun δ : b' ⟶ b' ↦ (Fiber.fiberInclusion.map δ).unop)
        (IsFibered.InGroupoids.comp_fiberInverse (Opposite.op R) η')
    have w : Fiber.fiberInclusion.map θ ≫ a.hom = b.hom := calc
      _ = Fiber.fiberInclusion.map θ ≫ (Fiber.fiberInclusion.map η.val ≫ b.hom) :=
        congrArg (fun k : a.left ⟶ Fiber.fiberInclusion.obj x ↦
          Fiber.fiberInclusion.map θ ≫ k) η.property.symm
      _ = (Fiber.fiberInclusion.map θ ≫ Fiber.fiberInclusion.map η.val) ≫ b.hom :=
        (Category.assoc _ _ _).symm
      _ = (𝟙 b.left) ≫ b.hom := congrArg (fun k : b.left ⟶ b.left ↦ k ≫ b.hom) hθη
      _ = b.hom := Category.id_comp _
    refine ⟨⟨ObjectLift.homMk θ w, ?_, ?_⟩⟩
    · apply Subtype.ext
      apply Fiber.hom_ext
      exact hηθ
    · apply Subtype.ext
      apply Fiber.hom_ext
      exact hθη

/-- The type of isomorphism classes of lifts of `x` along `f`. -/
def lifts (p : 𝒳 ⥤ 𝒮) {R S : 𝒮} (f : R ⟶ S) (x : p.Fiber S) : Type max u₂ v₂ :=
  isomorphismClasses.obj (Cat.of (ObjectLift p f x))

/-- The isomorphism class of a lift is the class of the packaged underlying morphism. -/
theorem lifts_mk (a : ObjectLift p f x) :
    (Quotient.mk'' a : lifts p f x) = Quotient.mk'' (ObjectLift.ofHom f x a.hom) := rfl

end CategoryTheory.Functor
