module

public import ReasLib.Algebra.Category.Ring.Sheaf.Units
import all ReasLib.Algebra.Category.Ring.Sheaf.Units

/-!
# Maps of additive units sheaves

This file constructs the morphism on additive units sheaves induced by a
morphism of commutative-ring sheaves.
-/

-- The public section conversions use an implementation that
-- uses the private objectwise representation from the units-sheaf owner.
public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A Q R : Sheaf J CommRingCat.{max u v}}

/-- The additive-units section represented by a bundled unit, using the
objectwise additive presentation of the units sheaf. -/
noncomputable def unitsAddSheafSection
    [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{max u v})]
    (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} (g : (A.1.obj U)ˣ) : (unitsAddSheaf A).1.obj U :=
  Additive.ofMul g

section

variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{max u v})]

private theorem unitsAddSheafValue_section_impl (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} (g : (A.1.obj U)ˣ) :
    unitsAddSheafValue A (unitsAddSheafSection A g) = g.1 := rfl

/-- Reading out `unitsAddSheafSection A g` recovers the underlying ring
section of `g`. -/
theorem unitsAddSheafValue_section (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} (g : (A.1.obj U)ˣ) :
    unitsAddSheafValue A (unitsAddSheafSection A g) = g.1 :=
  unitsAddSheafValue_section_impl A g

end

/-- A section of the additive units sheaf, regarded as its bundled unit. -/
noncomputable def unitsAddSheafUnit
    [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{max u v})]
    (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} (g : (unitsAddSheaf A).1.obj U) : (A.1.obj U)ˣ :=
  Additive.toMul g

variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{max u v})]

private theorem unitsAddSheafValue_zero_impl (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} : unitsAddSheafValue A (0 : (unitsAddSheaf A).1.obj U) = 1 := rfl

/-- Reading out the additive zero gives the multiplicative unit of the ring. -/
theorem unitsAddSheafValue_zero (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} : unitsAddSheafValue A (0 : (unitsAddSheaf A).1.obj U) = 1 :=
  unitsAddSheafValue_zero_impl A

private theorem unitsAddSheafUnit_val_impl (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} (g : (unitsAddSheaf A).1.obj U) :
    (unitsAddSheafUnit A g).val = unitsAddSheafValue A g := rfl

/-- The bundled unit and the ring-valued readout have the same underlying value. -/
theorem unitsAddSheafUnit_val (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} (g : (unitsAddSheaf A).1.obj U) :
    (unitsAddSheafUnit A g).val = unitsAddSheafValue A g :=
  unitsAddSheafUnit_val_impl A g

private theorem unitsAddSheafSection_unit_impl (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} (g : (unitsAddSheaf A).1.obj U) :
    unitsAddSheafSection A (unitsAddSheafUnit A g) = g := rfl

/-- Converting an additive-units section to a unit and back recovers the
section. -/
theorem unitsAddSheafSection_unit (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} (g : (unitsAddSheaf A).1.obj U) :
    unitsAddSheafSection A (unitsAddSheafUnit A g) = g :=
  unitsAddSheafSection_unit_impl A g

private theorem unitsAddSheafUnit_section_impl (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} (g : (A.1.obj U)ˣ) :
    unitsAddSheafUnit A (unitsAddSheafSection A g) = g := rfl

/-- Converting a bundled unit to an additive section and back recovers the unit. -/
theorem unitsAddSheafUnit_section (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} (g : (A.1.obj U)ˣ) :
    unitsAddSheafUnit A (unitsAddSheafSection A g) = g :=
  unitsAddSheafUnit_section_impl A g

/-- Additive units sections are determined by their underlying ring sections. -/
theorem unitsAddSheafValue_injective (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} : Function.Injective (unitsAddSheafValue A (U := U)) := by
  intro x y h
  dsimp only [unitsAddSheafValue, unitsAddSheaf, unitsSheaf] at h ⊢
  exact Units.ext h

private theorem unitsAddSheafValue_add_impl (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} (x y : (unitsAddSheaf A).1.obj U) :
    unitsAddSheafValue A (x + y) =
      unitsAddSheafValue A x * unitsAddSheafValue A y := rfl

/-- Addition of additive units sections reads out as multiplication in the ring. -/
theorem unitsAddSheafValue_add (A : Sheaf J CommRingCat.{max u v})
    {U : Cᵒᵖ} (x y : (unitsAddSheaf A).1.obj U) :
    unitsAddSheafValue A (x + y) =
      unitsAddSheafValue A x * unitsAddSheafValue A y :=
  unitsAddSheafValue_add_impl A x y

private theorem unitsAddSheafValue_map_impl (A : Sheaf J CommRingCat.{max u v})
    {U V : Cᵒᵖ} (i : U ⟶ V) (g : (unitsAddSheaf A).1.obj U) :
    unitsAddSheafValue A ((unitsAddSheaf A).1.map i g) =
      A.1.map i (unitsAddSheafValue A g) := rfl

/-- Reading out an additive units section commutes with restriction on the site. -/
theorem unitsAddSheafValue_map (A : Sheaf J CommRingCat.{max u v})
    {U V : Cᵒᵖ} (i : U ⟶ V) (g : (unitsAddSheaf A).1.obj U) :
    unitsAddSheafValue A ((unitsAddSheaf A).1.map i g) =
      A.1.map i (unitsAddSheafValue A g) :=
  unitsAddSheafValue_map_impl A i g

/-- The sectionwise function on additive units induced by a morphism of
commutative-ring sheaves. -/
@[expose]
noncomputable def unitsAddMapFunction (π : A ⟶ Q) (U : Cᵒᵖ) :
    (unitsAddSheaf A).1.obj U → (unitsAddSheaf Q).1.obj U :=
  fun g ↦ unitsAddSheafSection Q
    (Units.map (π.hom.app U).hom.toMonoidHom (unitsAddSheafUnit A g))

/-- The induced function on additive units preserves zero. -/
theorem unitsAddMapFunction_zero (π : A ⟶ Q) (U : Cᵒᵖ) :
    unitsAddMapFunction π U 0 = 0 := by
  change Additive.ofMul
      ((Units.map (π.hom.app U).hom.toMonoidHom)
        (1 : (A.1.obj U)ˣ)) = Additive.ofMul (1 : (Q.1.obj U)ˣ)
  rw [map_one]

/-- The induced function on additive units preserves addition. -/
theorem unitsAddMapFunction_add (π : A ⟶ Q) (U : Cᵒᵖ)
    (x y : (unitsAddSheaf A).1.obj U) :
    unitsAddMapFunction π U (x + y) =
      unitsAddMapFunction π U x + unitsAddMapFunction π U y := by
  change unitsAddSheafSection Q
      ((Units.map (π.hom.app U).hom.toMonoidHom)
        (unitsAddSheafUnit A (x + y))) =
    unitsAddSheafSection Q
        ((Units.map (π.hom.app U).hom.toMonoidHom) (unitsAddSheafUnit A x)) +
      unitsAddSheafSection Q
        ((Units.map (π.hom.app U).hom.toMonoidHom) (unitsAddSheafUnit A y))
  have hxy : unitsAddSheafUnit A (x + y) =
      unitsAddSheafUnit A x * unitsAddSheafUnit A y := by rfl
  rw [hxy, map_mul]
  rfl

/-- The additive homomorphism on units sections induced by a morphism of
commutative-ring sheaves. -/
@[expose]
noncomputable def unitsAddMapHom (π : A ⟶ Q) (U : Cᵒᵖ) :
    (unitsAddSheaf A).1.obj U →+ (unitsAddSheaf Q).1.obj U where
  toFun := unitsAddMapFunction π U
  map_zero' := unitsAddMapFunction_zero π U
  map_add' := unitsAddMapFunction_add π U

/-- Naturality of the sectionwise map on additive units induced by a morphism of
commutative-ring sheaves. -/
theorem unitsAddMap_naturality (π : A ⟶ Q) {U V : Cᵒᵖ} (i : U ⟶ V) :
    (unitsAddSheaf A).1.map i ≫
        AddCommGrpCat.ofHom (unitsAddMapHom π V) =
      AddCommGrpCat.ofHom (unitsAddMapHom π U) ≫
        (unitsAddSheaf Q).1.map i := by
  apply ConcreteCategory.hom_ext
  intro g
  apply unitsAddSheafValue_injective Q
  simp only [ConcreteCategory.comp_apply]
  change unitsAddSheafValue Q
      (unitsAddMapFunction π V ((unitsAddSheaf A).1.map i g)) =
    Q.1.map i (unitsAddSheafValue Q (unitsAddMapFunction π U g))
  simp only [unitsAddMapFunction]
  rw [unitsAddSheafValue_section, unitsAddSheafValue_section]
  change (π.hom.app V).hom (A.1.map i (unitsAddSheafValue A g)) =
    Q.1.map i ((π.hom.app U).hom (unitsAddSheafValue A g))
  exact (ConcreteCategory.congr_hom (π.hom.naturality i))
    (unitsAddSheafValue A g)

/-- The morphism of additive units sheaves induced by a morphism of
commutative-ring sheaves. -/
@[expose]
noncomputable def unitsAddMap (π : A ⟶ Q) :
    unitsAddSheaf A ⟶ unitsAddSheaf Q :=
  ObjectProperty.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom (unitsAddMapHom π U)
      naturality := fun {_ _} i ↦ unitsAddMap_naturality π i }

/-- The component of `unitsAddMap π` is the additive form of the usual map on
units. -/
theorem unitsAddMap_app (π : A ⟶ Q) (U : Cᵒᵖ) :
    (unitsAddMap π).hom.app U =
      AddCommGrpCat.ofHom (unitsAddMapHom π U) := by
  rfl

/-- The map on additive units sheaves induced by an identity is the identity. -/
theorem unitsAddMap_id (A : Sheaf J CommRingCat.{max u v}) :
    unitsAddMap (𝟙 A) = 𝟙 (unitsAddSheaf A) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro g
  change unitsAddMapFunction (𝟙 A) U g = g
  simp only [unitsAddMapFunction]
  change unitsAddSheafSection A (unitsAddSheafUnit A g) = g
  exact unitsAddSheafSection_unit A g

/-- Maps on additive units sheaves respect composition. -/
theorem unitsAddMap_comp (π : A ⟶ Q) (ρ : Q ⟶ R) :
    unitsAddMap (π ≫ ρ) = unitsAddMap π ≫ unitsAddMap ρ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro g
  change unitsAddMapFunction (π ≫ ρ) U g =
    unitsAddMapFunction ρ U (unitsAddMapFunction π U g)
  simp only [unitsAddMapFunction]
  rw [unitsAddSheafUnit_section]
  rfl

end CategoryTheory.Sheaf
