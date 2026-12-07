module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

universe u v

namespace CategoryTheory

/-- The generic data underlying a Frobenius crystal is an endofunctor algebra.
For an F-crystal in the sense of Stacks 07N3, specialize `C` to crystals in
finite locally free modules and `F` to crystalline Frobenius pullback. -/
abbrev FrobeniusCrystal {C : Type u} [Category.{v} C] (F : C ⥤ C) :=
  Endofunctor.Algebra F

namespace FrobeniusCrystal

/-- The underlying object, with the source-facing field name. -/
abbrev obj {C : Type u} [Category.{v} C] {F : C ⥤ C}
    (𝓔 : FrobeniusCrystal F) : C := 𝓔.a

/-- The Frobenius morphism, with the source-facing field name. -/
abbrev frobenius {C : Type u} [Category.{v} C] {F : C ⥤ C}
    (𝓔 : FrobeniusCrystal F) : F.obj 𝓔.obj ⟶ 𝓔.obj := 𝓔.str

/-- The underlying endofunctor algebra of a Frobenius crystal. -/
def toEndofunctorAlgebra {C : Type u} [Category.{v} C] {F : C ⥤ C}
    (𝓔 : FrobeniusCrystal F) : Endofunctor.Algebra F :=
  𝓔

@[simp]
theorem toEndofunctorAlgebra_a {C : Type u} [Category.{v} C] {F : C ⥤ C}
    (𝓔 : FrobeniusCrystal F) : 𝓔.toEndofunctorAlgebra.a = 𝓔.obj :=
  rfl

@[simp]
theorem toEndofunctorAlgebra_str {C : Type u} [Category.{v} C] {F : C ⥤ C}
    (𝓔 : FrobeniusCrystal F) : 𝓔.toEndofunctorAlgebra.str = 𝓔.frobenius :=
  rfl

/-- Every generic endofunctor algebra has the source-facing crystal facade. -/
def ofEndofunctorAlgebra {C : Type u} [Category.{v} C] {F : C ⥤ C}
    (A : Endofunctor.Algebra F) : FrobeniusCrystal F :=
  A

@[simp]
theorem ofEndofunctorAlgebra_toEndofunctorAlgebra
    {C : Type u} [Category.{v} C] {F : C ⥤ C}
    (A : Endofunctor.Algebra F) :
    (ofEndofunctorAlgebra A).toEndofunctorAlgebra = A := by
  cases A
  rfl

@[simp]
theorem toEndofunctorAlgebra_ofEndofunctorAlgebra
    {C : Type u} [Category.{v} C] {F : C ⥤ C}
    (𝓔 : FrobeniusCrystal F) :
    ofEndofunctorAlgebra 𝓔.toEndofunctorAlgebra = 𝓔 := by
  cases 𝓔
  rfl

def toEndofunctorAlgebra_equiv {C : Type u} [Category.{v} C] {F : C ⥤ C} :
    FrobeniusCrystal F ≃ Endofunctor.Algebra F where
  toFun := toEndofunctorAlgebra
  invFun := ofEndofunctorAlgebra
  left_inv := toEndofunctorAlgebra_ofEndofunctorAlgebra
  right_inv := ofEndofunctorAlgebra_toEndofunctorAlgebra

/-- A Frobenius crystal is nondegenerate at a prime `p` when a morphism back to
its endofunctor image composes with Frobenius to a nonnegative power of `p`
times the identity of that image. -/
@[stacks 07N3 "nondegeneracy condition for an F-crystal"]
def IsNondegenerate {C : Type u} [Category.{v} C] [Preadditive C]
    {F : C ⥤ C} (p : ℕ) [Fact (Nat.Prime p)] (𝓔 : FrobeniusCrystal F) : Prop :=
  ∃ i : ℕ, ∃ V : 𝓔.obj ⟶ F.obj 𝓔.obj,
    𝓔.frobenius ≫ V = (p ^ i) • 𝟙 (F.obj 𝓔.obj)

end FrobeniusCrystal

end CategoryTheory
