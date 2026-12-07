module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra.Monoid
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying graded monoids of differential graded algebra sheaves

Forgetting the differential of a differential graded algebra retains a monoid object in the
monoidal category of integer-graded module sheaves.  This is the algebra owner used by relative
graded tensor products and graded flatness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.DifferentialGradedAlgebra

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable {𝒪 : Sheaf J CommRingCat.{w}}

-- Local declaration justification (parser conflict): these lexical aliases shorten the ambient
-- module and graded categories without competing with the public `DGA(𝒪)` notation scope.
local notation "ModO" => moduleCategory (J := J) (𝒪 := 𝒪)
local notation "GrdO" => GradedObject ℤ ModO

/-- Assemble the degree-zero unit of a differential graded algebra as a morphism of graded
objects. -/
noncomputable def gradedOneHom (A : DGA(𝒪)) : 𝟙_ GrdO ⟶ A.toComplex.X :=
  CategoryTheory.GradedObject.Monoidal.oneHom A.toGradedObject A.one

/-- Assemble homogeneous multiplication of a differential graded algebra as a morphism of
graded objects. -/
noncomputable def gradedMulHom (A : DGA(𝒪)) :
    A.toGradedObject ⊗ A.toGradedObject ⟶ A.toGradedObject :=
  CategoryTheory.GradedObject.Monoidal.mulHom A.toGradedObject A.mul

/-- The underlying graded monoid of a differential graded algebra sheaf. -/
noncomputable def toGradedMon (A : DGA(𝒪)) : Mon GrdO where
  X := A.toGradedObject
  mon :=
    { one := gradedOneHom A
      mul := gradedMulHom A
      one_mul := by
        apply (cancel_epi (λ_ A.toGradedObject).inv).1
        funext n
        change (CategoryTheory.GradedObject.Monoidal.leftUnitor A.toGradedObject).inv n ≫
            (CategoryTheory.GradedObject.Monoidal.tensorHom (gradedOneHom A)
          (𝟙 A.toGradedObject)) n ≫ gradedMulHom A n = _
        rw [CategoryTheory.GradedObject.Monoidal.leftUnitor_inv_apply]
        simp only [Category.assoc, CategoryTheory.GradedObject.Monoidal.ι_tensorHom_assoc,
          CategoryTheory.GradedObject.categoryOfGradedObjects_id]
        simp only [gradedMulHom, CategoryTheory.GradedObject.Monoidal.mulHom,
          CategoryTheory.GradedObject.Monoidal.ι_tensorObjDesc]
        have hOne : gradedOneHom A 0 =
            CategoryTheory.GradedObject.Monoidal.tensorUnit₀.hom ≫ A.one := by
          exact CategoryTheory.GradedObject.Monoidal.oneHom_zero _ _
        rw [hOne, tensorHom_id, ← comp_whiskerRight_assoc]
        simp only [Iso.inv_hom_id_assoc]
        rw [← A.one_mul n]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp, eqToHom_refl,
          CategoryTheory.GradedObject.categoryOfGradedObjects_id]
      mul_one := by
        apply (cancel_epi (ρ_ A.toGradedObject).inv).1
        funext n
        change (CategoryTheory.GradedObject.Monoidal.rightUnitor A.toGradedObject).inv n ≫
            (CategoryTheory.GradedObject.Monoidal.tensorHom (𝟙 A.toGradedObject)
          (gradedOneHom A)) n ≫ gradedMulHom A n = _
        rw [CategoryTheory.GradedObject.Monoidal.rightUnitor_inv_apply]
        simp only [Category.assoc, CategoryTheory.GradedObject.Monoidal.ι_tensorHom_assoc,
          CategoryTheory.GradedObject.categoryOfGradedObjects_id]
        simp only [gradedMulHom, CategoryTheory.GradedObject.Monoidal.mulHom,
          CategoryTheory.GradedObject.Monoidal.ι_tensorObjDesc]
        have hOne : gradedOneHom A 0 =
            CategoryTheory.GradedObject.Monoidal.tensorUnit₀.hom ≫ A.one := by
          exact CategoryTheory.GradedObject.Monoidal.oneHom_zero _ _
        rw [hOne, id_tensorHom, ← whiskerLeft_comp_assoc]
        simp only [Iso.inv_hom_id_assoc]
        rw [← A.mul_one n]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp, eqToHom_refl,
          CategoryTheory.GradedObject.categoryOfGradedObjects_id]
      mul_assoc := by
        change CategoryTheory.GradedObject.Monoidal.tensorHom (gradedMulHom A)
            (𝟙 A.toGradedObject) ≫ gradedMulHom A =
          (CategoryTheory.GradedObject.Monoidal.associator
            A.toGradedObject A.toGradedObject A.toGradedObject).hom ≫
            CategoryTheory.GradedObject.Monoidal.tensorHom
              (𝟙 A.toGradedObject) (gradedMulHom A) ≫ gradedMulHom A
        funext n
        apply CategoryTheory.GradedObject.Monoidal.tensorObj₃'_ext
        intro i j k h
        change CategoryTheory.GradedObject.Monoidal.ιTensorObj₃'
            A.toGradedObject A.toGradedObject A.toGradedObject i j k n h ≫
            (CategoryTheory.GradedObject.Monoidal.tensorHom (gradedMulHom A)
              (𝟙 A.toGradedObject)) n ≫ gradedMulHom A n = _
        simp only [CategoryTheory.GradedObject.categoryOfGradedObjects_comp]
        rw [CategoryTheory.GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc]
        dsimp only [CategoryTheory.GradedObject.Monoidal.ιTensorObj₃,
          CategoryTheory.GradedObject.Monoidal.ιTensorObj₃']
        simp only [Category.assoc, CategoryTheory.GradedObject.Monoidal.ι_tensorHom_assoc,
          CategoryTheory.GradedObject.categoryOfGradedObjects_id,
          id_tensorHom, tensorHom_id]
        rw [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]
        simp only [gradedMulHom, CategoryTheory.GradedObject.Monoidal.mulHom,
          CategoryTheory.GradedObject.Monoidal.ι_tensorObjDesc,
          eqToHom_refl, Category.comp_id]
        rw [reassoc_of% (A.mul_assoc i j k)]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] }

/-- A differential graded algebra map as a morphism of underlying graded monoids. -/
noncomputable def toGradedMonMap {A B : DGA(𝒪)} (f : A ⟶ B) :
    A.toGradedMon ⟶ B.toGradedMon :=
  Mon.Hom.mk' f.hom.f
    (CategoryTheory.GradedObject.Monoidal.oneHom_naturality A.one B.one f.hom.f f.comm_one)
    (CategoryTheory.GradedObject.Monoidal.mulHom_naturality A.mul B.mul f.hom.f
      (fun i j ↦ by simpa only [tensorHom_def, Category.assoc] using f.comm_mul i j))

/-- Forgetting differentials gives a functor from differential graded algebras to graded monoid
objects. -/
noncomputable def toGradedMonFunctor : DGA(𝒪) ⥤ Mon GrdO where
  obj := toGradedMon
  map := toGradedMonMap
  map_id := by intros; rfl
  map_comp := by intros; rfl

/-- The carrier of the underlying graded monoid is the graded object of homogeneous pieces. -/
@[simp]
theorem toGradedMon_X (A : DGA(𝒪)) : A.toGradedMon.X = A.toComplex.X := rfl

/-- The unit of the underlying graded monoid is the assembled degree-zero unit. -/
@[simp]
theorem toGradedMon_one (A : DGA(𝒪)) :
    A.toGradedMon.mon.one = gradedOneHom A := rfl

/-- Multiplication of the underlying graded monoid is assembled from homogeneous products. -/
@[simp]
theorem toGradedMon_mul (A : DGA(𝒪)) :
    A.toGradedMon.mon.mul = gradedMulHom A := rfl

/-- The underlying map of a graded-monoid bridge is the degreewise algebra map. -/
@[simp]
theorem toGradedMonMap_hom {A B : DGA(𝒪)} (f : A ⟶ B) :
    (toGradedMonMap f).hom = f.hom.f := rfl

end

end SheafOfModules.RingedSite.DifferentialGradedAlgebra

end
