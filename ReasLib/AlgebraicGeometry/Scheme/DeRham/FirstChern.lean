module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.ClassRepresentative
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.FirstChern
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.LocallyRinged
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.HodgeFiltration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend

@[expose] public section

open CategoryTheory ComplexShape
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}} (f : X ⟶ S)


namespace FirstChern

/-- Closed logarithmic one-forms map to the additive de Rham object with a degree-one shift. -/
noncomputable def logarithmicInclusion :
    ShiftedHom
      ((DerivedCategory.singleFunctor
        (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) 0).obj
          (logarithmicForms f 1 : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
      (ClassRepresentative.additiveObject f) (1 : ℤ) :=
  let A := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let L : A := logarithmicForms f 1
  let e := HomologicalComplex.extendSingleIso embeddingUpNat L (1 : ℕ) (1 : ℤ) rfl
  let inclusion : (DerivedCategory.singleFunctor A 1).obj L ⟶
      ClassRepresentative.additiveObject f :=
    (DerivedCategory.singleFunctorIsoCompQ A 1).hom.app L ≫
      DerivedCategory.Q.map e.inv ≫
        DerivedCategory.Q.map
          (HomologicalComplex.extendMap (LogarithmicForms.toDeRham f 1) embeddingUpNat)
  ((DerivedCategory.singleFunctors A).shiftIso 1 0 1 rfl).inv.app L ≫
    inclusion⟦(1 : ℤ)⟧'

/-- Logarithmic first cohomology gives a degree-two additive de Rham representative. -/
noncomputable def logarithmicRepresentative (ξ : LogarithmicForms.H f 1 1) :
    ShiftedHom (ClassRepresentative.integerObject X)
      (ClassRepresentative.additiveObject f) (2 : ℤ) :=
  (Abelian.Ext.hom ξ).comp (logarithmicInclusion f) (by decide)

/-- The logarithmic realization preserves addition of first cohomology classes. -/
theorem logarithmicRepresentative_add (ξ η : LogarithmicForms.H f 1 1) :
    logarithmicRepresentative f (ξ + η) =
      logarithmicRepresentative f ξ + logarithmicRepresentative f η := by
  simp only [logarithmicRepresentative, Abelian.Ext.add_hom, ShiftedHom.add_comp]

end FirstChern

/-- The canonical relative de Rham first-Chern homomorphism on the Picard group,
induced by `dlog` for an arbitrary morphism of schemes (Stacks Tag 0FLE). -/
noncomputable def firstChernClassOfPicard : X.PicardGroup →+ cohomology f 2 :=
  AddMonoidHom.mk'
    (fun L ↦ ClassRepresentative.inverse f 2
      (FirstChern.logarithmicRepresentative f (LogarithmicForms.firstChernHom f L)))
    (fun L M ↦ by
      rw [map_add, FirstChern.logarithmicRepresentative_add, ClassRepresentative.inverse_add])

/-- The Picard first Chern class is recovered from its logarithmic representative. -/
theorem firstChernClassOfPicard_apply (L : X.PicardGroup) :
    firstChernClassOfPicard f L = ClassRepresentative.inverse f 2
      (FirstChern.logarithmicRepresentative f (LogarithmicForms.firstChernHom f L)) := rfl

/-- The relative de Rham first Chern class of an invertible module is the image of its
Picard class under the canonical first-Chern homomorphism. -/
noncomputable def firstChernClass (ℒ : X.Modules) [Scheme.Modules.Invertible ℒ] :
    cohomology f 2 :=
  firstChernClassOfPicard f (Scheme.Modules.picardClass ℒ)

/-- The module first Chern class specializes the canonical Picard-group homomorphism. -/
@[simp]
theorem firstChernClass_eq_firstChernClassOfPicard
    (ℒ : X.Modules) [Scheme.Modules.Invertible ℒ] :
    firstChernClass f ℒ = firstChernClassOfPicard f (Scheme.Modules.picardClass ℒ) := rfl

/-- The additive representative of the de Rham Chern class is its logarithmic representative. -/
theorem firstChernClass_spec (ℒ : X.Modules) [Scheme.Modules.Invertible ℒ] :
    ClassRepresentative.map f 2 (firstChernClass f ℒ) =
      FirstChern.logarithmicRepresentative f (LogarithmicForms.firstChernClass f ℒ) := by
  exact ClassRepresentative.map_inverse f 2 _

/-- A relative de Rham class is the first Chern class exactly when its representative is logarithmic. -/
theorem firstChernClass_eq_iff (ℒ : X.Modules) [Scheme.Modules.Invertible ℒ]
    (ξ : cohomology f 2) :
    ξ = firstChernClass f ℒ ↔ ClassRepresentative.map f 2 ξ =
      FirstChern.logarithmicRepresentative f (LogarithmicForms.firstChernClass f ℒ) := by
  rw [← firstChernClass_spec f ℒ]
  exact ⟨congrArg (ClassRepresentative.map f 2), fun h ↦ (ClassRepresentative.map_bijective f 2).injective h⟩

end AlgebraicGeometry.Scheme.DeRham
