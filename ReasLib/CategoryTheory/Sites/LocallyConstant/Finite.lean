module

public import ReasLib.CategoryTheory.Sites.LocallyConstant.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Finite locally constant sheaves

This leaf specializes `Sheaf.IsLocallyConstantWith` to finite sets, finite
groups, finite abelian groups, and finite-type modules.
-/

@[expose] public section

universe u v w z

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Sheaf

/-- A constant model satisfying `P` supplies constant charts on the identity cover.
This uses the proved comparison for restriction to a slice. -/
private theorem finite_constant_models
    {D : Type w} [Category.{z} D]
    [HasWeakSheafify J D] [∀ U : C, HasWeakSheafify (J.over U) D]
    {FD : D → D → Type*} {CD : D → Type*}
    [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory D FD]
    [J.WEqualsLocallyBijective D]
    [∀ U : C, (J.over U).WEqualsLocallyBijective D]
    (P : D → Prop) (E : D) (hE : P E) :
    IsLocallyConstantWith (J := J) P ((constantSheaf J D).obj E) where
  existsConstantCover U := by
    refine ⟨PUnit, fun _ ↦ Over.mk (𝟙 U), ?_, ?_⟩
    · intro Y
      have h : Sieve.ofObjects (fun _ : PUnit ↦ Over.mk (𝟙 U)) Y = ⊤ := by
        ext Z f
        constructor
        · intro _
          trivial
        · intro _
          exact ⟨PUnit.unit, ⟨Over.homMk Z.hom (by exact Category.comp_id _)⟩⟩
      rw [h]
      exact (J.over U).top_mem Y
    · intro i
      exact ⟨E, hE, ⟨constantSheafOverObjIso (J := J) U E⟩⟩

section FiniteLocallyConstantTypes

variable [HasWeakSheafify J (Type w)]
variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]

/-- A set-valued sheaf is finite locally constant when its local constant models have
finite values. -/
abbrev IsFiniteLocallyConstant (F : Sheaf J (Type w)) : Prop :=
  IsLocallyConstantWith (J := J) Finite F

namespace IsFiniteLocallyConstant

/-- The finite constant charts supplied by a finite locally constant set-valued sheaf. -/
theorem existsFiniteConstantCover (F : Sheaf J (Type w)) [IsFiniteLocallyConstant F]
    (U : C) :
    ∃ (I : Type (max u v)) (X : I → Over U), (J.over U).CoversTop X ∧
      ∀ i : I, ∃ E : Type w, Finite E ∧
        Nonempty (F.over (X i).left ≅ (constantSheaf (J.over (X i).left) (Type w)).obj E) := by
  exact IsLocallyConstantWith.existsConstantCover (F := F) U

end IsFiniteLocallyConstant

/-- The object property of finite locally constant set-valued sheaves. -/
abbrev finiteLocallyConstant (J : GrothendieckTopology C) [HasWeakSheafify J (Type w)]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)] : ObjectProperty (Sheaf J (Type w)) :=
  fun F ↦ IsFiniteLocallyConstant F

/-- A finite locally constant sheaf of sets is locally constant. -/
instance IsFiniteLocallyConstant.toIsLocallyConstant (F : Sheaf J (Type w))
    [IsFiniteLocallyConstant F] : IsLocallyConstant F := by
  constructor
  intro U
  obtain ⟨I, X, hX, h⟩ :=
    IsLocallyConstantWith.existsConstantCover (P := Finite) (F := F) U
  refine ⟨I, X, hX, ?_⟩
  intro i
  obtain ⟨E, _, e⟩ := h i
  exact ⟨E, trivial, e⟩

/-- A constant sheaf with finite set value is finite locally constant. -/
instance IsFiniteLocallyConstant.ofConstant (E : Type w) [Finite E]
    [J.WEqualsLocallyBijective (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)] :
    IsFiniteLocallyConstant ((constantSheaf J (Type w)).obj E) := by
  exact finite_constant_models (J := J) Finite E inferInstance

end FiniteLocallyConstantTypes

section FiniteLocallyConstantGroups

variable [HasWeakSheafify J GrpCat.{w}]
variable [∀ U : C, HasWeakSheafify (J.over U) GrpCat.{w}]

/-- A group-valued sheaf is finite locally constant when its local constant models have
finite group values. -/
abbrev IsFiniteLocallyConstantGrp (F : Sheaf J GrpCat.{w}) : Prop :=
  IsLocallyConstantWith (J := J) (fun A : GrpCat.{w} ↦ Finite A) F

namespace IsFiniteLocallyConstantGrp

/-- The finite constant group charts supplied by a finite locally constant group-valued sheaf. -/
theorem existsFiniteConstantCover (F : Sheaf J GrpCat.{w}) [IsFiniteLocallyConstantGrp F]
    (U : C) :
    ∃ (I : Type (max u v)) (X : I → Over U), (J.over U).CoversTop X ∧
      ∀ i : I, ∃ A : GrpCat.{w}, Finite A ∧
        Nonempty (F.over (X i).left ≅ (constantSheaf (J.over (X i).left) GrpCat.{w}).obj A) := by
  exact IsLocallyConstantWith.existsConstantCover (F := F) U

end IsFiniteLocallyConstantGrp

/-- The object property of finite locally constant group-valued sheaves. -/
abbrev finiteLocallyConstantGrp (J : GrothendieckTopology C) [HasWeakSheafify J GrpCat.{w}]
    [∀ U : C, HasWeakSheafify (J.over U) GrpCat.{w}] : ObjectProperty (Sheaf J GrpCat.{w}) :=
  fun F ↦ IsFiniteLocallyConstantGrp F

/-- A finite locally constant sheaf of groups is locally constant. -/
instance IsFiniteLocallyConstantGrp.toIsLocallyConstant
    (F : Sheaf J GrpCat.{w}) [IsFiniteLocallyConstantGrp F] :
    IsLocallyConstant F := by
  constructor
  intro U
  obtain ⟨I, X, hX, h⟩ :=
    IsLocallyConstantWith.existsConstantCover (P := (fun A : GrpCat.{w} ↦ Finite A)) (F := F) U
  refine ⟨I, X, hX, ?_⟩
  intro i
  obtain ⟨E, _, e⟩ := h i
  exact ⟨E, trivial, e⟩

/-- A constant sheaf with finite group value is finite locally constant. -/
instance IsFiniteLocallyConstantGrp.ofConstant (A : GrpCat.{w}) [Finite A]
    [J.WEqualsLocallyBijective GrpCat.{w}]
    [∀ U : C, (J.over U).WEqualsLocallyBijective GrpCat.{w}] :
    IsFiniteLocallyConstantGrp ((constantSheaf J GrpCat.{w}).obj A) := by
  exact finite_constant_models (J := J) (fun A : GrpCat.{w} ↦ Finite A) A inferInstance

end FiniteLocallyConstantGroups

section FiniteLocallyConstantAddCommGroups

variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]

/-- A sheaf of abelian groups is finite locally constant when its local constant models have
finite abelian-group values. -/
abbrev IsFiniteLocallyConstantAddCommGrp (F : Sheaf J AddCommGrpCat.{w}) : Prop :=
  IsLocallyConstantWith (J := J) (fun A : AddCommGrpCat.{w} ↦ Finite A) F

namespace IsFiniteLocallyConstantAddCommGrp

/-- The finite constant abelian-group charts supplied by a finite locally constant sheaf. -/
theorem existsFiniteConstantCover
    (F : Sheaf J AddCommGrpCat.{w}) [IsFiniteLocallyConstantAddCommGrp F] (U : C) :
    ∃ (I : Type (max u v)) (X : I → Over U), (J.over U).CoversTop X ∧
      ∀ i : I, ∃ A : AddCommGrpCat.{w}, Finite A ∧
        Nonempty (F.over (X i).left ≅
          (constantSheaf (J.over (X i).left) AddCommGrpCat.{w}).obj A) := by
  exact IsLocallyConstantWith.existsConstantCover (F := F) U

end IsFiniteLocallyConstantAddCommGrp

/-- The object property of finite locally constant abelian-group-valued sheaves. -/
abbrev finiteLocallyConstantAddCommGrp (J : GrothendieckTopology C)
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}] :
    ObjectProperty (Sheaf J AddCommGrpCat.{w}) :=
  fun F ↦ IsFiniteLocallyConstantAddCommGrp F

/-- A finite locally constant sheaf of abelian groups is locally constant. -/
instance IsFiniteLocallyConstantAddCommGrp.toIsLocallyConstant
    (F : Sheaf J AddCommGrpCat.{w}) [IsFiniteLocallyConstantAddCommGrp F] :
    IsLocallyConstant F := by
  constructor
  intro U
  obtain ⟨I, X, hX, h⟩ :=
    IsLocallyConstantWith.existsConstantCover (P := (fun A : AddCommGrpCat.{w} ↦ Finite A)) (F := F) U
  refine ⟨I, X, hX, ?_⟩
  intro i
  obtain ⟨E, _, e⟩ := h i
  exact ⟨E, trivial, e⟩

/-- A constant sheaf with finite abelian-group value is finite locally constant. -/
instance IsFiniteLocallyConstantAddCommGrp.ofConstant
    (A : AddCommGrpCat.{w}) [Finite A]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}] :
    IsFiniteLocallyConstantAddCommGrp ((constantSheaf J AddCommGrpCat.{w}).obj A) := by
  exact finite_constant_models (J := J) (fun A : AddCommGrpCat.{w} ↦ Finite A) A inferInstance

end FiniteLocallyConstantAddCommGroups

section FiniteTypeLocallyConstantModules

variable {Λ : Type w} [Ring Λ]
variable [HasWeakSheafify J (ModuleCat.{z} Λ)]
variable [∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{z} Λ)]

/-- A module-valued sheaf is locally constant of finite type when its local constant models are
finite `Λ`-modules. -/
abbrev IsFiniteTypeLocallyConstantModule (F : Sheaf J (ModuleCat.{z} Λ)) : Prop :=
  IsLocallyConstantWith (J := J) (fun M : ModuleCat.{z} Λ ↦ Module.Finite Λ M) F

namespace IsFiniteTypeLocallyConstantModule

/-- The finite-type constant module charts supplied by a locally constant sheaf of finite type. -/
theorem existsFiniteConstantCover
    (F : Sheaf J (ModuleCat.{z} Λ)) [IsFiniteTypeLocallyConstantModule F] (U : C) :
    ∃ (I : Type (max u v)) (X : I → Over U), (J.over U).CoversTop X ∧
      ∀ i : I, ∃ M : ModuleCat.{z} Λ, Module.Finite Λ M ∧
        Nonempty (F.over (X i).left ≅
          (constantSheaf (J.over (X i).left) (ModuleCat.{z} Λ)).obj M) := by
  exact IsLocallyConstantWith.existsConstantCover (F := F) U

end IsFiniteTypeLocallyConstantModule

/-- The object property of locally constant sheaves of finite `Λ`-modules. -/
abbrev finiteTypeLocallyConstantModule (J : GrothendieckTopology C) (Λ : Type w) [Ring Λ]
    [HasWeakSheafify J (ModuleCat.{z} Λ)]
    [∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{z} Λ)] :
    ObjectProperty (Sheaf J (ModuleCat.{z} Λ)) :=
  fun F ↦ IsFiniteTypeLocallyConstantModule F

/-- A locally constant sheaf of finite-type modules is locally constant. -/
instance IsFiniteTypeLocallyConstantModule.toIsLocallyConstant
    (F : Sheaf J (ModuleCat.{z} Λ)) [IsFiniteTypeLocallyConstantModule F] :
    IsLocallyConstant F := by
  constructor
  intro U
  obtain ⟨I, X, hX, h⟩ :=
    IsLocallyConstantWith.existsConstantCover (P := (fun M : ModuleCat.{z} Λ ↦ Module.Finite Λ M)) (F := F) U
  refine ⟨I, X, hX, ?_⟩
  intro i
  obtain ⟨E, _, e⟩ := h i
  exact ⟨E, trivial, e⟩

/-- A constant sheaf with finite `Λ`-module value is locally constant of finite type. -/
instance IsFiniteTypeLocallyConstantModule.ofConstant
    (M : ModuleCat.{z} Λ) [Module.Finite Λ M]
    [J.WEqualsLocallyBijective (ModuleCat.{z} Λ)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (ModuleCat.{z} Λ)] :
    IsFiniteTypeLocallyConstantModule ((constantSheaf J (ModuleCat.{z} Λ)).obj M) := by
  exact finite_constant_models (J := J) (fun M : ModuleCat.{z} Λ ↦ Module.Finite Λ M) M inferInstance

end FiniteTypeLocallyConstantModules

end Sheaf

end CategoryTheory
