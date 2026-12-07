module

public import ReasLib.CategoryTheory.Discrete.Basic
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Basic
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite nonempty limits and colimits

This leaf owns the universe-stable existence classes and their basic shape projections.
Explicit product constructions live in `FiniteNonempty.Products`; construction criteria are
separated into `FiniteNonempty.Criteria`.
-/

@[expose] public section

universe w v' u' v u

namespace CategoryTheory.Limits

open CategoryTheory

variable (C : Type u) [Category.{v} C]

/-- A category has finite nonempty limits if it has limits of every finite nonempty diagram. -/
@[stacks 04AU "finite nonempty limits"]
class HasFiniteNonemptyLimits : Prop where
  /-- A finite nonempty shape admits limits in the ambient category. -/
  out (J : Type) [SmallCategory J] [FinCategory J] [Nonempty J] :
    HasLimitsOfShape J C

namespace HasFiniteNonemptyLimits

/-- A category with finite nonempty limits has limits of each finite nonempty shape. -/
instance (priority := 95) hasLimitsOfShape
    [HasFiniteNonemptyLimits C] (J : Type w) [SmallCategory J] [FinCategory J] [Nonempty J] :
    HasLimitsOfShape J C := by
  letI : Nonempty (FinCategory.AsType J) :=
    Nonempty.map (FinCategory.equivAsType J).inverse.obj (inferInstance : Nonempty J)
  letI := HasFiniteNonemptyLimits.out (C := C) (FinCategory.AsType J)
  exact hasLimitsOfShape_of_equivalence (FinCategory.equivAsType J)

/-- If `C` has limits of a fixed size, then it has finite nonempty limits. -/
theorem ofLimitsOfSize [HasLimitsOfSize.{v', u'} C] :
    HasFiniteNonemptyLimits C := by
  letI := hasFiniteLimits_of_hasLimitsOfSize C
  exact ⟨fun J _ _ _ => HasFiniteLimits.out J⟩

/-- Construct finite nonempty limits by supplying them in any one universe. -/
theorem ofSize
    (h : ∀ (J : Type w) [SmallCategory J] [FinCategory J] [Nonempty J],
      HasLimitsOfShape J C) :
    HasFiniteNonemptyLimits C := by
  refine ⟨fun J _ _ _ => ?_⟩
  letI : Category.{0} (ULift.{w} J) := uliftCategory J
  letI : Nonempty (ULiftHom.{w} (ULift.{w} J)) :=
    Nonempty.map (ULiftHomULiftCategory.objEquiv (C := J)).toFun
      (inferInstance : Nonempty J)
  letI := h (ULiftHom.{w} (ULift.{w} J))
  exact hasLimitsOfShape_of_equivalence (ULiftHomULiftCategory.equiv J).symm

/-- A category has finite nonempty limits if and only if it has limits of every finite nonempty
shape in any fixed universe. -/
theorem iff_hasLimitsOfShape :
    HasFiniteNonemptyLimits C ↔
      ∀ (J : Type w) [SmallCategory J] [FinCategory J] [Nonempty J],
        HasLimitsOfShape J C := by
  constructor
  · intro h J _ _ _
    letI := h
    infer_instance
  · exact ofSize C

/-- Finite limits are in particular finite nonempty limits. -/
instance ofHasFiniteLimits [HasFiniteLimits C] :
    HasFiniteNonemptyLimits C := by
  exact ⟨fun J _ _ _ => HasFiniteLimits.out J⟩

/-- Finite nonempty limits include finite connected limits. -/
instance (priority := 90) hasFiniteConnectedLimits [HasFiniteNonemptyLimits C] :
    HasFiniteConnectedLimits C := by
  exact ⟨fun J _ _ _ => HasFiniteNonemptyLimits.out J⟩

end HasFiniteNonemptyLimits

/-- A category has finite nonempty colimits if it has colimits of every finite nonempty diagram. -/
@[stacks 04AW "finite nonempty colimits"]
class HasFiniteNonemptyColimits : Prop where
  /-- A finite nonempty shape admits colimits in the ambient category. -/
  out (J : Type) [SmallCategory J] [FinCategory J] [Nonempty J] :
    HasColimitsOfShape J C

namespace HasFiniteNonemptyColimits

/-- A category with finite nonempty colimits has colimits of each finite nonempty shape. -/
instance (priority := 95) hasColimitsOfShape
    [HasFiniteNonemptyColimits C] (J : Type w) [SmallCategory J] [FinCategory J] [Nonempty J] :
    HasColimitsOfShape J C := by
  letI : Nonempty (FinCategory.AsType J) :=
    Nonempty.map (FinCategory.equivAsType J).inverse.obj (inferInstance : Nonempty J)
  letI := HasFiniteNonemptyColimits.out (C := C) (FinCategory.AsType J)
  exact hasColimitsOfShape_of_equivalence (FinCategory.equivAsType J)

/-- If `C` has colimits of a fixed size, then it has finite nonempty colimits. -/
theorem ofColimitsOfSize [HasColimitsOfSize.{v', u'} C] :
    HasFiniteNonemptyColimits C := by
  letI := hasFiniteColimits_of_hasColimitsOfSize C
  exact ⟨fun J _ _ _ => HasFiniteColimits.out J⟩

/-- Construct finite nonempty colimits by supplying them in any one universe. -/
theorem ofSize
    (h : ∀ (J : Type w) [SmallCategory J] [FinCategory J] [Nonempty J],
      HasColimitsOfShape J C) :
    HasFiniteNonemptyColimits C := by
  refine ⟨fun J _ _ _ => ?_⟩
  letI : Category.{0} (ULift.{w} J) := uliftCategory J
  letI : Nonempty (ULiftHom.{w} (ULift.{w} J)) :=
    Nonempty.map (ULiftHomULiftCategory.objEquiv (C := J)).toFun
      (inferInstance : Nonempty J)
  letI := h (ULiftHom.{w} (ULift.{w} J))
  exact hasColimitsOfShape_of_equivalence (ULiftHomULiftCategory.equiv J).symm

/-- A category has finite nonempty colimits if and only if it has colimits of every finite
nonempty shape in any fixed universe. -/
theorem iff_hasColimitsOfShape :
    HasFiniteNonemptyColimits C ↔
      ∀ (J : Type w) [SmallCategory J] [FinCategory J] [Nonempty J],
        HasColimitsOfShape J C := by
  constructor
  · intro h J _ _ _
    letI := h
    infer_instance
  · exact ofSize C

/-- Finite colimits are in particular finite nonempty colimits. -/
instance ofHasFiniteColimits [HasFiniteColimits C] :
    HasFiniteNonemptyColimits C := by
  exact ⟨fun J _ _ _ => HasFiniteColimits.out J⟩

/-- Finite nonempty colimits include finite connected colimits. -/
instance (priority := 90) hasFiniteConnectedColimits [HasFiniteNonemptyColimits C] :
    HasFiniteConnectedColimits C := by
  exact ⟨fun J _ _ _ => HasFiniteNonemptyColimits.out J⟩

/-- Finite nonempty colimits in `C` are finite nonempty limits in `Cᵒᵖ`. -/
theorem iff_limits_op :
    HasFiniteNonemptyColimits C ↔ HasFiniteNonemptyLimits Cᵒᵖ := by
  constructor
  · intro h
    letI := h
    refine ⟨fun J _ _ _ => ?_⟩
    letI := HasFiniteNonemptyColimits.out (C := C) Jᵒᵖ
    exact hasLimitsOfShape_op_of_hasColimitsOfShape
  · intro h
    letI := h
    refine ⟨fun J _ _ _ => ?_⟩
    letI := HasFiniteNonemptyLimits.out (C := Cᵒᵖ) Jᵒᵖ
    exact hasColimitsOfShape_of_hasLimitsOfShape_op

/-- Finite nonempty colimits in `C` give finite nonempty limits in `Cᵒᵖ`. -/
theorem op [HasFiniteNonemptyColimits C] : HasFiniteNonemptyLimits Cᵒᵖ := by
  exact (iff_limits_op C).mp inferInstance

/-- Finite nonempty colimits in `Cᵒᵖ` give finite nonempty limits in `C`. -/
theorem unop [HasFiniteNonemptyColimits Cᵒᵖ] : HasFiniteNonemptyLimits C := by
  refine ⟨fun J _ _ _ => ?_⟩
  letI := HasFiniteNonemptyColimits.out (C := Cᵒᵖ) Jᵒᵖ
  exact hasLimitsOfShape_of_hasColimitsOfShape_op

end HasFiniteNonemptyColimits

namespace HasFiniteNonemptyLimits

/-- Finite nonempty limits in `C` are finite nonempty colimits in `Cᵒᵖ`. -/
theorem iff_colimits_op :
    HasFiniteNonemptyLimits C ↔ HasFiniteNonemptyColimits Cᵒᵖ := by
  constructor
  · intro h
    letI := h
    refine ⟨fun J _ _ _ => ?_⟩
    letI := HasFiniteNonemptyLimits.out (C := C) Jᵒᵖ
    exact hasColimitsOfShape_op_of_hasLimitsOfShape
  · intro h
    letI := h
    refine ⟨fun J _ _ _ => ?_⟩
    letI := HasFiniteNonemptyColimits.out (C := Cᵒᵖ) Jᵒᵖ
    exact hasLimitsOfShape_of_hasColimitsOfShape_op

/-- Finite nonempty limits in `C` give finite nonempty colimits in `Cᵒᵖ`. -/
theorem op [HasFiniteNonemptyLimits C] : HasFiniteNonemptyColimits Cᵒᵖ := by
  exact (iff_colimits_op C).mp inferInstance

/-- Finite nonempty limits in `Cᵒᵖ` give finite nonempty colimits in `C`. -/
theorem unop [HasFiniteNonemptyLimits Cᵒᵖ] : HasFiniteNonemptyColimits C := by
  refine ⟨fun J _ _ _ => ?_⟩
  letI := HasFiniteNonemptyLimits.out (C := Cᵒᵖ) Jᵒᵖ
  exact hasColimitsOfShape_of_hasLimitsOfShape_op

end HasFiniteNonemptyLimits

end CategoryTheory.Limits


