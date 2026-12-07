module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ConstantGroup.Action.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action

/-!
# The action induced by an abstract group action

The action morphism is the natural transformation obtained by gluing the given
automorphisms on the open fibres of locally constant group sections. The module
object laws are detected on scheme-valued points.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.SchemeRealization
open scoped MonoidalCategory MonObj
open CartesianMonoidalCategory

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace AlgebraicGeometry.ConstantGroup.Action

variable {S : Scheme.{u}} {G : GrpCat.{u}} {X : AlgebraicSpace S}

/-- Scheme-valued points detect morphisms in the terminal slice. -/
theorem slice_hom_ext {Y Z : Over (ofOver (Over.mk (𝟙 S)))} (f g : Y ⟶ Z)
    (h : ∀ (T : Over S) (p : carrier (ofOver T) ⟶ Y), p ≫ f = p ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  have hp := congrArg
    (fun k : carrier (ofOver T.unop) ⟶ Z ↦ k.left.app T (𝟙 T.unop))
    (h T.unop (Over.homMk (yonedaEquiv.symm x) (eq_toBase _)))
  change f.left.app T (Y.left.functorOfPoints.map (𝟙 T) x) =
    g.left.app T (Y.left.functorOfPoints.map (𝟙 T) x) at hp
  simpa using hp

/-- The internal unit law follows from the action of the identity group point. -/
theorem morphism_unit (ρ : G →* Aut X) :
    (η[(space (ofOver (Over.mk (𝟙 S))) G).X] ▷ carrier X) ≫ morphism ρ =
      (λ_ (carrier X)).hom := by
  apply slice_hom_ext
  intro T p
  obtain ⟨⟨a, x⟩, rfl⟩ := liftEquiv.surjective p
  simp only [liftEquiv_apply]
  rw [lift_whiskerRight_assoc, lift_leftUnitor_hom]
  have ha : a ≫ η[(space (ofOver (Over.mk (𝟙 S))) G).X] = 1 := by
    rw [Hom.one_def]
    exact congrArg (fun k ↦ k ≫ η[(space (ofOver (Over.mk (𝟙 S))) G).X])
      (toUnit_unique a _)
  rw [ha]
  apply Over.OverMorphism.ext
  exact morphism_one ρ T x

/-- The internal associativity law follows from multiplication of group points. -/
theorem morphism_assoc (ρ : G →* Aut X) :
    (μ[(space (ofOver (Over.mk (𝟙 S))) G).X] ▷ carrier X) ≫ morphism ρ =
      (α_ (space (ofOver (Over.mk (𝟙 S))) G).X
        (space (ofOver (Over.mk (𝟙 S))) G).X (carrier X)).hom ≫
        ((space (ofOver (Over.mk (𝟙 S))) G).X ◁ morphism ρ) ≫ morphism ρ := by
  apply slice_hom_ext
  intro T p
  obtain ⟨⟨ab, x⟩, rfl⟩ := liftEquiv.surjective p
  obtain ⟨⟨a, b⟩, rfl⟩ := liftEquiv.surjective ab
  simp only [liftEquiv_apply, lift_whiskerRight_assoc, lift_lift_associator_hom_assoc,
    lift_whiskerLeft_assoc, ← Hom.mul_def]
  apply Over.OverMorphism.ext
  exact morphism_mul ρ T a b x

/-- The module structure depends on `ρ` and is deliberately not a global instance. -/
@[reducible]
def modObj (ρ : G →* Aut X) :
    ModObj (space (ofOver (Over.mk (𝟙 S))) G).X (carrier X) where
  smul := morphism ρ
  one_smul := morphism_unit ρ
  mul_smul := morphism_assoc ρ

/-- The public constant-group algebraic-space action induced by `ρ`. -/
def inducedAction (ρ : G →* Aut X) :
    GroupAlgebraicSpace.Action (space (ofOver (Over.mk (𝟙 S))) G) where
  X := carrier X
  mod := modObj ρ

/-- The carrier of the induced action is the specified terminal-slice object. -/
@[simp]
theorem inducedAction_X (ρ : G →* Aut X) : (inducedAction ρ).X = carrier X := rfl

/-- The canonical identification with the original algebraic space. -/
def inducedActionIso (ρ : G →* Aut X) : (inducedAction ρ).X.left ≅ X := Iso.refl X

/-- The public action recovers the original automorphism on constant sections,
including points over any morphism to the terminal algebraic space. -/
theorem inducedAction_const (ρ : G →* Aut X) (T : Over S)
    (t : ofOver T ⟶ ofOver (Over.mk (𝟙 S))) (g : G)
    (x : Over.mk t ⟶ (inducedAction ρ).X) :
    (((homMulEquiv G T t).symm (LocallyConstant.const T.left g)) • x).left ≫
        (inducedActionIso ρ).hom =
      x.left ≫ (inducedActionIso ρ).hom ≫ (ρ g).hom := by
  have ht := eq_toBase t
  subst t
  change (lift ((homMulEquiv G T (toBase (ofOver T))).symm
      (LocallyConstant.const T.left g)) x ≫ morphism ρ).left ≫ 𝟙 X =
    x.left ≫ 𝟙 X ≫ (ρ g).hom
  simpa using morphism_const ρ T g x

end AlgebraicGeometry.ConstantGroup.Action
