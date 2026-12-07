module

public import stacks_project.Chap96.Lemma_96_12_4_LQCoh
public import stacks_project.Chap103.Definition_103_7_1_FlatBaseChange
public import stacks_project.Chap103.Definition_103_9_1_Parasitic
public import stacks_project.Chap103.Lemma_103_14_2_Ringed
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Parasitic
import StacksCheckRecall

/-!
# Parasitic modules via lisse-étale and flat-fppf pullback

On an algebraic stack, parasitic vanishing of an étale module with the flat
base change property is equivalent to vanishing after pullback along the
lisse-étale ringed morphism of Lemma 103.14.2, and parasitic vanishing of an
fppf module is equivalent to vanishing after pullback along the flat-fppf
ringed morphism. The given module is lifted to the canonical coefficient
model on the same geometric sites; no sheafification or Kan-extension data are required from
callers.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack AlgebraicGeometry.GroupoidsOver
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

/- Lemma 103.14.6 (1): parasitic vanishing is equivalent to zero
lisseEtale module pullback, in the canonical coefficient model. -/
@[stacks 07AR] #check (AlgebraicGeometry.AlgebraicStack.isParasitic_iff_lisseEtaleModulePullback_isZero :
  ∀ (X : GroupoidsOver S) [AlgebraicStack X]
    (F : etaleModules X)
    [HasFlatBaseChange F],
    IsParasitic (etaleModulePresheaf F) ↔
      IsZero ((SmallCoefficients.lisseEtaleModulePullback X).obj
        (SheafOfModules.UniverseLift.obj (etaleStructureSheaf X) F)))

/- Lemma 103.14.6 (2): parasitic vanishing is equivalent to zero
flatFppf module pullback, in the canonical coefficient model. -/
@[stacks 07AR] #check (AlgebraicGeometry.AlgebraicStack.isParasitic_iff_flatFppfModulePullback_isZero :
  ∀ (X : GroupoidsOver S) [AlgebraicStack X]
    (F : SheafOfModules.{u} (structureSheaf X)),
    IsParasitic F.val ↔
      IsZero ((SmallCoefficients.flatFppfModulePullback X).obj
        (SheafOfModules.UniverseLift.obj (structureSheaf X) F)))

#check (AlgebraicGeometry.AlgebraicStack.lisseEtaleModulePullback_isZero_of_isParasitic :
  ∀ (X : GroupoidsOver S) [AlgebraicStack X]
    (F : etaleModules X)
    [HasFlatBaseChange F],
    IsParasitic (etaleModulePresheaf F) →
      IsZero ((SmallCoefficients.lisseEtaleModulePullback X).obj
        (SheafOfModules.UniverseLift.obj (etaleStructureSheaf X) F)))

#check (AlgebraicGeometry.AlgebraicStack.isParasitic_of_lisseEtaleModulePullback_isZero :
  ∀ (X : GroupoidsOver S) [AlgebraicStack X]
    (F : etaleModules X)
    [HasFlatBaseChange F],
    IsZero ((SmallCoefficients.lisseEtaleModulePullback X).obj
        (SheafOfModules.UniverseLift.obj (etaleStructureSheaf X) F)) →
      IsParasitic (etaleModulePresheaf F))

#check (AlgebraicGeometry.AlgebraicStack.flatFppfModulePullback_isZero_of_isParasitic :
  ∀ (X : GroupoidsOver S) [AlgebraicStack X]
    (F : SheafOfModules.{u} (structureSheaf X)),
    IsParasitic F.val →
      IsZero ((SmallCoefficients.flatFppfModulePullback X).obj
        (SheafOfModules.UniverseLift.obj (structureSheaf X) F)))

#check (AlgebraicGeometry.AlgebraicStack.isParasitic_of_flatFppfModulePullback_isZero :
  ∀ (X : GroupoidsOver S) [AlgebraicStack X]
    (F : SheafOfModules.{u} (structureSheaf X)),
    IsZero ((SmallCoefficients.flatFppfModulePullback X).obj
        (SheafOfModules.UniverseLift.obj (structureSheaf X) F)) →
      IsParasitic F.val)

end AlgebraicGeometry.AlgebraicStack
