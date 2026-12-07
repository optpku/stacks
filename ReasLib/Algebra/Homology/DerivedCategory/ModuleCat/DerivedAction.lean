module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# The regular module action on derived categories

This leaf owns the cochain-level regular-module action and its comparison with the derived tensor
model.

@stack 064M
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalCategory
open ComplexShape

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedAction

variable {A : Type u} [CommRing A]

/- The regular-module action is built on the ordinary tensor-complex model.  Keeping this
construction here means that derived users need no chapter-local monoidal structure on the
derived category itself. -/

/-- The degree-zero cochain complex attached to a module. -/
@[stacks 064M "degree-zero cochain complex for the regular action"]
abbrev singleComplex (M : ModuleCat A) : CochainComplex (ModuleCat A) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat A) (0 : ℤ)).obj M

/-- The ordinary chain map evaluating `A[0] ⊗ M` by module multiplication.
This is mathlib's canonical left unitor; the regular single complex is definitionally
`HomologicalComplex.tensorUnit (ModuleCat A) (up ℤ)`. -/
@[stacks 064M "ordinary tensor action on a complex"]
noncomputable def actionMap (M : CochainComplex (ModuleCat A) ℤ) :
    HomologicalComplex.tensorObj (singleComplex (ModuleCat.of A A)) M ⟶ M :=
  (HomologicalComplex.leftUnitor M).hom

/-- The degreewise component of the canonical left unitor. -/
@[stacks 064M "regular-module tensor action component"]
noncomputable def actionComponent
    (M : CochainComplex (ModuleCat A) ℤ) (i : ℤ) :
    (HomologicalComplex.tensorObj (singleComplex (ModuleCat.of A A)) M).X i ⟶ M.X i :=
  (actionMap M).f i

/-- The regular-module action components commute with the cochain differential. -/
@[stacks 064M "regular-module tensor action differential compatibility"]
theorem actionComponent_comm
    (M : CochainComplex (ModuleCat A) ℤ) (i j : ℤ) (hij : (up ℤ).Rel i j) :
    actionComponent M i ≫ M.d i j =
      (HomologicalComplex.tensorObj (singleComplex (ModuleCat.of A A)) M).d i j ≫
        actionComponent M j :=
  (actionMap M).comm i j

/-- The degree-`i` component of `actionMap` is `actionComponent`. -/
@[simp, stacks 064M "regular-module tensor action component formula"]
theorem actionMap_f (M : CochainComplex (ModuleCat A) ℤ) (i : ℤ) :
    (actionMap M).f i = actionComponent M i := rfl

namespace Complex

/-- The derived action of the regular module on a complex representative. -/
@[stacks 064M "derived tensor action on a complex representative"]
noncomputable def derivedAction (M : CochainComplex (ModuleCat A) ℤ) :
    DerivedTensor.Bifunctor.obj (ModuleCat.single0 (ModuleCat.of A A))
        (DerivedCategory.Q.obj M) ⟶ DerivedCategory.Q.obj M :=
  DerivedTensor.Bifunctor.counitAppOfQ (singleComplex (ModuleCat.of A A)) M ≫
    DerivedCategory.Q.map (actionMap M)

/-- The actual map from the two cell replacements to the original complex. -/
noncomputable def modelAction (M : CochainComplex (ModuleCat A) ℤ) :
    HomologicalComplex.tensorObj
      (ModuleCat.CellReplacement.replacement (singleComplex (ModuleCat.of A A)))
      (ModuleCat.CellReplacement.replacement M) ⟶ M :=
  HomologicalComplex.tensorHom
    (ModuleCat.CellReplacement.augmentation (singleComplex (ModuleCat.of A A)))
    (ModuleCat.CellReplacement.augmentation M) ≫ actionMap M

/-- The regular single complex is K-flat. Tensor the left augmentation against the K-flat
replacement of `M`, then use the ordinary left unitor and the augmentation of `M`. -/
theorem modelAction_quasiIso (M : CochainComplex (ModuleCat A) ℤ) :
    HomologicalComplex.quasiIso (ModuleCat A) (up ℤ) (modelAction M) := sorry

/-- The cell tensor model computes regular action. Its reverse arrow is the literal reverse
localization edge of `modelAction M`. -/
noncomputable def modelActionIso (M : CochainComplex (ModuleCat A) ℤ) :
    DerivedTensor.Bifunctor.obj (ModuleCat.single0 (ModuleCat.of A A))
        (DerivedCategory.Q.obj M) ≅ DerivedCategory.Q.obj M :=
  (ModuleCat.DerivedTensorConstruction.canonicalIso A).app
      (DerivedCategory.Q.obj (singleComplex (ModuleCat.of A A)), DerivedCategory.Q.obj M) ≪≫
    (ModuleCat.DerivedTensorConstruction.fac A).app
      (singleComplex (ModuleCat.of A A), M) ≪≫
    Localization.Construction.wIso
      (W := HomologicalComplex.quasiIso (ModuleCat A) (up ℤ))
      (modelAction M) (modelAction_quasiIso M)

/-- The original counit action is the forward cell-model comparison. -/
theorem derivedAction_eq_modelActionIso_hom (M : CochainComplex (ModuleCat A) ℤ) :
    derivedAction M = (modelActionIso M).hom := sorry

/-- The regular-module derived action on a complex representative is invertible. -/
@[stacks 064M "regular-module derived action isomorphism instance"]
noncomputable instance derivedAction_isIso
    (M : CochainComplex (ModuleCat A) ℤ) : IsIso (derivedAction M) := by
  rw [derivedAction_eq_modelActionIso_hom]
  infer_instance

/-- The regular-module derived action, with the reverse cell-model arrow specified explicitly. -/
@[stacks 064M "derived tensor unit isomorphism on a complex representative"]
noncomputable def derivedActionIso (M : CochainComplex (ModuleCat A) ℤ) :
    DerivedTensor.Bifunctor.obj (ModuleCat.single0 (ModuleCat.of A A))
        (DerivedCategory.Q.obj M) ≅ DerivedCategory.Q.obj M where
  hom := derivedAction M
  inv := (modelActionIso M).inv
  hom_inv_id := by rw [derivedAction_eq_modelActionIso_hom]; exact (modelActionIso M).hom_inv_id
  inv_hom_id := by rw [derivedAction_eq_modelActionIso_hom]; exact (modelActionIso M).inv_hom_id

end Complex

/-- The regular-module derived action on the underlying complex of a standard derived object.
The object is read directly from the localization, without choosing a preimage of `Q`. -/
@[stacks 064M "regular-module action on a derived object"]
noncomputable def objectAction (K : DerivedCategory (ModuleCat A)) :
    DerivedTensor.Bifunctor.obj (ModuleCat.single0 (ModuleCat.of A A)) K ⟶ K :=
  Complex.derivedAction K.as.obj

/-- The regular-module derived action on an arbitrary derived object is invertible. -/
@[stacks 064M "regular-module action isomorphism instance"]
noncomputable instance objectAction_isIso (K : DerivedCategory (ModuleCat A)) :
    IsIso (objectAction K) := by
  exact Complex.derivedAction_isIso K.as.obj

/-- The regular-module action on an arbitrary derived object as an isomorphism. -/
@[stacks 064M "regular-module derived action isomorphism"]
noncomputable def objectActionIso (K : DerivedCategory (ModuleCat A)) :
    DerivedTensor.Bifunctor.obj (ModuleCat.single0 (ModuleCat.of A A)) K ≅ K :=
  Complex.derivedActionIso K.as.obj

/-- The fixed-right derived tensor of the regular degree-zero module with `K` is canonically
isomorphic to `K`. -/
@[stacks 064M "fixed-right regular-module derived action"]
noncomputable def fixedRightActionIso (K : DerivedCategory (ModuleCat A)) :
    DerivedTensor.Right.obj (ModuleCat.single0 (ModuleCat.of A A)) K ≅ K :=
  DerivedTensor.Bifunctor.Right.isoApp K (ModuleCat.single0 (ModuleCat.of A A)) ≪≫
    objectActionIso K

/-- The derived action of the regular module on a degree-zero module. -/
@[stacks 064M "degree-zero derived tensor action"]
noncomputable def derivedAction (M : ModuleCat A) :
    DerivedTensor.Bifunctor.obj (ModuleCat.single0 (ModuleCat.of A A)) (ModuleCat.single0 M) ⟶
      ModuleCat.single0 M :=
  Complex.derivedAction (singleComplex M)

/-- The degree-zero regular-module derived action is invertible. -/
@[stacks 064M "degree-zero regular-module derived action isomorphism instance"]
noncomputable instance derivedAction_isIso (M : ModuleCat A) :
    IsIso (derivedAction M) := by
  exact Complex.derivedAction_isIso (singleComplex M)

/-- The degree-zero regular-module action as an isomorphism. -/
@[stacks 064M "degree-zero derived tensor unit isomorphism"]
noncomputable def derivedActionIso (M : ModuleCat A) :
    DerivedTensor.Bifunctor.obj (ModuleCat.single0 (ModuleCat.of A A))
        (ModuleCat.single0 M) ≅ ModuleCat.single0 M :=
  Complex.derivedActionIso (singleComplex M)

end CategoryTheory.ModuleCat.DerivedAction
