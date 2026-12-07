module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Complexes.Diagonal

/-!
# Lemma 108.12.1

The relative diagonal of the stack of complexes over `B` is representable,
quasi-affine and of finite presentation.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped Bicategory

universe u

-- The printed affine claim is false: on ℙ¹ over A², [O(-1) → O(1)] via ax²+by² and its O(2)-twist give a nonaffine Isom.
/- Corrected Lemma 108.12.1 (1): the relative diagonal is representable and
its representing morphisms are quasi-affine. -/
@[stacks 0DPW] #check (AlgebraicGeometry.AlgebraicSpace.Complexes.diagonal_representable_quasiAffine :
  ∀ {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)
    [Proper f] [Flat f] [FinitePresentation f],
    AlgebraicGeometry.GroupScheme.Classifying.relativelyRepresentableByAlgebraicSpaces
        (CohStack.Hom.diagonal (AlgebraicGeometry.AlgebraicSpace.Complexes.toBase f)) ∧
      ∀ ⦃U : Over S⦄
        (y : AlgebraicGeometry.GroupScheme.Classifying.slice U ⟶
          CategoryTheory.TwoFibreProduct.apex
            (AlgebraicGeometry.AlgebraicSpace.Complexes.toBase f)
            (AlgebraicGeometry.AlgebraicSpace.Complexes.toBase f))
        (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U),
        AlgebraicGeometry.GroupScheme.Classifying.RepresentsBaseChange
          (CohStack.Hom.diagonal (AlgebraicGeometry.AlgebraicSpace.Complexes.toBase f))
          y Fy fy → AlgebraicSpace.QuasiAffine fy)

/- Lemma 108.12.1 (2): the relative diagonal of the stack of relatively perfect
complexes with vanishing negative fibre self-Ext over `B` is of finite presentation. -/
@[stacks 0DPW] #check (AlgebraicGeometry.AlgebraicSpace.Complexes.instFinitePresentation_diagonal :
  ∀ {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)
    [Proper f] [Flat f] [FinitePresentation f],
    CohStack.Hom.FinitePresentation
      (CohStack.Hom.diagonal (AlgebraicGeometry.AlgebraicSpace.Complexes.toBase f)))
