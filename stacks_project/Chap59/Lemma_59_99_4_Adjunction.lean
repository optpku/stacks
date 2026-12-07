module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Adjunction
import StacksCheckRecall
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u w₁ w₂

open AlgebraicGeometry.Scheme.Etale.SmallToBig

#check etalePiInverseImage
#check etalePiPushforward
#check etalePiAdjunction
#check etalePiDerivedAdjunction_unit_isIso
#check etalePiDerivedAdjunction_affine
@[stacks 0DDI] #check etalePiDerivedAdjunction_affine_unit_isIso
#check etalePiInverseImage_affine_comparison
#check etalePiDerivedAdjunction_affine_comparison_unit

/-- The source lemma at small coefficients uses only the chosen derived-category models. -/
example (S : Scheme.{u})
    [HasDerivedCategory.{w₁} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂}
      (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
    (K : DerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})) :
    IsIso ((etalePiDerivedAdjunction_affine S).unit.app K) :=
  etalePiDerivedAdjunction_affine_unit_isIso S K
