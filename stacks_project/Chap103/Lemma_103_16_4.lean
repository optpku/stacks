module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.WeakSerre

/-!
# Lemma 103.16.4

On an algebraic stack, quasi-coherent modules on the lisse-étale site form a
weak Serre subcategory of all lisse-étale modules, and likewise on the
flat-fppf site.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open AlgebraicGeometry.AlgebraicStack
open CategoryTheory.ObjectProperty

universe u

/- Lemma 103.16.4 (1): quasi-coherent modules on the lisse-étale site of an
algebraic stack form a weak Serre subcategory of all modules on that site. -/
@[stacks 07B4] #check
  (AlgebraicGeometry.AlgebraicStack.lisseEtaleQCoh.isWeakSerreClass :
    ∀ {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}],
      (AlgebraicGeometry.AlgebraicStack.lisseEtaleQuasiCoherent X).IsWeakSerreClass)

/- Lemma 103.16.4 (2): quasi-coherent modules on the flat-fppf site of an
algebraic stack form a weak Serre subcategory of all modules on that site. -/
@[stacks 07B4] #check
  (AlgebraicGeometry.AlgebraicStack.flatFppfQCoh.isWeakSerreClass :
    ∀ {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}],
      (AlgebraicGeometry.AlgebraicStack.flatFppfQuasiCoherent X).IsWeakSerreClass)

/- Native weak Serre closure also supports independent section universes. -/
#check @AlgebraicGeometry.AlgebraicStack.lisseEtaleQCoh.native_isWeakSerreClass
#check @AlgebraicGeometry.AlgebraicStack.flatFppfQCoh.native_isWeakSerreClass
