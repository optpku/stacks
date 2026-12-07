module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.AddCommGrp
import StacksCheckRecall

/-!
# Lemma 15.87.1

@stack 07KW
-/

@[expose] public section

/-
Lemma 15.87.1 (Stacks 07KW): for a sequential inverse system of abelian groups, the derived
inverse limit has cohomology only in degrees `0` and `1`; in degree zero the system is represented
by the explicit two-term Milnor complex; Mittag-Leffler systems are right acyclic; and every
complex admits a termwise right-acyclic replacement whose ordinary inverse-limit complex computes
the total right-derived functor.

The reusable owners are kept separate by mathematical role:
`DerivedLimit.RightDerived.isZero_of_one_lt`,
`DerivedLimit.Vanishes.inDegree_two`,
`DerivedLimit.Milnor.singleIso`,
`SequentialInverseSystem.IsMittagLeffler.Limit.rightAcyclic`, and
`DerivedLimit.RightAcyclic.hasMonoEmbedding`.
The termwise replacement and computation clauses are the generic
`Functor.RightAcyclic.Unbounded.Termwise` API, specialized by the degree-two vanishing bound.
-/

@[stacks 07KW "(1), higher derived limits vanish"]
#check @CategoryTheory.DerivedLimit.RightDerived.isZero_of_one_lt

#check @CategoryTheory.DerivedLimit.Vanishes.inDegree_two

@[stacks 07KW "(2), the Milnor complex computes the derived limit"]
#check @CategoryTheory.DerivedLimit.Milnor.singleIso

#check @CategoryTheory.DerivedLimit.Milnor.milnorComparison
#check @CategoryTheory.DerivedLimit.Milnor.milnorComparison_isIso
#check @CategoryTheory.DerivedLimit.Milnor.singleIso_hom
#check @CategoryTheory.DerivedLimit.Milnor.singleIso_nonempty

noncomputable example (A : CategoryTheory.SequentialInverseSystem AddCommGrpCat) :
    DerivedCategory.Q.obj A.milnorCochainComplex ≅
      (CategoryTheory.DerivedLimit.functor AddCommGrpCat).obj
        ((DerivedCategory.singleFunctor
          (CategoryTheory.SequentialInverseSystem AddCommGrpCat) 0).obj A) :=
  CategoryTheory.DerivedLimit.Milnor.singleIso A

example (A : CategoryTheory.SequentialInverseSystem AddCommGrpCat) :
    (CategoryTheory.DerivedLimit.Milnor.singleIso A).hom =
      CategoryTheory.DerivedLimit.Milnor.milnorComparison A :=
  CategoryTheory.DerivedLimit.Milnor.singleIso_hom A

@[stacks 07KW "(3), Mittag-Leffler towers are right acyclic"]
#check @CategoryTheory.SequentialInverseSystem.IsMittagLeffler.Limit.rightAcyclic

#check @CategoryTheory.SequentialInverseSystem.IsMittagLeffler.r1_isZero

#check @CategoryTheory.DerivedLimit.RightAcyclic.hasMonoEmbedding

#check @CategoryTheory.Functor.RightAcyclic.Unbounded.everywhereDefined_of_vanishes

@[stacks 07KW "(4), termwise right-acyclic replacement"]
#check @CategoryTheory.Functor.RightAcyclic.Unbounded.Termwise.existsQuasiIsoTo

@[stacks 07KW "(5), termwise inverse limits compute the derived limit"]
#check @CategoryTheory.Functor.RightAcyclic.Unbounded.Termwise.computesAt
