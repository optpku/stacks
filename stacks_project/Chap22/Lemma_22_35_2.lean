module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Triangulated
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory
open SheafOfModules.RingedSite.TensorWithObject

attribute [local instance] additiveSheafification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}}
variable (K : Complex (J := J) (O := O))

/- Lemma 22.35.2 (09LW): the concrete DG tensor functor associated to `K` induces a
triangulated functor to the standard homotopy category of complexes of module sheaves. -/
@[stacks 09LW] #check
  (homotopyFunctor_isTriangulated K :
    (homotopyFunctor K).IsTriangulatedWith (homotopyFunctor_commShift K))

#check @homotopyFunctor
#check @homotopyCommShiftIso
