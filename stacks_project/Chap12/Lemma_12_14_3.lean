module

public import ReasLib.CategoryTheory.Homology.Homotopy.ChainShift
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {A B : ChainComplex C ℤ} (a b : A ⟶ B)

/- Lemma 12.14.3: self-homotopies of a chain map `a : A ⟶ B` are canonically equivalent to
maps `A ⟶ B⟦1⟧`. -/
#check (ChainComplex.Homotopy.selfEquivShiftHom a :
  Homotopy a a ≃ (A ⟶ B⟦(1 : ℤ)⟧))

variable [Nonempty (Homotopy a b)]

/- The principal homogeneous space carries the canonical translation and subtraction. -/
@[stacks 011C]
#check (ChainComplex.Homotopy.canonicalAddTorsor a b :
  AddTorsor (A ⟶ B⟦(1 : ℤ)⟧) (Homotopy a b))

#check (ChainComplex.Homotopy.vadd_eq (a := a) (b := b))
