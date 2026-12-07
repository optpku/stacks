module

public import ReasLib.CategoryTheory.Homology.Homotopy.CochainShift
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {A B : CochainComplex C ℤ} (a b : A ⟶ B)

/- Lemma 12.14.9: self-homotopies of a cochain map `a : A ⟶ B` are canonically equivalent to
maps `A ⟶ B⟦-1⟧`. -/
#check (CochainComplex.Homotopy.selfEquivShiftHom a :
  Homotopy a a ≃ (A ⟶ B⟦(-1 : ℤ)⟧))

variable [Nonempty (Homotopy a b)]

/- The principal homogeneous space carries the canonical translation and subtraction. -/
@[stacks 011I]
#check (CochainComplex.Homotopy.canonicalAddTorsor a b :
  AddTorsor (A ⟶ B⟦(-1 : ℤ)⟧) (Homotopy a b))

#check (CochainComplex.Homotopy.vadd_eq (a := a) (b := b))
