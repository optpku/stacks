module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import ReasLib.Algebra.Category.DifferentialGraded.Representable
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DifferentialGraded
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensoring with an Object from its Endomorphism Algebra

This file records the reusable existence theorem for the differential graded functor obtained
by tensoring modules over the endomorphism algebra of a cochain complex with that complex.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits DifferentialGradedCategory
open CochainComplex.HomComplex
open scoped DifferentialGradedCategory

namespace CochainComplex.Endomorphism

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The tensor--Hom universal property for the natural left action of `End(K)` on `K`.

The unit `η M` is a right DG-module map into `Hom(K, F.obj M)`, whose right action is
precomposition. Thus it encodes a balanced pairing with `K`, compatible with differentials.
Every homogeneous balanced pairing factors uniquely through `F.obj M`. The second condition
specifies the action of `F` on all homogeneous maps, not just closed degree-zero maps.

This is a property, not a choice of a tensor functor or of universal maps. -/
def IsTensorFunctor (K : CochainComplex C ℤ)
    (F : DgFunctor ℤ
      (DifferentialGradedModule (endomorphismDGA (R := ℤ) K))
      (CochainComplex C ℤ)) : Prop :=
  ∃ η : ∀ M, M ⟶ representableModule (R := ℤ) K (F.obj M),
    (∀ (M : DifferentialGradedModule (endomorphismDGA (R := ℤ) K))
        (N : CochainComplex C ℤ) (p : ℤ)
        (α : DifferentialGradedModule.GradedHom (endomorphismDGA (R := ℤ) K)
          M (representableModule (R := ℤ) K N) p),
      ∃! g : Cochain (F.obj M) N p,
        ∀ (n : ℤ) (x : M.X n),
          α n x = Cochain.comp ((η M).hom n x) g rfl) ∧
    (∀ (M N : DifferentialGradedModule (endomorphismDGA (R := ℤ) K))
        (p : ℤ) (f : M ⟶[p] N) (n : ℤ) (x : M.X n),
      (η N).hom (n + p) (f n x) =
        Cochain.comp ((η M).hom n x) (F.map f) rfl)

/-- Lemma 22.35.1 (09LV): tensoring with `K` using its natural left `End(K)` action defines
a DG functor, characterized by the tensor--Hom universal property. The regular-module
isomorphism intertwines every homogeneous regular endomorphism with its value on the unit
of `End(K)` (the corresponding natural endomorphism of `K`). This same functor preserves
set-indexed coproducts. -/
@[stacks 09LV]
theorem exists_tensorFunctor (K : CochainComplex C ℤ) [HasColimits C] :
    ∃ F : DgFunctor ℤ
        (DifferentialGradedModule (endomorphismDGA (R := ℤ) K))
        (CochainComplex C ℤ),
      IsTensorFunctor K F ∧
        ∃ e : F.obj (representableModule (R := ℤ) K K) ≅ K,
          (∀ (p : ℤ)
              (a : (representableModule (R := ℤ) K K) ⟶[p]
                (representableModule (R := ℤ) K K)),
            Cochain.comp (Cochain.comp (Cochain.ofHom e.inv) (F.map a) rfl)
                (Cochain.ofHom e.hom) (add_zero (0 + p)) =
              a 0 (DifferentialGradedCategory.id K)) ∧
          ∀ ι : Type w, PreservesColimitsOfShape (Discrete ι) F.mapComp := sorry

end CochainComplex.Endomorphism
