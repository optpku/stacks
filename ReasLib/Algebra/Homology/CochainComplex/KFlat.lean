module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Relative
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat.ModuleCat
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat cochain complexes

@stack 06XZ

This file exposes the cochain-complex compatibility predicates and specializations of the
shape-general notion in `HomologicalComplex.KFlat`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace CochainComplex

section

variable {R : Type u} [CommRing R]

/-- The universe-polymorphic algebraic form of termwise flatness for a cochain complex of
`R`-modules: each module `K^n` is flat.

`HomologicalComplex.IsTermwiseFlat` is the canonical categorical owner.  This compatibility
predicate also allows the modules and the ring to live in different universes, where mathlib
does not provide the monoidal structure on `ModuleCat`.  In the common universe it agrees with
the canonical owner by `isTermwiseFlat_iff_categorical`. -/
@[stacks 064K "cochain-module compatibility predicate"]
def IsTermwiseFlat (K : CochainComplex (ModuleCat.{v} R) ℤ) : Prop :=
  ∀ n : ℤ, Module.Flat R (K.X n)

/-- In the universe supported by the monoidal structure on `ModuleCat`, the algebraic
degreewise-flat predicate agrees with canonical categorical termwise flatness. -/
@[stacks 064K "cochain-module compatibility bridge"]
theorem isTermwiseFlat_iff_categorical
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    CochainComplex.IsTermwiseFlat K ↔ HomologicalComplex.IsTermwiseFlat K := by
  constructor
  · intro hK n
    letI : PreservesColimits (tensorLeft (K.X n)) :=
      (ihom.adjunction (K.X n)).leftAdjoint_preservesColimits
    letI : PreservesFiniteColimits (tensorLeft (K.X n)) :=
      PreservesColimits.preservesFiniteColimits _
    refine ⟨?_⟩
    exact ⟨(Module.Flat.iff_preservesFiniteLimits_tensorRight (K.X n)).mp (hK n),
      preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (K.X n))⟩
  · intro hK n
    exact (Module.Flat.iff_preservesFiniteLimits_tensorRight (K.X n)).mpr
      (hK n).exact_tensor.1

end

end CochainComplex

namespace CochainComplex

section

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- A cochain complex is K-flat if totalized tensoring with it preserves acyclic cochain
complexes. -/
@[stacks 06XZ "cochain-complex form"]
abbrev IsKFlat (K : CochainComplex C ℤ) : Prop :=
  HomologicalComplex.IsKFlat K

/-- A K-flat cochain complex sends each acyclic input complex to an acyclic tensor
totalization. -/
lemma acyclic_tensorObj_of_isKFlat {K : CochainComplex C ℤ} (hK : K.IsKFlat)
    {M : CochainComplex C ℤ} [HomologicalComplex.HasTensor M K]
    (hM : M.Acyclic) :
    (HomologicalComplex.tensorObj M K).Acyclic := by
  exact hK hM

/-- A cochain complex is K-flat exactly when totalized tensoring with it preserves acyclic
cochain complexes. -/
theorem isKFlat_iff (K : CochainComplex C ℤ) :
    K.IsKFlat ↔
      ∀ ⦃M : CochainComplex C ℤ⦄
        [HomologicalComplex.HasTensor M K], M.Acyclic →
        (HomologicalComplex.tensorObj M K).Acyclic := Iff.rfl

end


end CochainComplex
