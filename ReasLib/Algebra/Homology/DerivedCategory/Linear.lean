module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Tactic.CrossRefAttribute

/-!
# Linear homology in derived categories

The canonical homology functors of an `R`-linear abelian category are
`R`-linear.  The scalar-multiplication triangle API records the reusable
long-exact-sequence consequence needed by localization arguments.
@stack 0H84
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

noncomputable section

universe t w v u

namespace CategoryTheory.DerivedCategory

variable {R : Type t} [Ring R]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [CategoryTheory.Linear R C] [HasDerivedCategory.{w} C]

/-- The homology map of a scalar multiple is the scalar multiple of the homology map.
This is the cycle/coboundary universal characterization, before localization. -/
theorem complex_homologyMap_smul
    {K L : CochainComplex C ℤ} (r : R) (φ : K ⟶ L) (i : ℤ) :
    HomologicalComplex.homologyMap (r • φ) i =
      r • HomologicalComplex.homologyMap φ i := by
  apply (cancel_epi (K.homologyπ i)).mp
  rw [HomologicalComplex.homologyπ_naturality, Linear.comp_smul,
    HomologicalComplex.homologyπ_naturality, ← Linear.smul_comp]
  congr 1
  apply (cancel_mono (L.iCycles i)).mp
  simp only [HomologicalComplex.cyclesMap_i, Linear.smul_comp,
    HomologicalComplex.smul_f_apply, Linear.comp_smul]

/-- Homology of derived objects is linear over every scalar ring acting linearly
on the underlying abelian category. -/
@[stacks 0H84 "derived homology functor is linear"]
instance homologyFunctor_linear (i : ℤ) :
    Functor.Linear R (DerivedCategory.homologyFunctor C i) := by
  letI : Functor.Linear R (HomologicalComplex.homologyFunctor C (.up ℤ) i) :=
    ⟨fun φ r => complex_homologyMap_smul r φ i⟩
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C (.up ℤ))
      (HomologicalComplex.homologyFunctor C (.up ℤ) i)
      (DerivedCategory.homologyFunctor C i) :=
    ⟨DerivedCategory.homologyFunctorFactors C i⟩
  exact (Localization.functor_linear_iff DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ)) R
    (HomologicalComplex.homologyFunctor C (.up ℤ) i)
    (DerivedCategory.homologyFunctor C i)).mp inferInstance

namespace SmulTriangle

/-- In a triangle whose first map is multiplication by `r`, a lower bound on
the cone makes multiplication by `r` monic on homology below the next degree. -/
@[stacks 0H84 "homology monomorphism from a scalar-multiplication cone"]
theorem mono_homologyMap_of_cone_isGE
    {M X : DerivedCategory C} {r : R} {g : M ⟶ X}
    {δ : X ⟶ M⟦(1 : ℤ)⟧} {n i : ℤ}
    (hT : Triangle.mk (r • 𝟙 M) g δ ∈ distTriang (DerivedCategory C))
    (hX : X.IsGE (n - 1)) (hi : i < n) :
    Mono ((DerivedCategory.homologyFunctor C i).map (r • 𝟙 M)) := sorry

end SmulTriangle

end CategoryTheory.DerivedCategory
