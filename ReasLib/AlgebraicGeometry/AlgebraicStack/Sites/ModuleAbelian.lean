module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Ringed

/-!
# Abelian categories of modules on algebraic-stack sites

The section universe `z` is independent of the scheme universe `u`.
Cokernels are obtained from mathlib's module sheafification adjunction under
weak sheafification and the locally bijective criterion. Normality and the
abelian structure use strong sheafification. For `z = u + 1` these conditions
are supplied by the usual universe-bounded sheafification instances; no
unconditional smaller-section (`z = u`) model is asserted here.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u z

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

/-- Every monomorphism of lisse-étale modules on an algebraic stack is normal. -/
instance lisseEtaleModules_isNormalMonoCategory (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{z}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{z}] :
    IsNormalMonoCategory (SheafOfModules.{z} (lisseEtaleStructureSheaf X)) := by
  infer_instance

/-- Every epimorphism of lisse-étale modules on an algebraic stack is normal. -/
instance lisseEtaleModules_isNormalEpiCategory (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{z}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{z}] :
    IsNormalEpiCategory (SheafOfModules.{z} (lisseEtaleStructureSheaf X)) := by
  infer_instance

/-- The category of lisse-étale modules on an algebraic stack has cokernels. -/
instance lisseEtaleModules_hasCokernels (X : GroupoidsOver S) [AlgebraicStack X]
    [HasWeakSheafify (lisseEtaleTopology X) AddCommGrpCat.{z}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{z}] :
    HasCokernels (SheafOfModules.{z} (lisseEtaleStructureSheaf X)) := by
  let adj := PresheafOfModules.sheafificationAdjunction.{z}
    (𝟙 (lisseEtaleStructureSheaf X).obj)
  exact AbelianOfAdjunction.hasCokernels _ _ (asIso adj.counit) adj

/-- The category of lisse-étale `𝒪`-modules on an algebraic stack is abelian. -/
instance lisseEtaleModules_abelian (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{z}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{z}] :
    Abelian (SheafOfModules.{z} (lisseEtaleStructureSheaf X)) := by
  infer_instance

/-- Every monomorphism of flat-fppf modules on an algebraic stack is normal. -/
instance flatFppfModules_isNormalMonoCategory (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{z}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{z}] :
    IsNormalMonoCategory (SheafOfModules.{z} (flatFppfStructureSheaf X)) := by
  infer_instance

/-- Every epimorphism of flat-fppf modules on an algebraic stack is normal. -/
instance flatFppfModules_isNormalEpiCategory (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{z}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{z}] :
    IsNormalEpiCategory (SheafOfModules.{z} (flatFppfStructureSheaf X)) := by
  infer_instance

/-- The category of flat-fppf modules on an algebraic stack has cokernels. -/
instance flatFppfModules_hasCokernels (X : GroupoidsOver S) [AlgebraicStack X]
    [HasWeakSheafify (flatFppfTopology X) AddCommGrpCat.{z}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{z}] :
    HasCokernels (SheafOfModules.{z} (flatFppfStructureSheaf X)) := by
  let adj := PresheafOfModules.sheafificationAdjunction.{z}
    (𝟙 (flatFppfStructureSheaf X).obj)
  exact AbelianOfAdjunction.hasCokernels _ _ (asIso adj.counit) adj

/-- The category of flat-fppf `𝒪`-modules on an algebraic stack is abelian. -/
instance flatFppfModules_abelian (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{z}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{z}] :
    Abelian (SheafOfModules.{z} (flatFppfStructureSheaf X)) := by
  infer_instance

end AlgebraicGeometry.AlgebraicStack
