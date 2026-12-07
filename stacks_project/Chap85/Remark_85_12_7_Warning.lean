module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.CartesianAbelian

/-!
# Remark 85.12.7 (Warning)

With both degree-one cofaces and degree-two `δ 0` flat, cartesian `O`-modules
form an abelian category. Flatness of only the degree-one cofaces does not
universally make the inclusion into `Mod(O)` exact.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped Simplicial
open RingedSite
open CategoryTheory.SimplicialSites
open CategoryTheory.SimplicialSites.Module

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites.Module

section OfIsFlatDelta01

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram.{u, v, w} C J]
variable (O : Sheaf (topology C J) RingCat.{w})
variable [(topology C J).HasSheafCompose (forget RingCat.{w})]
variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max u v w, w}]
variable [UnivLE.{max u v, w}]
variable [∀ n, HasSheafify ((J n).toGrothendieck) (Type w)]
variable [∀ n, ∀ P : (C.obj n)ᵒᵖ ⥤ Type w,
    (ofStage C n).op.HasPointwiseRightKanExtension P]
variable [∀ n, (SheafOfModules.restrictScalars.{w}
    (stageMorphism C J O n).structureMap).IsRightAdjoint]
variable [∀ {m n : SimplexCategory} (φ : m ⟶ n),
    (SheafOfModules.restrictScalars.{w}
      (ringedToposMap C J O φ).structureMap).IsRightAdjoint]
variable [∀ n, ToposHom.HasModulePullbackDerived (stageMorphism C J O n)]
variable [∀ {m n : SimplexCategory} (φ : m ⟶ n),
    ToposHom.HasModulePullbackDerived (ringedToposMap C J O φ)]
variable [HasSheafify ((J ⦋0⦌).toGrothendieck) AddCommGrpCat.{w}]
variable [((J ⦋0⦌).toGrothendieck).WEqualsLocallyBijective AddCommGrpCat.{w}]

variable [ToposHom.IsFlat (ringedToposMap C J O (SimplexCategory.δ (0 : Fin 2)))]
variable [ToposHom.IsFlat (ringedToposMap C J O (SimplexCategory.δ (1 : Fin 2)))]

variable [ToposHom.IsFlat (ringedToposMap C J O (SimplexCategory.δ (0 : Fin 3)))]

-- The printed abelian assertion is false: the point-site unit-ratio ring example is a counterexample.
@[stacks 0D7K] #check (CategoryTheory.SimplicialSites.Module.instAbelian_of_isFlat_delta01 C J O :
  Abelian (Cartesian C J O))

end OfIsFlatDelta01


/- Remark 85.12.7 (Warning)
The two flat degree-one cofaces do not ensure exactness of the inclusion of cartesian
modules. -/
@[stacks 0D7K] #check
  @CategoryTheory.SimplicialSites.Module.not_forall_exactInclusion_of_isFlat_delta01

end CategoryTheory.SimplicialSites.Module
