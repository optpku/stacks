module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.SiteComparison
import StacksCheckRecall

/-!
Inverse image and lower shriek give quasi-coherent comparison equivalences
for an algebraic stack and identify its quasi-coherent coreflector.
-/

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.GroupoidsOver CategoryTheory

universe u

/- Lemma 103.16.3 (1)(a): inverse image and lower shriek are mutually inverse
on quasi-coherent modules for the lisse-étale inclusion. -/
@[stacks 07B1] #check
  (AlgebraicGeometry.AlgebraicStack.lisseEtaleQCohEquivalence :
    ∀ {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]
      [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint]
      [HasSheafify X.etaleTopology AddCommGrpCat.{u}]
      [∀ P : (lisseEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u},
        (lisseEtaleInclusion X).op.HasLeftKanExtension P],
      etaleQCoh X ≌ lisseEtaleQCoh X)

/- Lemma 103.16.3 (1)(b): inverse image of a locally quasi-coherent module
with flat base change is quasi-coherent on the lisse-étale site. -/
@[stacks 07B1] #check
  (AlgebraicGeometry.AlgebraicStack.lisseEtaleModuleInverseImage.obj_isQuasicoherent_of_lqcohFbc :
    ∀ {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
      (F : etaleModules X) [IsLocallyQuasiCoherent F] [HasFlatBaseChange F],
      ((lisseEtaleModuleInverseImage X).obj F).IsQuasicoherent)

/- Lemma 103.16.3 (1)(c): the quasi-coherent coreflector is lower shriek
after inverse image for the lisse-étale inclusion. -/
@[stacks 07B1] #check
  (AlgebraicGeometry.AlgebraicStack.lisseEtaleToQCohIsoLowerShriekInverseImage :
    ∀ {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
      [h : (lisseEtaleModuleInverseImage X).IsRightAdjoint] (F : LQCohFbc X),
      (LQCohFbc.inclusion X).obj ((QCoh.toLQCohFbc X).obj ((LQCohFbc.toQCoh X).obj F)) ≅
        (lisseEtaleModuleLowerShriek X).obj
          ((lisseEtaleModuleInverseImage X).obj ((LQCohFbc.inclusion X).obj F)))

/- Lemma 103.16.3 (2)(a): inverse image and lower shriek are mutually inverse
on quasi-coherent modules for the flat-fppf inclusion. -/
@[stacks 07B1] #check
  (AlgebraicGeometry.AlgebraicStack.flatFppfQCohEquivalence :
    ∀ {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]
      [h : (flatFppfModuleInverseImage X).IsRightAdjoint]
      [HasSheafify (inheritedFppfTopology X) AddCommGrpCat.{u}]
      [∀ P : (flatFppfSite X)ᵒᵖ ⥤ AddCommGrpCat.{u},
        (flatFppfInclusion X).op.HasLeftKanExtension P],
      QCoh X ≌ flatFppfQCoh X)

/- Lemma 103.16.3 (2)(b): inverse image of a locally quasi-coherent module
with flat base change is quasi-coherent on the flat-fppf site. -/
@[stacks 07B1] #check
  (AlgebraicGeometry.AlgebraicStack.flatFppfModuleInverseImage.obj_isQuasicoherent_of_lqcohFbc :
    ∀ {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X] (F : FppfModules.LQCohFbc X),
      ((flatFppfModuleInverseImage X).obj ((FppfModules.inclusion X).obj F)).IsQuasicoherent)

/- Lemma 103.16.3 (2)(c): the quasi-coherent coreflector is lower shriek
after inverse image for the flat-fppf inclusion. -/
@[stacks 07B1] #check
  (AlgebraicGeometry.AlgebraicStack.flatFppfToQCohIsoLowerShriekInverseImage :
    ∀ {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
      [h : (flatFppfModuleInverseImage X).IsRightAdjoint] (F : FppfModules.LQCohFbc X),
      (QCoh.inclusion X).obj
        ((LQCohFbc.toQCoh X).obj (FppfModules.LQCohFbc.restrict F)) ≅
        (flatFppfModuleLowerShriek X).obj
          ((flatFppfModuleInverseImage X).obj ((FppfModules.inclusion X).obj F)))
