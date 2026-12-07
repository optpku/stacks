module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections.Abelian.Core
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.TotalRightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology

/-!
# The exact affine QCoh sections model and actual derived global sections

The comparison starts with the specified cochain unit of actual module-sheaf
global sections. The model on `DerivedQCoh X` uses the existing derived coherator;
its counit is derived from the actual underived adjunction counit. No isomorphism
is selected from `affineDerivedCoherator_isomorphic`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor ComplexShape

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.AlgebraicSpace.QCoh.Derived

/-- Homology of the termwise model is computed by the canonical exact-functor comparison. -/
def affineGlobalSectionsHomologyIso {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] (n : ℤ) :
    affineGlobalSections X ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} (globalSectionsRing X)) n ≅
      DerivedCategory.homologyFunctor (QCoh X) n ⋙ QCoh.affineGlobalSections X :=
  Functor.MapDerivedCategory.homologyFunctorIso (QCoh.affineGlobalSections X) n

/-- On complexes, this is the canonical cycles--homology comparison, between the
native localization factors. The formula applies to negative degrees as well. -/
theorem affineGlobalSectionsHomologyIso_app_Q {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] (K : CochainComplex (QCoh X) ℤ) (n : ℤ) :
    (affineGlobalSectionsHomologyIso X n).hom.app (DerivedCategory.Q.obj K) =
      (Functor.MapDerivedCategory.homologySourceFactors (QCoh.affineGlobalSections X) n).hom.app K ≫
        (HomologicalComplex.mapHomologyFunctorIso (QCoh.affineGlobalSections X) n).hom.app K ≫
        (Functor.MapDerivedCategory.homologyTargetFactors (QCoh.affineGlobalSections X) n).inv.app K :=
  Functor.MapDerivedCategory.homologyFunctorIso_hom_app_Q (QCoh.affineGlobalSections X) K n

/-- The actual global-sections unit on the image of each QCoh complex, with the
native exact-functor localization factors at both ends. -/
def affineGlobalSectionsCochainComparison {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    DerivedCategory.Q ⋙ affineGlobalSections X ⟶
      DerivedCategory.Q ⋙ (QCoh.inclusion X).mapDerivedCategory ⋙
        Modules.moduleDerivedGlobalSections X :=
  (affineGlobalSectionsFactors X).hom ≫
    (isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (QCoh.inclusion X ⋙ moduleGlobalSectionsFunctor X)) (up ℤ))
      DerivedCategory.Q).inv ≫
    whiskerLeft ((QCoh.inclusion X).mapHomologicalComplex (up ℤ))
      (Modules.moduleDerivedGlobalSections.unit X) ≫
    whiskerRight (QCoh.inclusion X).mapDerivedCategoryFactors.inv
      (Modules.moduleDerivedGlobalSections X)

/-- Descent of the specified module-sheaf unit, from the exact termwise QCoh model
to actual K-injective derived global sections. -/
def affineGlobalSectionsComparison {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    affineGlobalSections X ⟶ (QCoh.inclusion X).mapDerivedCategory ⋙
      Modules.moduleDerivedGlobalSections X :=
  Localization.liftNatTrans (DerivedCategory.Q (C := QCoh X))
    (HomologicalComplex.quasiIso (QCoh X) (up ℤ))
    (DerivedCategory.Q ⋙ affineGlobalSections X)
    (DerivedCategory.Q ⋙ (QCoh.inclusion X).mapDerivedCategory ⋙
      Modules.moduleDerivedGlobalSections X)
    (affineGlobalSections X)
    ((QCoh.inclusion X).mapDerivedCategory ⋙ Modules.moduleDerivedGlobalSections X)
    (affineGlobalSectionsCochainComparison X)

/-- The comparison expressed using the existing comparison into `DerivedQCoh X`. -/
def affineGlobalSectionsComparisonQCoh {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    affineGlobalSections X ⟶ DerivedQCoh.comparison X ⋙ DerivedQCoh.inclusion X ⋙
      Modules.moduleDerivedGlobalSections X :=
  affineGlobalSectionsComparison X ≫
    (isoWhiskerRight (DerivedQCoh.comparison.compInclusionIso X)
      (Modules.moduleDerivedGlobalSections X)).inv

/-- Computation on a complex uses the actual module-sheaf K-injective unit. -/
theorem affineGlobalSectionsComparison_app_Q {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] (K : CochainComplex (QCoh X) ℤ) :
    (affineGlobalSectionsComparison X).app (DerivedCategory.Q.obj K) =
      (affineGlobalSectionsCochainComparison X).app K := by
  simp [affineGlobalSectionsComparison, Localization.liftNatTrans_app]

/-- Reapplying the exact-model complex unit recovers the original `RΓ` unit,
including the specified inclusion localization factor. -/
@[reassoc] theorem affineGlobalSectionsComparison_unit {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] (K : CochainComplex (QCoh X) ℤ) :
    (affineGlobalSectionsUnit X).app K ≫
        (affineGlobalSectionsComparison X).app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexCompIso
          (Iso.refl (QCoh.inclusion X ⋙ moduleGlobalSectionsFunctor X)) (up ℤ)).inv.app K) ≫
        (Modules.moduleDerivedGlobalSections.unit X).app
          (((QCoh.inclusion X).mapHomologicalComplex (up ℤ)).obj K) ≫
        (Modules.moduleDerivedGlobalSections X).map
          ((QCoh.inclusion X).mapDerivedCategoryFactors.inv.app K) := by
  rw [affineGlobalSectionsComparison_app_Q]
  simp only [affineGlobalSectionsUnit, affineGlobalSectionsCochainComparison,
    NatTrans.comp_app, isoWhiskerRight_inv, whiskerRight_app, whiskerLeft_app,
    Iso.inv_hom_id_app_assoc]

/-- The displayed comparison into `DerivedQCoh` uses its native inclusion isomorphism. -/
@[reassoc] theorem affineGlobalSectionsComparisonQCoh_comp {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] (E : DerivedCategory (QCoh X)) :
    (affineGlobalSectionsComparisonQCoh X).app E ≫
        (Modules.moduleDerivedGlobalSections X).map
          ((DerivedQCoh.comparison.compInclusionIso X).hom.app E) =
      (affineGlobalSectionsComparison X).app E := by
  let e := isoWhiskerRight (DerivedQCoh.comparison.compInclusionIso X)
    (Modules.moduleDerivedGlobalSections X)
  change ((affineGlobalSectionsComparison X).app E ≫ e.inv.app E) ≫ e.hom.app E = _
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The comparison commutes with every morphism in `D(QCoh X)`. -/
@[reassoc] theorem affineGlobalSectionsComparison_naturality {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] {E F : DerivedCategory (QCoh X)} (f : E ⟶ F) :
    (affineGlobalSections X).map f ≫ (affineGlobalSectionsComparison X).app F =
      (affineGlobalSectionsComparison X).app E ≫
        (Modules.moduleDerivedGlobalSections X).map ((QCoh.inclusion X).mapDerivedCategory.map f) :=
  (affineGlobalSectionsComparison X).naturality f

/-- The model complex unit first uses the exact sections factor, then the specified
right-derived coherator unit. This is defined on every unbounded module complex. -/
def affineGlobalSectionsCoheratorUnit {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    (QCoh.coherator X).mapHomologicalComplex (up ℤ) ⋙
        (QCoh.affineGlobalSections X).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ coherator X ⋙ affineGlobalSections X :=
  whiskerLeft ((QCoh.coherator X).mapHomologicalComplex (up ℤ))
      (affineGlobalSectionsUnit X) ≫
    whiskerRight (coheratorUnit X) (affineGlobalSections X)

theorem affineGlobalSectionsCoheratorUnit_app {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] (K : CochainComplex X.Modules ℤ) :
    (affineGlobalSectionsCoheratorUnit X).app K =
      (affineGlobalSectionsUnit X).app
          (((QCoh.coherator X).mapHomologicalComplex (up ℤ)).obj K) ≫
        (affineGlobalSections X).map ((coheratorUnit X).app K) := rfl

/-- Affine acyclicity for the specified comparison on unbounded QCoh complexes.
Only the inverse of this particular map is left as a D1 obligation. -/
theorem affineGlobalSectionsComparison_isIso {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    IsIso (affineGlobalSectionsComparison X) := by
  sorry

/-- Reexpressing the fixed comparison through `DerivedQCoh.comparison` preserves
its invertibility; no new geometric certificate is needed. -/
theorem affineGlobalSectionsComparisonQCoh_isIso {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    IsIso (affineGlobalSectionsComparisonQCoh X) := by
  letI := affineGlobalSectionsComparison_isIso X
  dsimp only [affineGlobalSectionsComparisonQCoh]
  infer_instance

/-- The underived coherator counit on complexes, localized in the ambient module category. -/
def coheratorCounitOnComplexes {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (QCoh.coherator X ⋙ QCoh.inclusion X).mapHomologicalComplex (up ℤ) ⋙
        DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ 𝟭 (ModuleDerived X) :=
  whiskerRight (NatTrans.mapHomologicalComplex (QCoh.coheratorAdjunction X).counit (up ℤ))
      DerivedCategory.Q ≫
    (isoWhiskerRight (Functor.mapHomologicalComplexIdIso X.Modules (up ℤ))
      DerivedCategory.Q).hom

/-- The derived counit uses native model uniqueness for the specified coherator unit,
exact postcomposition by inclusion, and the actual underived counit. -/
def coheratorCounit {S : Scheme.{u}} (X : AlgebraicSpace S) :
    coherator X ⋙ (QCoh.inclusion X).mapDerivedCategory ⟶ 𝟭 (ModuleDerived X) :=
  (isoWhiskerRight
    (Functor.KInjectiveModel.isoOfModel (QCoh.coherator X)
      (coherator X) (coheratorUnit X)).symm
    (QCoh.inclusion X).mapDerivedCategory).hom ≫
    (Functor.KInjectiveModel.postcomposeIso (QCoh.coherator X) (QCoh.inclusion X)).hom ≫
    (Functor.KInjectiveModel.derived.{u} (QCoh.coherator X ⋙ QCoh.inclusion X)).rightDerivedDesc
      (Functor.KInjectiveModel.unit.{u} (QCoh.coherator X ⋙ QCoh.inclusion X))
      (HomologicalComplex.quasiIso X.Modules (up ℤ))
      (𝟭 (ModuleDerived X)) (coheratorCounitOnComplexes X)

end AlgebraicGeometry.AlgebraicSpace.QCoh.Derived

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

/-- Restrict the specified derived coherator counit to objects with QCoh cohomology. -/
def affineCoheratorCounit {S : Scheme.{u}} (X : AlgebraicSpace S) :
    inclusion X ⋙ QCoh.Derived.coherator X ⋙ (QCoh.inclusion X).mapDerivedCategory ⟶
      inclusion X :=
  whiskerLeft (inclusion X) (QCoh.Derived.coheratorCounit X)

/-- The named counit, rather than an arbitrary quasi-inverse isomorphism, is invertible
on affine derived QCoh objects. -/
theorem affineCoheratorCounit_isIso {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAffine X] :
    IsIso (affineCoheratorCounit X) := by
  sorry

/-- The affine sections model on `D_QCoh` uses the existing right-derived coherator,
followed by the exact, termwise sections functor on `D(QCoh)`. -/
def affineGlobalSectionsModel {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAffine X] :
    DerivedQCoh X ⥤ DerivedCategory (ModuleCat.{u} (globalSectionsRing X)) :=
  inclusion X ⋙ QCoh.Derived.coherator X ⋙ QCoh.Derived.affineGlobalSections X

/-- The forward comparison passes through the specified `DerivedQCoh.comparison`,
its native inclusion isomorphism, and actual `RΓ` of the derived coherator counit. -/
def affineGlobalSectionsModelComparison {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    affineGlobalSectionsModel X ⟶ inclusion X ⋙ Modules.moduleDerivedGlobalSections X :=
  whiskerLeft (inclusion X ⋙ QCoh.Derived.coherator X)
      (QCoh.Derived.affineGlobalSectionsComparisonQCoh X) ≫
    whiskerLeft (inclusion X ⋙ QCoh.Derived.coherator X)
      (isoWhiskerRight (comparison.compInclusionIso X)
        (Modules.moduleDerivedGlobalSections X)).hom ≫
    whiskerRight (affineCoheratorCounit X) (Modules.moduleDerivedGlobalSections X)

/-- The comparison, native inclusion isomorphism, and counit remain visible on each object. -/
theorem affineGlobalSectionsModelComparison_app {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] (E : DerivedQCoh X) :
    (affineGlobalSectionsModelComparison X).app E =
      (QCoh.Derived.affineGlobalSectionsComparisonQCoh X).app
          ((QCoh.Derived.coherator X).obj E.obj) ≫
        (Modules.moduleDerivedGlobalSections X).map
          ((comparison.compInclusionIso X).hom.app ((QCoh.Derived.coherator X).obj E.obj)) ≫
        (Modules.moduleDerivedGlobalSections X).map
          ((QCoh.Derived.coheratorCounit X).app E.obj) := rfl

/-- The actual derived map agrees with the model map under the specified comparison. -/
@[reassoc] theorem affineGlobalSectionsModelComparison_naturality {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] {E F : DerivedQCoh X} (f : E ⟶ F) :
    (affineGlobalSectionsModel X).map f ≫ (affineGlobalSectionsModelComparison X).app F =
      (affineGlobalSectionsModelComparison X).app E ≫
        (Modules.moduleDerivedGlobalSections X).map f.hom :=
  (affineGlobalSectionsModelComparison X).naturality f

/-- Invertibility follows from the two designated comparison certificates. -/
theorem affineGlobalSectionsModelComparison_isIso {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    IsIso (affineGlobalSectionsModelComparison X) := by
  letI := QCoh.Derived.affineGlobalSectionsComparisonQCoh_isIso X
  letI := affineCoheratorCounit_isIso X
  dsimp only [affineGlobalSectionsModelComparison]
  infer_instance

/-- The natural identification with actual `RΓ` reverses only the specified forward map. -/
def affineGlobalSectionsModelIso {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    affineGlobalSectionsModel X ≅ inclusion X ⋙ Modules.moduleDerivedGlobalSections X := by
  letI := affineGlobalSectionsModelComparison_isIso X
  exact asIso (affineGlobalSectionsModelComparison X)

@[simp] theorem affineGlobalSectionsModelIso_hom {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    (affineGlobalSectionsModelIso X).hom = affineGlobalSectionsModelComparison X := rfl

/-- Every integer degree of the exact model is sections of the corresponding cohomology
sheaf. The final factor is homology of the same coherator counit used in the model comparison. -/
def affineGlobalSectionsModelHomologyIso {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] (n : ℤ) :
    affineGlobalSectionsModel X ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} (globalSectionsRing X)) n ≅
      inclusion X ⋙ DerivedCategory.homologyFunctor X.Modules n ⋙
        moduleGlobalSectionsFunctor X := by
  letI := affineCoheratorCounit_isIso X
  exact isoWhiskerLeft (inclusion X ⋙ QCoh.Derived.coherator X)
      (Functor.MapDerivedCategory.homologyFunctorIso (QCoh.affineGlobalSections X) n) ≪≫
    isoWhiskerLeft (inclusion X ⋙ QCoh.Derived.coherator X)
      (isoWhiskerRight
        (Functor.MapDerivedCategory.homologyFunctorIso (QCoh.inclusion X) n).symm
        (moduleGlobalSectionsFunctor X)) ≪≫
    isoWhiskerRight
      (isoWhiskerRight (asIso (affineCoheratorCounit X))
        (DerivedCategory.homologyFunctor X.Modules n)) (moduleGlobalSectionsFunctor X)

/-- The natural affine formula `Hⁿ(RΓ(E)) ≅ Γ(Hⁿ(E))`, for all integers and all
objects of `DerivedQCoh X`, with the original coefficient universe and arbitrary base. -/
def affineGlobalSectionsHomologyIso {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] (n : ℤ) :
    (inclusion X ⋙ Modules.moduleDerivedGlobalSections X) ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} (globalSectionsRing X)) n ≅
      inclusion X ⋙ DerivedCategory.homologyFunctor X.Modules n ⋙
        moduleGlobalSectionsFunctor X :=
  isoWhiskerRight (affineGlobalSectionsModelIso X).symm
    (DerivedCategory.homologyFunctor (ModuleCat.{u} (globalSectionsRing X)) n) ≪≫
      affineGlobalSectionsModelHomologyIso X n

/-- Compatibility with the original forward comparison, in every integer degree. -/
@[reassoc] theorem affineGlobalSectionsHomologyIso_comparison {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] (E : DerivedQCoh X) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} (globalSectionsRing X)) n).map
        ((affineGlobalSectionsModelComparison X).app E) ≫
        (affineGlobalSectionsHomologyIso X n).hom.app E =
      (affineGlobalSectionsModelHomologyIso X n).hom.app E := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (globalSectionsRing X)) n
  change H.map ((affineGlobalSectionsModelIso X).hom.app E) ≫
    (H.map ((affineGlobalSectionsModelIso X).inv.app E) ≫
      (affineGlobalSectionsModelHomologyIso X n).hom.app E) = _
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]

/-- The affine cohomology calculation respects every derived morphism. -/
@[reassoc] theorem affineGlobalSectionsHomologyIso_naturality {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] {E F : DerivedQCoh X} (f : E ⟶ F) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} (globalSectionsRing X)) n).map
        ((Modules.moduleDerivedGlobalSections X).map f.hom) ≫
        (affineGlobalSectionsHomologyIso X n).hom.app F =
      (affineGlobalSectionsHomologyIso X n).hom.app E ≫
        (moduleGlobalSectionsFunctor X).map
          ((DerivedCategory.homologyFunctor X.Modules n).map f.hom) :=
  (affineGlobalSectionsHomologyIso X n).hom.naturality f

/-- Forgetting the exact affine model uses the existing derived coefficient-forgetful functor. -/
def affineGlobalSectionsAbModel {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    DerivedQCoh X ⥤ DerivedCategory AddCommGrpCat.{u} :=
  affineGlobalSectionsModel X ⋙ ModuleCat.forgetDerived (globalSectionsRing X)

/-- Comparison with actual abelian-valued `RΓ` uses its existing, specified forget comparison. -/
def affineGlobalSectionsAbModelIso {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] :
    affineGlobalSectionsAbModel X ≅ Modules.moduleDerivedQCohGlobalSectionsAb X :=
  isoWhiskerRight (affineGlobalSectionsModelIso X)
      (ModuleCat.forgetDerived (globalSectionsRing X)) ≪≫
    (isoWhiskerLeft (inclusion X) (Modules.moduleDerivedGlobalSectionsAbIso X)).symm

/-- The abelian comparison uses exactly the model map and the inverse of the fixed
coefficient-forget comparison, on each derived QCoh object. -/
theorem affineGlobalSectionsAbModelIso_hom_app {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] (E : DerivedQCoh X) :
    (affineGlobalSectionsAbModelIso X).hom.app E =
      (ModuleCat.forgetDerived (globalSectionsRing X)).map
          ((affineGlobalSectionsModelComparison X).app E) ≫
        (Modules.moduleDerivedGlobalSectionsAbIso X).inv.app E.obj := rfl

/-- The same integer-degree calculation for the actual abelian-valued derived sections. -/
def affineGlobalSectionsAbHomologyIso {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] (n : ℤ) :
    Modules.moduleDerivedQCohGlobalSectionsAb X ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} n ≅
      inclusion X ⋙ DerivedCategory.homologyFunctor X.Modules n ⋙ moduleGlobalSectionsAb X :=
  isoWhiskerRight
      (isoWhiskerLeft (inclusion X) (Modules.moduleDerivedGlobalSectionsAbIso X))
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n) ≪≫
    isoWhiskerLeft (inclusion X ⋙ Modules.moduleDerivedGlobalSections X)
      (Functor.MapDerivedCategory.homologyFunctorIso
        (forget₂ (ModuleCat.{u} (globalSectionsRing X)) AddCommGrpCat.{u}) n) ≪≫
    isoWhiskerRight (affineGlobalSectionsHomologyIso X n)
      (forget₂ (ModuleCat.{u} (globalSectionsRing X)) AddCommGrpCat.{u})

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
