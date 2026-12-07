module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Comparison

/-! # The derived coherator on affine algebraic spaces -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace QCoh.Derived

/-- The unbounded affine sections model is induced by applying actual QCoh sections
degreewise. It is not the K-injective derivation of sections on all module sheaves. -/
def affineGlobalSections {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAffine X] :
    DerivedCategory (QCoh X) ⥤ DerivedCategory (ModuleCat.{u} (globalSectionsRing X)) :=
  (QCoh.affineGlobalSections X).mapDerivedCategory

/-- Computation on every unbounded complex, with no injectivity hypothesis. -/
def affineGlobalSectionsFactors {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAffine X] :
    DerivedCategory.Q ⋙ affineGlobalSections X ≅
      (QCoh.affineGlobalSections X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  (QCoh.affineGlobalSections X).mapDerivedCategoryFactors

/-- The complex unit for the exact affine QCoh model. -/
def affineGlobalSectionsUnit {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAffine X] :
    (QCoh.affineGlobalSections X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ affineGlobalSections X :=
  (affineGlobalSectionsFactors X).inv

/-- Degree `n` is the actual module of sections of the term in degree `n`. -/
@[simp] theorem affineGlobalSections_complex_X {S : Scheme.{u}} (X : AlgebraicSpace S)
    (K : CochainComplex (QCoh X) ℤ) (n : ℤ) :
    (((QCoh.affineGlobalSections X).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X n =
      (moduleGlobalSectionsFunctor X).obj ((K.X n).obj) := rfl

/-- The differential is the actual sections map of the original differential. -/
@[simp] theorem affineGlobalSections_complex_d {S : Scheme.{u}} (X : AlgebraicSpace S)
    (K : CochainComplex (QCoh X) ℤ) (i j : ℤ) :
    (((QCoh.affineGlobalSections X).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d i j =
      (moduleGlobalSectionsFunctor X).map ((K.d i j).hom) := rfl

/-- A cochain map acts degreewise by the actual sections map. -/
@[simp] theorem affineGlobalSections_complex_map {S : Scheme.{u}} (X : AlgebraicSpace S)
    {K L : CochainComplex (QCoh X) ℤ} (f : K ⟶ L) (n : ℤ) :
    (((QCoh.affineGlobalSections X).mapHomologicalComplex (ComplexShape.up ℤ)).map f).f n =
      (moduleGlobalSectionsFunctor X).map ((f.f n).hom) := rfl

/-- The exact derived model computes every localized cochain map by the same termwise map. -/
@[reassoc] theorem affineGlobalSections_map_Q {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAffine X] {K L : CochainComplex (QCoh X) ℤ} (f : K ⟶ L) :
    (affineGlobalSections X).map (DerivedCategory.Q.map f) ≫
        (affineGlobalSectionsFactors X).hom.app L =
      (affineGlobalSectionsFactors X).hom.app K ≫ DerivedCategory.Q.map
        (((QCoh.affineGlobalSections X).mapHomologicalComplex (ComplexShape.up ℤ)).map f) :=
  (QCoh.affineGlobalSections X).mapDerivedCategoryFactors_hom_naturality f

end QCoh.Derived

/-- On an affine algebraic space, the unbounded derived coherator is naturally isomorphic to
derived global sections followed by the derived associated-module functor. -/
theorem QCoh.Derived.affineDerivedCoherator_isomorphic {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsAffine X] :
    IsIsomorphic (QCoh.Derived.coherator X)
      (Modules.moduleDerivedGlobalSections X ⋙ (QCoh.tensorOX X).mapDerivedCategory) :=
  sorry

/-- On an affine algebraic space, the restriction of the derived coherator is a quasi-inverse
to the canonical comparison from derived quasi-coherent modules. -/
theorem DerivedQCoh.affineCoherator_isQuasiInverse {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsAffine X] :
    (DerivedQCoh.comparison X).IsQuasiInverse
      (DerivedQCoh.inclusion X ⋙ QCoh.Derived.coherator X) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace

