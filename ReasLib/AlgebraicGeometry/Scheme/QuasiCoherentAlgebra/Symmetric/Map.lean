module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric.Lift

/-!
# Functoriality of symmetric algebras
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.SymmetricAlgebra

variable {X : Scheme.{u}} {F G : X.Modules} [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The symmetric-algebra morphism induced by a morphism of quasi-coherent modules. -/
noncomputable def map (f : F ⟶ G) : qcAlgebra F ⟶ qcAlgebra G :=
  lift F (qcAlgebra G) (f ≫ ι G)

/-- The symmetric-algebra map agrees with the original module map on degree-one generators. -/
theorem map_ι (f : F ⟶ G) :
    ι F ≫ QcAlgebraUnder.underlyingModuleMap X (map f) = f ≫ ι G := by
  exact lift_ι F (qcAlgebra G) (f ≫ ι G)

/-- The homogeneous action is the existing symmetric-power functor. -/
noncomputable def degreeMap (f : F ⟶ G) (n : ℕ) :
    (graded F).degreePiece n ⟶ (graded G).degreePiece n :=
  RingedSpace.SymmetricPower.map f n

/-- The homogeneous action preserves identity morphisms. -/
@[simp]
theorem degreeMap_id (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    degreeMap (𝟙 F) n = 𝟙 ((graded F).degreePiece n) := by
  exact (SheafOfModules.RingedSite.SymmetricPower.functor X.sheaf n).map_id F

/-- The homogeneous action preserves composition. -/
@[simp]
theorem degreeMap_comp {H : X.Modules} [H.IsQuasicoherent]
    (f : F ⟶ G) (g : G ⟶ H) (n : ℕ) :
    degreeMap (f ≫ g) n = degreeMap f n ≫ degreeMap g n := by
  exact (SheafOfModules.RingedSite.SymmetricPower.functor X.sheaf n).map_comp f g

/-- The first-degree inclusion recovers the original generators. -/
theorem degreeOneIso_hom_ι (F : X.Modules) [F.IsQuasicoherent] :
    (degreeOneIso F).hom ≫ degreePieceToUnderlying F 1 = ι F := sorry

/-- Symmetric-algebra maps preserve the locally finite grading. -/
theorem map_isGraded (f : F ⟶ G) :
    GradedQcAlgebra.IsGradedHom X (A := graded F) (B := graded G) (map f) := sorry

/-- The homogeneous action is the component extracted by inclusion and projection. -/
theorem degreeMap_eq (f : F ⟶ G) (n : ℕ) :
    degreeMap f n = GradedQcAlgebra.degreeMap X
      (A := graded F) (B := graded G) (map f) n := sorry

/-- The first-degree action identifies with the original module map. -/
theorem degreeMap_one (f : F ⟶ G) :
    (degreeOneIso F).hom ≫ degreeMap f 1 = f ≫ (degreeOneIso G).hom := by
  exact (SheafOfModules.RingedSite.SymmetricPower.degreeOne_naturality X.sheaf f).symm

end AlgebraicGeometry.Scheme.SymmetricAlgebra

