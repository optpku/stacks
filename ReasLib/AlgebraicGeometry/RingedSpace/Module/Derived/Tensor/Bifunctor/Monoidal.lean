module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor

/-!
# Computing the fixed K-flat tensor on cell replacements

The models are the existing cell replacements, not a new derived tensor product.
All inverse arrows below are specified localization edges or monoidal comparison arrows.
The three K-flat descent/localization hypotheses remain explicit proof boundaries.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Tensor

variable (X : RingedSpace.{u})

/-- The existing cell replacement of the standard complex representative. -/
abbrev flatModel (K : ModuleDerived X) : CochainComplex (Modules X) ℤ :=
  SheafOfModules.CellReplacement.model
    ((DerivedCategory.Q : CochainComplex (Modules X) ℤ ⥤ ModuleDerived X).objPreimage K)

/-- The cell replacement is K-flat. -/
theorem flatModel_isKFlat (K : ModuleDerived X) : (flatModel X K).IsKFlat :=
  SheafOfModules.RingedSite.CellReplacement.model_isKFlat
    (J := Opens.grothendieckTopology X) (O := X.sheaf) _

/-- The specified augmentation gives the model comparison in the localization. -/
def flatModelIso (K : ModuleDerived X) :
    DerivedCategory.Q.obj (flatModel X K) ≅ K :=
  Localization.Construction.wIso
    (W := HomologicalComplex.quasiIso (Modules X) (up ℤ))
    (SheafOfModules.CellReplacement.augmentation _)
    (SheafOfModules.CellReplacement.augmentation_quasiIso _) ≪≫
    (DerivedCategory.Q : CochainComplex (Modules X) ℤ ⥤ ModuleDerived X).objObjPreimageIso K

variable [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
variable [KFlat.IsLocalization X]

/-- The monoidal localization comparison on two specified K-flat complexes. -/
def tensorModelIsoOfComplex (P Q : CochainComplex (Modules X) ℤ)
    (hP : P.IsKFlat) (hQ : Q.IsKFlat) :
    DerivedCategory.Q.obj P ⊗ DerivedCategory.Q.obj Q ≅ DerivedCategory.Q.obj (P ⊗ Q) :=
  tensorIso
      ((DerivedCategory.quotientCompQhIso (Modules X)).app P).symm
      ((DerivedCategory.quotientCompQhIso (Modules X)).app Q).symm ≪≫
    DerivedCategory.KFlat.mapTensorIso
      ⟨(HomotopyCategory.quotient _ (up ℤ)).obj P, hP⟩
      ⟨(HomotopyCategory.quotient _ (up ℤ)).obj Q, hQ⟩ ≪≫
    (DerivedCategory.Qh : HomotopyCategory (Modules X) (up ℤ) ⥤ ModuleDerived X).mapIso
      (Functor.Monoidal.μIso (HomotopyCategory.quotient _ (up ℤ)) P Q) ≪≫
    (DerivedCategory.quotientCompQhIso (Modules X)).app (P ⊗ Q)

/-- Compute the fixed ambient tensor using the two canonical K-flat cell replacements. -/
def tensorModelIso (K L : ModuleDerived X) :
    K ⊗ L ≅ DerivedCategory.Q.obj (flatModel X K ⊗ flatModel X L) :=
  tensorIso (flatModelIso X K).symm (flatModelIso X L).symm ≪≫
    tensorModelIsoOfComplex X (flatModel X K) (flatModel X L)
      (flatModel_isKFlat X K) (flatModel_isKFlat X L)

end AlgebraicGeometry.RingedSpace.ModuleDerived.Tensor
