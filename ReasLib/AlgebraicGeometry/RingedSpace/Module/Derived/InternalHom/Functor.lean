module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.InternalHom.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom.Complex
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Concrete closed structure for the fixed K-flat tensor

Currying and uncurrying use actual cell and K-injective replacements. No adjunction,
closed structure, or inverse morphism is selected from the deferred existence theorem.
The closed owner is a named definition, to be installed locally when specializing a statement.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.InternalHom

/-!
The cell-replacement computations below are kept local to this concrete closed owner and reuse the
canonical K-flat tensor.
-/
variable (X : RingedSpace.{u})

abbrev concreteFlatModel (K : ModuleDerived X) : CochainComplex (Modules X) ℤ :=
  SheafOfModules.CellReplacement.model
    ((DerivedCategory.Q : CochainComplex (Modules X) ℤ ⥤ ModuleDerived X).objPreimage K)

theorem concreteFlatModel_isKFlat (K : ModuleDerived X) :
    (concreteFlatModel X K).IsKFlat :=
  SheafOfModules.RingedSite.CellReplacement.model_isKFlat
    (J := Opens.grothendieckTopology X) (O := X.sheaf) _

variable [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
variable [KFlat.IsLocalization X]

def concreteFlatModelIso (K : ModuleDerived X) :
    DerivedCategory.Q.obj (concreteFlatModel X K) ≅ K :=
  Localization.Construction.wIso
    (W := HomologicalComplex.quasiIso (Modules X) (up ℤ))
    (SheafOfModules.CellReplacement.augmentation _)
    (SheafOfModules.CellReplacement.augmentation_quasiIso _) ≪≫
    (DerivedCategory.Q : CochainComplex (Modules X) ℤ ⥤ ModuleDerived X).objObjPreimageIso K

def concreteTensorModelIsoOfComplex (P Q : CochainComplex (Modules X) ℤ)
    (hP : P.IsKFlat) (hQ : Q.IsKFlat) :
    DerivedCategory.Q.obj P ⊗ DerivedCategory.Q.obj Q ≅
      DerivedCategory.Q.obj (P ⊗ Q) :=
  tensorIso
      ((DerivedCategory.quotientCompQhIso (Modules X)).app P).symm
      ((DerivedCategory.quotientCompQhIso (Modules X)).app Q).symm ≪≫
    DerivedCategory.KFlat.mapTensorIso
      ⟨(HomotopyCategory.quotient _ (up ℤ)).obj P, hP⟩
      ⟨(HomotopyCategory.quotient _ (up ℤ)).obj Q, hQ⟩ ≪≫
    (DerivedCategory.Qh : HomotopyCategory (Modules X) (up ℤ) ⥤ ModuleDerived X).mapIso
      (Functor.Monoidal.μIso (HomotopyCategory.quotient _ (up ℤ)) P Q) ≪≫
    (DerivedCategory.quotientCompQhIso (Modules X)).app (P ⊗ Q)

def concreteTensorModelIso (K L : ModuleDerived X) :
    K ⊗ L ≅ DerivedCategory.Q.obj (concreteFlatModel X K ⊗ concreteFlatModel X L) :=
  tensorIso (concreteFlatModelIso X K).symm (concreteFlatModelIso X L).symm ≪≫
    concreteTensorModelIsoOfComplex X (concreteFlatModel X K) (concreteFlatModel X L)
      (concreteFlatModel_isKFlat X K) (concreteFlatModel_isKFlat X L)

variable (X : RingedSpace.{u})

/-- Compare the actual RHom object with its flat-source, injective-target model. -/
def flatSourceIso (K M : ModuleDerived X) :
    (targetFunctor X K).obj M ≅
      DerivedCategory.Q.obj
        (CochainComplex.InternalHom.obj (concreteFlatModel X K) (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
          (J := Opens.grothendieckTopology X) (O := X.sheaf) M)) := by
  let f := SheafOfModules.CellReplacement.augmentation
    ((DerivedCategory.Q : CochainComplex (Modules X) ℤ ⥤ ModuleDerived X).objPreimage K)
  exact Localization.Construction.wIso
    (W := HomologicalComplex.quasiIso (Modules X) (up ℤ))
    (((RingedSite.Hom.ModuleDerived.InternalHom.strictInternalHom
      (J := Opens.grothendieckTopology X) (O := X.sheaf)).map f.op).app
      (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
          (J := Opens.grothendieckTopology X) (O := X.sheaf) M))
    (RingedSite.Hom.ModuleDerived.InternalHom.strictInternalHom_quasiIso_precomp
      (J := Opens.grothendieckTopology X) (O := X.sheaf) f
      (SheafOfModules.CellReplacement.augmentation_quasiIso _) (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
          (J := Opens.grothendieckTopology X) (O := X.sheaf) M))

variable [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
variable [KFlat.IsLocalization X]

/-- Currying for the fixed K-flat tensor, using strict currying on the actual models. -/
def tensorCurry (K L M : ModuleDerived X) (f : K ⊗ L ⟶ M) :
    L ⟶ (targetFunctor X K).obj M :=
  (concreteFlatModelIso X L).inv ≫
    DerivedCategory.Q.map
      (CochainComplex.InternalHom.curry
        (RingedSite.Hom.ModuleDerived.InternalHom.liftToInjectiveModel
          (J := Opens.grothendieckTopology X) (O := X.sheaf) _ M
          ((concreteTensorModelIso X K L).inv ≫ f))) ≫
    (flatSourceIso X K M).inv

/-- Evaluation is the localization of actual strict evaluation after the two cell
augmentations. Its inverse is never selected from the K-injectivity of an internal Hom. -/
def tensorEvaluation (K M : ModuleDerived X) :
    K ⊗ (targetFunctor X K).obj M ⟶ M := by
  let F := (DerivedCategory.Q : CochainComplex (Modules X) ℤ ⥤ ModuleDerived X).objPreimage K
  let H := ((RingedSite.Hom.ModuleDerived.InternalHom.strictInternalHom
      (J := Opens.grothendieckTopology X) (O := X.sheaf)).obj
    (Opposite.op F)).obj (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
          (J := Opens.grothendieckTopology X) (O := X.sheaf) M)
  let h := SheafOfModules.CellReplacement.augmentation H ≫
    ((RingedSite.Hom.ModuleDerived.InternalHom.strictInternalHom
      (J := Opens.grothendieckTopology X) (O := X.sheaf)).map
      (SheafOfModules.CellReplacement.augmentation F).op).app (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
          (J := Opens.grothendieckTopology X) (O := X.sheaf) M)
  let eH : DerivedCategory.Q.obj (SheafOfModules.CellReplacement.model H) ≅
      (targetFunctor X K).obj M :=
    Localization.Construction.wIso
      (W := HomologicalComplex.quasiIso (Modules X) (up ℤ))
      (SheafOfModules.CellReplacement.augmentation H)
      (SheafOfModules.CellReplacement.augmentation_quasiIso H)
  let e := tensorIso (concreteFlatModelIso X K).symm eH.symm ≪≫
    concreteTensorModelIsoOfComplex X (concreteFlatModel X K)
      (SheafOfModules.CellReplacement.model H) (concreteFlatModel_isKFlat X K)
      (SheafOfModules.RingedSite.CellReplacement.model_isKFlat
        (J := Opens.grothendieckTopology X) (O := X.sheaf) H)
  exact e.hom ≫ DerivedCategory.Q.map (CochainComplex.InternalHom.uncurry h) ≫
    (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModelIso
      (J := Opens.grothendieckTopology X) (O := X.sheaf) M).hom

/-- Uncurrying is tensoring the given arrow and then applying explicit evaluation. -/
def tensorUncurry (K L M : ModuleDerived X)
    (f : L ⟶ (targetFunctor X K).obj M) : K ⊗ L ⟶ M :=
  K ◁ f ≫ tensorEvaluation X K M

/-- Strict currying and uncurrying descend to inverse operations. -/
theorem tensorUncurry_tensorCurry (K L M : ModuleDerived X) (f : K ⊗ L ⟶ M) :
    tensorUncurry X K L M (tensorCurry X K L M f) = f := by
  sorry

/-- Strict uncurrying and currying descend to inverse operations. -/
theorem tensorCurry_tensorUncurry (K L M : ModuleDerived X)
    (f : L ⟶ (targetFunctor X K).obj M) :
    tensorCurry X K L M (tensorUncurry X K L M f) = f := by
  sorry

/-- The explicit tensor--RHom equivalence for the existing ambient tensor. -/
def tensorHomEquiv (K L M : ModuleDerived X) :
    (K ⊗ L ⟶ M) ≃ (L ⟶ (targetFunctor X K).obj M) where
  toFun := tensorCurry X K L M
  invFun := tensorUncurry X K L M
  left_inv := tensorUncurry_tensorCurry X K L M
  right_inv := tensorCurry_tensorUncurry X K L M

/-- Uncurrying is natural in the variable being tensored. -/
theorem tensorHomEquiv_naturality_left (K : ModuleDerived X)
    {L' L M : ModuleDerived X} (f : L' ⟶ L) (g : L ⟶ (targetFunctor X K).obj M) :
    (tensorHomEquiv X K L' M).symm (f ≫ g) =
      K ◁ f ≫ (tensorHomEquiv X K L M).symm g := by
  change K ◁ (f ≫ g) ≫ tensorEvaluation X K M =
    K ◁ f ≫ (K ◁ g ≫ tensorEvaluation X K M)
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Currying is natural in the target. -/
theorem tensorHomEquiv_naturality_right (K L : ModuleDerived X)
    {M M' : ModuleDerived X} (f : K ⊗ L ⟶ M) (g : M ⟶ M') :
    tensorHomEquiv X K L M' (f ≫ g) =
      tensorHomEquiv X K L M f ≫ (targetFunctor X K).map g := by
  sorry

/-- The actual K-injective RHom is right adjoint to the fixed K-flat tensor. -/
def tensorAdjunction (K : ModuleDerived X) :
    tensorLeft K ⊣ targetFunctor X K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := tensorHomEquiv X K
      homEquiv_naturality_left_symm := tensorHomEquiv_naturality_left X K
      homEquiv_naturality_right := fun {L _ _} f g =>
        tensorHomEquiv_naturality_right X K L f g }

/-- The tensor adjunction uses the displayed strict evaluation as its counit. -/
@[simp]
theorem tensorAdjunction_counit (K M : ModuleDerived X) :
    (tensorAdjunction X K).counit.app M = tensorEvaluation X K M := by
  change K ◁ 𝟙 _ ≫ tensorEvaluation X K M = tensorEvaluation X K M
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The concrete RHom closed owner for the existing tensor; not a global instance. -/
@[implicit_reducible]
def monoidalClosed : MonoidalClosed (ModuleDerived X) where
  closed K := { rightAdj := targetFunctor X K, adj := tensorAdjunction X K }

/-- The concrete closed owner uses the actual K-injective sheaf internal Hom on objects. -/
@[simp]
theorem monoidalClosed_ihom_obj (K M : ModuleDerived X) :
    (MonoidalClosed.ihomOf (monoidalClosed X) K).obj M =
      RingedSite.Hom.ModuleDerived.InternalHom.obj K M := rfl

/-- The concrete closed owner retains the specified strict tensor evaluation. -/
@[simp]
theorem monoidalClosed_evaluation (K M : ModuleDerived X) :
    letI := monoidalClosed X
    (ihom.ev K).app M = tensorEvaluation X K M :=
  tensorAdjunction_counit X K M

/-- Compare actual RHom to any supplied closed owner by right-adjoint uniqueness. -/
def targetFunctorIsoIhom (H : MonoidalClosed (ModuleDerived X)) (K : ModuleDerived X) :
    targetFunctor X K ≅ (H.closed K).rightAdj :=
  (tensorAdjunction X K).rightAdjointUniq ((H.closed K).adj)

/-- The comparison preserves evaluation for the fixed tensor. -/
@[reassoc]
theorem targetFunctorIsoIhom_evaluation
    (H : MonoidalClosed (ModuleDerived X)) (K M : ModuleDerived X) :
    K ◁ (targetFunctorIsoIhom X H K).hom.app M ≫
        ((H.closed K).adj).counit.app M =
      tensorEvaluation X K M := by
  rw [← tensorAdjunction_counit]
  exact (tensorAdjunction X K).rightAdjointUniq_hom_app_counit
    ((H.closed K).adj) M

end AlgebraicGeometry.RingedSpace.ModuleDerived.InternalHom
