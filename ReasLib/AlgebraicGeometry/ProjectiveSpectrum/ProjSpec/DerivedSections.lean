module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.ProjSpec.Canonical
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

namespace AlgebraicGeometry

open RingedSpace.Module.Derived Scheme.Hom.AbsoluteProjModel Scheme.Opens

namespace ProjSpec

attribute [local instance] Scheme.Hom.AbsoluteProjModel.gradeSetLike
  Scheme.Hom.AbsoluteProjModel.gradeAddSubgroupClass
  Scheme.Hom.AbsoluteProjModel.grading_inst

local instance (C : Construction) : MonoidalCategory C.P.Modules :=
  RingedSpace.modulesMonoidalCategory C.P.toRingedSpace
local instance (C : Construction) : SymmetricCategory C.P.Modules :=
  RingedSpace.modulesSymmetricCategory C.P.toRingedSpace
local instance (C : Construction) : MonoidalCategory (toScheme C.U).Modules :=
  RingedSpace.modulesMonoidalCategory (toScheme C.U).toRingedSpace

abbrev openModule (C : Construction) (F : C.P.Modules) : (toScheme C.U).Modules :=
  (Scheme.Modules.pullback C.openToProj).obj F

abbrev twistModule (C : Construction) (F : C.P.Modules) (m : ℤ) : C.P.Modules :=
  tensorObj F (C.twists.actualTwist m)

/-- The derived global-sections functor on the punctured spectrum, restricted to `A₀`.
This is the left-hand functor in the decomposition statement. -/
noncomputable def openSectionsFunctor (C : Construction) :
    (toScheme C.U).Modules ⥤ DerivedCategory (ModuleCat (degreeZeroRing C.A)) :=
  Scheme.Modules.toRingedSpace (toScheme C.U) ⋙
    DerivedCategory.singleFunctor (toScheme C.U).toRingedSpace.Modules 0 ⋙
    GlobalSections.functor (toScheme C.U).toRingedSpace ⋙
    ModuleCat.derivedRestrictionOfScalars
      (@Scheme.Hom.globalSectionsMap _ (degreeZeroRing C.A).commRing _
        (C.openToProj ≫ C.projToZero))

/-- The derived sections functor of the individual integral twists. -/
noncomputable def twistSectionsFunctor (C : Construction) :
    C.P.Modules ⥤ DerivedCategory (ModuleCat (degreeZeroRing C.A)) :=
  Scheme.Modules.toRingedSpace C.P ⋙
    DerivedCategory.singleFunctor (RingedSpace.Modules C.P.toRingedSpace) 0 ⋙
    GlobalSections.functor C.P.toRingedSpace ⋙
    ModuleCat.derivedRestrictionOfScalars
      (@Scheme.Hom.globalSectionsMap _ (degreeZeroRing C.A).commRing _ C.projToZero)

/-- The canonical multiplication of the chosen integral twist algebra. -/
noncomputable def actualTwistMultiplication (C : Construction) (n m : ℤ) :
    tensorObj (C.twists.actualTwist n) (C.twists.actualTwist m) ⟶
      C.twists.actualTwist (n + m) :=
  SheafOfModules.RingedSite.GradedAlgebraSheaf.mulHom C.twists.algebra n m

def sectionHom (C : Construction) {n : ℕ}
    (s : (C.twists.actualTwist (n : ℤ)).val.obj (Opposite.op (⊤ : C.P.Opens))) :
    (𝟙_ C.P.Modules) ⟶ C.twists.actualTwist (n : ℤ) :=
  (RingedSpace.unitIsoTensorUnit C.P.toRingedSpace).inv ≫
    RingedSpace.topSectionMorphism (C.twists.actualTwist (n : ℤ)) s

/-- Multiplication by a homogeneous section on a twisted module. -/
noncomputable def twistMul (C : Construction) (F : C.P.Modules) (n : ℕ) (m : ℤ)
    (a : C.A.grading n) : twistModule C F m ⟶ twistModule C F ((n : ℤ) + m) :=
  (λ_ _).inv ≫
    (sectionHom C ((C.twists.sectionMap n).hom a) ▷ (twistModule C F m)) ≫
    projSheafTwistMul _ C.twists.actualTwist
      (actualTwistMultiplication C) F (n : ℤ) m

/-- The induced degree-shifting action on the coproduct of all twists. -/
noncomputable def coproductTwistAction (C : Construction) (F : C.P.Modules) (n : ℕ)
    (a : C.A.grading n) :
    (∐ fun m : ℤ ↦ (twistSectionsFunctor C).obj (twistModule C F m)) ⟶
      (∐ fun m : ℤ ↦ (twistSectionsFunctor C).obj (twistModule C F m)) :=
  Sigma.desc fun m ↦
    (twistSectionsFunctor C).map (twistMul C F n m a) ≫ Sigma.ι (fun m : ℤ ↦ (twistSectionsFunctor C).obj (twistModule C F m)) ((n : ℤ) + m)

/-- The action of a degree-zero section on derived sections over the punctured spectrum. -/
noncomputable def openMul (C : Construction) (F : C.P.Modules) (a : C.A.ring) :
    openModule C F ⟶ openModule C F :=
  RingedSpace.globalSectionMul (X := (toScheme C.U).toRingedSpace) ((Scheme.Hom.globalSectionsMap C.U.ι) a) (openModule C F)

/-! The comparison is the form of the Stacks assertion: besides being an isomorphism,
it is natural in the module and intertwines the homogeneous `A`-action. -/
theorem derivedSectionsOpenTwistDecomposition
    (C : Construction) [CompactSpace C.P] :
    ∃ e : ∀ F : C.P.Modules, F.IsQuasicoherent →
      ((openSectionsFunctor C).obj (openModule C F) ≅
        (∐ fun m : ℤ ↦ (twistSectionsFunctor C).obj (twistModule C F m))),
      (∀ (F G : C.P.Modules) (hF : F.IsQuasicoherent)
        (hG : G.IsQuasicoherent) (g : F ⟶ G),
        (e F hF).hom ≫ CategoryTheory.Limits.Sigma.map (fun m : ℤ ↦
          (twistSectionsFunctor C).map (g ▷ C.twists.actualTwist m)) =
          (openSectionsFunctor C).map ((Scheme.Modules.pullback C.openToProj).map g) ≫
            (e G hG).hom) ∧
      (∀ (F : C.P.Modules) (hF : F.IsQuasicoherent) (n : ℕ)
        (a : C.A.grading n),
        (e F hF).hom ≫ coproductTwistAction C F n a =
          (openSectionsFunctor C).map (openMul C F a) ≫ (e F hF).hom) := by
  sorry

/-- For a quasi-compact projective spectrum and a quasi-coherent module `F`, the
derived sections of its pullback to the punctured spectrum are isomorphic, over the
degree-zero ring, to the coproduct of the derived sections of `F` tensored with every
integral twist. -/
theorem derivedSectionsOpenIsomorphicCoproductTwists
    (C : Construction) [CompactSpace C.P]
    (F : C.P.Modules) [F.IsQuasicoherent] :
    IsIsomorphic
      ((ModuleCat.derivedRestrictionOfScalars
          (@Scheme.Hom.globalSectionsMap _ (degreeZeroRing C.A).commRing _
            (C.openToProj ≫ C.projToZero))).obj
        ((GlobalSections.functor (toScheme C.U).toRingedSpace).obj
          ((DerivedCategory.singleFunctor (toScheme C.U).toRingedSpace.Modules 0).obj
            ((Scheme.Modules.toRingedSpace (toScheme C.U)).obj
              ((Scheme.Modules.pullback C.openToProj).obj F)))))
      (∐ fun m : ℤ ↦
        (ModuleCat.derivedRestrictionOfScalars
            (@Scheme.Hom.globalSectionsMap _ (degreeZeroRing C.A).commRing _ C.projToZero)).obj
          ((GlobalSections.functor C.P.toRingedSpace).obj
            ((DerivedCategory.singleFunctor
                (RingedSpace.Modules C.P.toRingedSpace) 0).obj
              ((Scheme.Modules.toRingedSpace C.P).obj
                (twistModule C F m))))) := by
  obtain ⟨e, -, -⟩ := derivedSectionsOpenTwistDecomposition C
  exact ⟨e F inferInstance⟩

/-- Raw-input facade for the degree-zero corollary. -/
theorem RawInput.derivedSectionsOpenIsomorphicCoproductTwists
    (R : RawInput) [CompactSpace R.toConstruction.P]
    (F : R.toConstruction.P.Modules) [F.IsQuasicoherent] :
    IsIsomorphic
      ((ModuleCat.derivedRestrictionOfScalars
          (@Scheme.Hom.globalSectionsMap _ (degreeZeroRing R.toConstruction.A).commRing _
            (R.toConstruction.openToProj ≫ R.toConstruction.projToZero))).obj
        ((GlobalSections.functor (toScheme R.toConstruction.U).toRingedSpace).obj
          ((DerivedCategory.singleFunctor (toScheme R.toConstruction.U).toRingedSpace.Modules 0).obj
            ((Scheme.Modules.toRingedSpace R.toConstruction.U.toScheme).obj
              ((Scheme.Modules.pullback R.toConstruction.openToProj).obj F)))))
      (∐ fun m : ℤ ↦
        (ModuleCat.derivedRestrictionOfScalars
            (@Scheme.Hom.globalSectionsMap _ (degreeZeroRing R.toConstruction.A).commRing _ R.toConstruction.projToZero)).obj
          ((GlobalSections.functor R.toConstruction.P.toRingedSpace).obj
            ((DerivedCategory.singleFunctor
                (RingedSpace.Modules R.toConstruction.P.toRingedSpace) 0).obj
              ((Scheme.Modules.toRingedSpace R.toConstruction.P).obj
                (twistModule R.toConstruction F m))))) :=
  _root_.AlgebraicGeometry.ProjSpec.derivedSectionsOpenIsomorphicCoproductTwists R.toConstruction F

end ProjSpec
end AlgebraicGeometry
