module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.TwistedGlobalSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra

/-!
# The twisted-global-sections counit on `Proj`

This file records the degree-zero formula for the comparison map of Lemma 27.10.7.
Its source is the sheaf associated to the actual direct sum of integral twisted sections;
the standard-open contraction formula specifies the comparison map. The categorical helpers
below are separate from this concrete formula.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A]
variable {sigma : Type u} [SetLike sigma A] [AddSubgroupClass sigma A]
variable (calA : Nat -> sigma) [GradedRing calA]

namespace ProjTwistedGlobalSections

/-- Global sections of the `n`th chosen twist of a quasi-coherent module on `Proj calA`,
functorially in the module. -/
noncomputable abbrev twistSectionsFunctor (P : ProjTwistPresentation calA) (n : Int) :
    Scheme.QCoh (Proj calA) ⥤
      ModuleCat (RingedSpace.globalSectionsRing (Proj calA).toRingedSpace) :=
  Scheme.QCoh.inclusion (Proj calA) ⋙ tensorRight (P.actualTwist n) ⋙
    RingedSpace.moduleGlobalSectionsFunctor (Proj calA).toRingedSpace

/-- The canonical identification `F(0) ≅ F` induced by the chosen degree-zero twist
identification and the right unitor. -/
noncomputable def tensorTwistZeroIso
    (P : ProjTwistPresentation calA) (F : (Proj calA).Modules) :
    P.tensorTwist F 0 ≅ F :=
  (Iso.refl F ⊗ᵢ P.twistAlgebra.twist_zero) ≪≫
    (Iso.refl F ⊗ᵢ RingedSpace.unitIsoTensorUnit (Proj calA).toRingedSpace) ≪≫ ρ_ F

/-- The defining factorization of `tensorTwistZeroIso` through the degree-zero twist and the
right unitor. -/
theorem tensorTwistZeroIso_def
    (P : ProjTwistPresentation calA) (F : (Proj calA).Modules) :
    tensorTwistZeroIso calA P F =
      (Iso.refl F ⊗ᵢ P.twistAlgebra.twist_zero) ≪≫
        (Iso.refl F ⊗ᵢ RingedSpace.unitIsoTensorUnit (Proj calA).toRingedSpace) ≪≫ ρ_ F := sorry

/-- The degree-zero twist-section functor is naturally isomorphic to ordinary global sections. -/
noncomputable def twistZeroIso (P : ProjTwistPresentation calA) :
    twistSectionsFunctor calA P 0 ≅
      Scheme.QCoh.inclusion (Proj calA) ⋙
        RingedSpace.moduleGlobalSectionsFunctor (Proj calA).toRingedSpace where
  hom :=
    { app := fun F ↦
        (RingedSpace.moduleGlobalSectionsFunctor (Proj calA).toRingedSpace).map
          (tensorTwistZeroIso calA P ((Scheme.QCoh.inclusion (Proj calA)).obj F)).hom
      naturality := sorry }
  inv :=
    { app := fun F ↦
        (RingedSpace.moduleGlobalSectionsFunctor (Proj calA).toRingedSpace).map
          (tensorTwistZeroIso calA P ((Scheme.QCoh.inclusion (Proj calA)).obj F)).inv
      naturality := sorry }
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The component of `twistZeroIso` is the global-sections map induced by
`tensorTwistZeroIso`. -/
theorem twistZeroIso_hom_app (P : ProjTwistPresentation calA)
    (F : Scheme.QCoh (Proj calA)) :
    (twistZeroIso calA P).hom.app F =
      (RingedSpace.moduleGlobalSectionsFunctor (Proj calA).toRingedSpace).map
        (tensorTwistZeroIso calA P ((Scheme.QCoh.inclusion (Proj calA)).obj F)).hom := sorry

section Counit

variable {C D E : Type v} [Category.{u} C] [Category.{u} D] [Category.{u} E]

/-- The canonical counit associated to a graded associated-sheaf/global-sections adjunction. -/
def adjunctionCounit (associated : C ⥤ D) (twistedSections : D ⥤ C)
    (adjunction : associated ⊣ twistedSections) :
    twistedSections ⋙ associated ⟶ 𝟭 D :=
  adjunction.counit

/-- The component of `adjunctionCounit` is the counit component of the supplied adjunction. -/
theorem counit_app (associated : C ⥤ D) (twistedSections : D ⥤ C)
    (adjunction : associated ⊣ twistedSections) (F : D) :
    (adjunctionCounit associated twistedSections adjunction).app F = adjunction.counit.app F := sorry

/-- The degree-zero section map obtained by applying a degree-zero functor to the adjunction
unit and then identifying the degree-zero part of twisted global sections. -/
def degreeZeroSection (associated : C ⥤ D) (twistedSections : D ⥤ C)
    (degreeZero : C ⥤ E) (globalSections : D ⥤ E)
    (adjunction : associated ⊣ twistedSections)
    (degreeZeroIso : twistedSections ⋙ degreeZero ≅ globalSections) :
    degreeZero ⟶ associated ⋙ globalSections where
  app M := degreeZero.map (adjunction.unit.app M) ≫ degreeZeroIso.hom.app (associated.obj M)
  naturality := sorry

/-- Evaluation of `degreeZeroSection` is application of the degree-zero functor to the unit,
followed by the chosen concrete degree-zero identification. -/
theorem degreeZeroSection_app (associated : C ⥤ D) (twistedSections : D ⥤ C)
    (degreeZero : C ⥤ E) (globalSections : D ⥤ E)
    (adjunction : associated ⊣ twistedSections)
    (degreeZeroIso : twistedSections ⋙ degreeZero ≅ globalSections) (M : C) :
    (degreeZeroSection associated twistedSections degreeZero globalSections adjunction
        degreeZeroIso).app M =
      degreeZero.map (adjunction.unit.app M) ≫
        degreeZeroIso.hom.app (associated.obj M) := sorry

/-- The degree-zero component of the counit is the identity after the canonical identification
of the degree-zero part of twisted global sections. -/
theorem degreeZeroSection_comp_counit (associated : C ⥤ D) (twistedSections : D ⥤ C)
    (degreeZero : C ⥤ E) (globalSections : D ⥤ E)
    (adjunction : associated ⊣ twistedSections)
    (degreeZeroIso : twistedSections ⋙ degreeZero ≅ globalSections) (F : D) :
    (degreeZeroSection associated twistedSections degreeZero globalSections adjunction
          degreeZeroIso).app (twistedSections.obj F) ≫
        globalSections.map ((adjunctionCounit associated twistedSections adjunction).app F) =
      degreeZeroIso.hom.app F := sorry

end Counit

section Proj

variable (calA0 : ℕ → Submodule ℤ A) [GradedAlgebra calA0]

/-- For the actual graded module `⨁ n : ℤ, Γ(Proj calA0, F(n))`, the comparison map
from its associated sheaf to `F` sends a degree-zero global section to that same section
under the canonical identification `F(0) ≅ F`.

The map `e` uses the explicit same-fraction inverse of `CanonicalAlgebra.unitHom` and the
right unitor. The data `C` are specified separately for each `F`; functoriality in `F` is a
separate assertion of 0B5I, beyond this degree-zero formula. -/
theorem counit_degreeZero (F : (Proj calA0).Modules) [F.IsQuasicoherent]
    (C : AlgebraicGeometry.ProjTwistedGlobalSections calA0 F)
    (x : degree calA0 F 0) :
    letI : Module A (carrier calA0 F) := C.moduleAction
    letI : SetLike.GradedSMul calA0 (grading calA0 F) := C.gradedAction
    let e : tensorObj F (Proj.AssociatedModule.twistingSheaf calA0 0) ⟶ F :=
      (𝟙 F ⊗ₘ Proj.AssociatedModule.CanonicalAlgebra.unitInv calA0) ≫
        (𝟙 F ⊗ₘ RingedSpace.unitModuleToTensorUnit (Proj calA0).toRingedSpace) ≫
          (ρ_ F).hom
    (Scheme.Modules.globalSectionsMap C.counit).hom
        (Proj.AssociatedModule.degreeZeroToGlobalSections calA0 (grading calA0 F)
          ⟨DirectSum.lof ℤ ℤ _ 0 x, ⟨x, rfl⟩⟩) =
      (Scheme.Modules.globalSectionsMap e).hom x := sorry

end Proj

end ProjTwistedGlobalSections

end AlgebraicGeometry
