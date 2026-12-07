module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Principal.CohomologyDiagram
public import ReasLib.CategoryTheory.End.Power
public import ReasLib.AlgebraicGeometry.Scheme.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.FlatPullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SequentialInverseSystem
open CategoryTheory.End.Power CategoryTheory.Linear.PrincipalPower
open CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PrincipalCompletion

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

/-- The inverse system whose stage `n` is `H^p(X, F / f ^ (n + 1) F)`, with scalars
restricted along the structure morphism `g : X ⟶ Spec A`. -/
abbrev quotientCohomologySystem
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    SequentialInverseSystem (ModuleCat.{u} A) :=
  quotientSystem
      (Scheme.Hom.globalSectionsMap g f) ((Scheme.Modules.toRingedSpace X).obj F) ⋙
    DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ) ⋙
    FlatPullbackSections.baseSections g ⋙ homology p

/-- Stage `n` of `quotientCohomologySystem g f F p` is the degree-`p` cohomology of
derived global sections of `F / f ^ (n + 1) F`. -/
theorem quotientCohomologySystem_obj
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) (n : ℕ) :
    (quotientCohomologySystem g f F p).obj (op n) =
      (homology p).obj
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            (quotientStage
              (Scheme.Hom.globalSectionsMap g f)
              ((Scheme.Modules.toRingedSpace X).obj F) n))) := rfl

/-- The successor map of `quotientCohomologySystem g f F p` is induced by the canonical
principal-power quotient map. -/
theorem quotientCohomologySystem_stepMap
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) (n : ℕ) :
    (quotientCohomologySystem g f F p).stepMap n =
      (homology p).map
        ((FlatPullbackSections.baseSections g).map
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).map
            (quotientStep
              (Scheme.Hom.globalSectionsMap g f)
              ((Scheme.Modules.toRingedSpace X).obj F) n))) := by
  simp only [SequentialInverseSystem.stepMap, SequentialInverseSystem.transitionMap,
    quotientCohomologySystem, Functor.comp_map, CategoryTheory.Linear.PrincipalPower.quotientSystem,
    Functor.ofOpSequence_map_homOfLE_succ]
  rfl

/-- Cohomology of derived sections, with scalars restricted to the base ring. -/
abbrev sectionsCohomology (g : X ⟶ Spec (CommRingCat.of A)) (p : ℤ) :
    X.toRingedSpace.Modules ⥤ ModuleCat.{u} A :=
  DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ) ⋙
    FlatPullbackSections.baseSections g ⋙ homology p

/-- Cohomology of the canonical projection `F → F / f^(n+1) F`. -/
def quotientProjectionCohomology
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) (n : ℕ) :=
  (sectionsCohomology g p).map
    (cokernel.π (smulPow (Scheme.Hom.globalSectionsMap g f)
      ((Scheme.Modules.toRingedSpace X).obj F) (n + 1)))

/-- The quotient projection on cohomology kills `f^(n+1) H^p(X,F)`. -/
theorem quotientProjectionCohomology_annihilates
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) (n : ℕ) :
    ModuleCat.PrincipalPower.submodule f
        ((sectionsCohomology g p).obj ((Scheme.Modules.toRingedSpace X).obj F)) (n + 1) ≤
      LinearMap.ker (quotientProjectionCohomology g f F p n).hom := sorry

/-- The map `H^p(X,F)/f^(n+1) → H^p(X,F/f^(n+1)F)`, given by quotient descent. -/
def quotientCohomologyStageComparison
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) (n : ℕ) :
    ModuleCat.PrincipalPower.quotientStage f
        ((sectionsCohomology g p).obj ((Scheme.Modules.toRingedSpace X).obj F)) n ⟶
      (quotientCohomologySystem g f F p).obj (op n) :=
  ModuleCat.ofHom <|
    (ModuleCat.PrincipalPower.submodule f
      ((sectionsCohomology g p).obj ((Scheme.Modules.toRingedSpace X).obj F)) (n + 1)).liftQ
      (quotientProjectionCohomology g f F p n).hom
      (quotientProjectionCohomology_annihilates g f F p n)

/-- Quotient descent recovers cohomology of the sheaf quotient projection. -/
@[reassoc]
theorem quotientCohomologyStageComparison_mkQ
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) (n : ℕ) :
    ModuleCat.ofHom (ModuleCat.PrincipalPower.submodule f
        ((sectionsCohomology g p).obj ((Scheme.Modules.toRingedSpace X).obj F))
        (n + 1)).mkQ ≫ quotientCohomologyStageComparison g f F p n =
      quotientProjectionCohomology g f F p n := by
  ext x
  rfl

/-- The quotient-descent maps form a cone over quotient cohomology. -/
theorem quotientCohomologyComparison_naturality
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ)
    {i j : ℕᵒᵖ} (a : i ⟶ j) :
    (limit.π (ModuleCat.PrincipalPower.quotientSystem f
        ((sectionsCohomology g p).obj ((Scheme.Modules.toRingedSpace X).obj F))) i ≫
      quotientCohomologyStageComparison g f F p i.unop) ≫
        (quotientCohomologySystem g f F p).map a =
    limit.π (ModuleCat.PrincipalPower.quotientSystem f
        ((sectionsCohomology g p).obj ((Scheme.Modules.toRingedSpace X).obj F))) j ≫
      quotientCohomologyStageComparison g f F p j.unop := sorry

/-- The ordinary-completion comparison, induced by the canonical sheaf quotient projections.
No comparison diagram or existence theorem is used to define this map. -/
def completionCohomologyComparison
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    topLeft f ((FlatPullbackSections.baseSections g).obj
      ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
        ((Scheme.Modules.toRingedSpace X).obj F))) p ⟶
      limit (quotientCohomologySystem g f F p) :=
  limit.lift _ {
    pt := topLeft f ((FlatPullbackSections.baseSections g).obj
      ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
        ((Scheme.Modules.toRingedSpace X).obj F))) p
    π := {
      app := fun i => limit.π _ i ≫ quotientCohomologyStageComparison g f F p i.unop
      naturality := by
        intro i j a
        change (𝟙 _ ≫ (limit.π (ModuleCat.PrincipalPower.quotientSystem f
          ((sectionsCohomology g p).obj ((Scheme.Modules.toRingedSpace X).obj F))) j ≫
          quotientCohomologyStageComparison g f F p j.unop)) = _
        rw [Category.id_comp]
        exact (quotientCohomologyComparison_naturality g f F p a).symm } }

/-- The ordinary-completion comparison is characterized by its stage projections. -/
@[reassoc]
theorem completionCohomologyComparison_π
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) (n : ℕ) :
    completionCohomologyComparison g f F p ≫
        limit.π (quotientCohomologySystem g f F p) (op n) =
      limit.π (ModuleCat.PrincipalPower.quotientSystem f
        ((sectionsCohomology g p).obj ((Scheme.Modules.toRingedSpace X).obj F))) (op n) ≫
        quotientCohomologyStageComparison g f F p n := by
  apply limit.lift_π

/-- The comparison induced by the projections from the quotient-sheaf limit.
This fixes the upward middle arrow without choosing a cohomology diagram. -/
def quotientLimitCohomologyComparison
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    (homology p).obj
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            (limit (quotientSystem
              (Scheme.Hom.globalSectionsMap g f)
              ((Scheme.Modules.toRingedSpace X).obj F))))) ⟶
      limit (quotientCohomologySystem g f F p) :=
  limit.lift _
    ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ) ⋙
      FlatPullbackSections.baseSections g ⋙ homology p).mapCone
        (limit.cone (quotientSystem
          (Scheme.Hom.globalSectionsMap g f) ((Scheme.Modules.toRingedSpace X).obj F))))

/-- Each component of the comparison is cohomology of the corresponding quotient-limit
projection. -/
@[reassoc]
theorem quotientLimitCohomologyComparison_π
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) (n : ℕ) :
    quotientLimitCohomologyComparison g f F p ≫
        limit.π (quotientCohomologySystem g f F p) (op n) =
      (homology p).map
        ((FlatPullbackSections.baseSections g).map
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).map
            (limit.π (quotientSystem
              (Scheme.Hom.globalSectionsMap g f)
              ((Scheme.Modules.toRingedSpace X).obj F)) (op n)))) := by
  apply limit.lift_π

namespace Canonical

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Derived sections of the original sheaf, over the specified base ring. -/
abbrev sections (g : X ⟶ Spec (CommRingCat.of A)) (F : X.Modules) :=
  (FlatPullbackSections.baseSections g).obj
    ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
      ((Scheme.Modules.toRingedSpace X).obj F))

/-- Derived sections of the actual inverse limit of the quotient sheaves. -/
abbrev limitSections (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) :=
  (FlatPullbackSections.baseSections g).obj
    ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
      (limit (quotientSystem (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))))

/-- The sheaf completion unit is the cone of the actual quotient projections. -/
def quotientLimitUnit (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) :
    ((Scheme.Modules.toRingedSpace X).obj F) ⟶
      limit (quotientSystem (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F)) :=
  limit.lift (CategoryTheory.Linear.PrincipalPower.quotientSystem
    (Scheme.Hom.globalSectionsMap g f) ((Scheme.Modules.toRingedSpace X).obj F)) {
    pt := ((Scheme.Modules.toRingedSpace X).obj F)
    π := NatTrans.ofOpSequence
      (F := (Functor.const ℕᵒᵖ).obj ((Scheme.Modules.toRingedSpace X).obj F))
      (G := CategoryTheory.Linear.PrincipalPower.quotientSystem
        (Scheme.Hom.globalSectionsMap g f) ((Scheme.Modules.toRingedSpace X).obj F))
      (fun n => cokernel.π (smulPow (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F) (n + 1))) (by
        intro n
        change (𝟙 _ ≫ _) = _
        rw [Category.id_comp]
        simpa only [CategoryTheory.Linear.PrincipalPower.quotientSystem,
          Functor.ofOpSequence_map_homOfLE_succ] using
          (quotientStep_comp_π (Scheme.Hom.globalSectionsMap g f)
            ((Scheme.Modules.toRingedSpace X).obj F) n).symm) }

/-- The sheaf completion unit has the prescribed quotient components. -/
@[reassoc]
theorem quotientLimitUnit_π
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (n : ℕ) :
    quotientLimitUnit g f F ≫ limit.π
        (quotientSystem (Scheme.Hom.globalSectionsMap g f)
          ((Scheme.Modules.toRingedSpace X).obj F)) (op n) =
      cokernel.π (smulPow (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F) (n + 1)) := by
  apply limit.lift_π

/-- Under the source's hypotheses, sections of the actual quotient limit are complete.
This is a property of a fixed object, not a choice of a completion model. -/
theorem limitSections_isDerivedComplete
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) [F.IsQuasicoherent]
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) :
    (limitSections g f F).IsDerivedCompleteWithRespectTo (principalIdeal f) := sorry

/-- Extend derived sections of the actual sheaf completion unit through the completion
reflector. The forward comparison is specified before any invertibility assertion. -/
def completionToLimitSections
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) [F.IsQuasicoherent]
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) :
    DerivedCategory.derivedCompletionOf (principalIdeal f) (principalIdeal_fg f)
        (sections g F) ⟶ limitSections g f F :=
  DerivedCategory.DerivedCompletion.lift (principalIdeal f) (principalIdeal_fg f)
    (limitSections_isDerivedComplete g f F hstable)
    ((FlatPullbackSections.baseSections g).map
      ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).map
        (quotientLimitUnit g f F)))

/-- The specified comparison extends exactly the quotient-projection unit. -/
@[reassoc]
theorem unit_completionToLimitSections
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) [F.IsQuasicoherent]
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) :
    DerivedCategory.toDerivedCompletion (principalIdeal f) (principalIdeal_fg f)
        (sections g F) ≫ completionToLimitSections g f F hstable =
      (FlatPullbackSections.baseSections g).map
        ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).map
          (quotientLimitUnit g f F)) :=
  DerivedCategory.DerivedCompletion.toDerivedCompletion_comp_lift _ _ _ _

/-- Stabilization identifies the specified quotient-limit comparison with derived completion.
Only the unique inverse of this fixed morphism is used below (D1). -/
theorem completionToLimitSections_isIso
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) [F.IsQuasicoherent]
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) :
    IsIso (completionToLimitSections g f F hstable) := sorry

/-- The left lower edge is the module Milnor connecting map for cohomology of sections. -/
def leftBottomMap (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    bottomLeft f (sections g F) p ⟶ middleLeft f (sections g F) p :=
  CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram.Canonical.leftBottomMap
    f (sections g F) p

/-- The left upper edge is the canonical map to ordinary completion of cohomology. -/
def leftTopMap (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    middleLeft f (sections g F) p ⟶ topLeft f (sections g F) p :=
  CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram.Canonical.leftTopMap
    f (sections g F) p

/-- The first middle-row edge uses the actual truncation comparison followed by cohomology
of the specified quotient-limit comparison. -/
def middleLeftMap
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) [F.IsQuasicoherent]
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) (p : ℤ) :
    middleLeft f (sections g F) p ⟶ (homology p).obj (limitSections g f F) :=
  CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram.Canonical.middleLeftMap
      f (sections g F) p ≫
    (homology p).map (completionToLimitSections g f F hstable)

/-- The second middle-row edge transports the fixed algebraic comparison along the unique
inverse of the specified quotient-limit comparison. -/
def middleRightMap
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) [F.IsQuasicoherent]
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) (p : ℤ) :
    (homology p).obj (limitSections g f F) ⟶ right f (sections g F) p :=
  letI := completionToLimitSections_isIso g f F hstable
  (homology p).map (inv (completionToLimitSections g f F hstable)) ≫
    CategoryTheory.DerivedCategory.PrincipalPower.CohomologyDiagram.Canonical.middleRightMap
      f (sections g F) p

namespace QuotientKoszul

/-- The original sheaf in degree zero. -/
abbrev single (F : X.Modules) :=
  (CochainComplex.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
    ((Scheme.Modules.toRingedSpace X).obj F)

/-- The specified K-injective replacement of the original sheaf. -/
abbrev replacement (F : X.Modules) :=
  (CochainComplex.KInjectiveResolution.Construction.replacement X.toRingedSpace.Modules).obj
    (single F)

/-- Multiplication by the positive power on the original single complex. -/
def originalPower (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (n : ℕ) :=
  (CochainComplex.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).map
    (smulPow (Scheme.Hom.globalSectionsMap g f) ((Scheme.Modules.toRingedSpace X).obj F) (n + 1))

/-- The principal power acting on the specified replacement. -/
abbrev replacementPower
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (n : ℕ) :=
  smulPow (Scheme.Hom.globalSectionsMap g f) (replacement F) (n + 1)

/-- The replacement augmentation respects the actual principal scalar action. -/
theorem augmentation_square
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (n : ℕ) :
    originalPower g f F n ≫
        (CochainComplex.KInjectiveResolution.Construction.augmentation
          X.toRingedSpace.Modules).app (single F) =
      (CochainComplex.KInjectiveResolution.Construction.augmentation
        X.toRingedSpace.Modules).app (single F) ≫ replacementPower g f F n := by
  simp only [originalPower, replacementPower, smulPow, Functor.map_smul,
    CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

/-- The specified comparison of the original and resolved principal Koszul cones. -/
def replacementComparison
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (n : ℕ) :=
  CochainComplex.mappingCone.map (originalPower g f F n) (replacementPower g f F n)
    ((CochainComplex.KInjectiveResolution.Construction.augmentation
      X.toRingedSpace.Modules).app (single F))
    ((CochainComplex.KInjectiveResolution.Construction.augmentation
      X.toRingedSpace.Modules).app (single F)) (augmentation_square g f F n)

/-- The cone comparison is a quasi-isomorphism because both its augmentation components are.
No assertion about the Koszul-to-quotient map at a single stage is made here. -/
theorem replacementComparison_isIso
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (n : ℕ) :
    IsIso (DerivedCategory.Q.map (replacementComparison g f F n)) := by
  let η := (CochainComplex.KInjectiveResolution.Construction.augmentation
    X.toRingedSpace.Modules).app (single F)
  letI : QuasiIso η :=
    CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso
      X.toRingedSpace.Modules (single F)
  let φ := DerivedCategory.Q.mapTriangle.map
    (CochainComplex.mappingCone.triangleMap (originalPower g f F n)
      (replacementPower g f F n) η η (augmentation_square g f F n))
  exact CategoryTheory.Pretriangulated.isIso₃_of_isIso₁₂ φ
    (DerivedCategory.mappingCone_triangle_distinguished (originalPower g f F n))
    (DerivedCategory.mappingCone_triangle_distinguished (replacementPower g f F n))
    (by change IsIso (DerivedCategory.Q.map η); infer_instance)
    (by change IsIso (DerivedCategory.Q.map η); infer_instance)

/-- Projection from the original principal Koszul cone to the actual quotient sheaf. -/
def toQuotient (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (n : ℕ) :=
  CochainComplex.mappingCone.desc (originalPower g f F n) 0
    ((CochainComplex.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).map
      (cokernel.π (smulPow (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F) (n + 1)))) (by
    rw [originalPower, ← Functor.map_comp, cokernel.condition, Functor.map_zero]
    simp)

/-- The actual principal Koszul cone after ordinary sections of the replacement. -/
abbrev stage (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (n : ℕ) :=
  (FlatPullbackSections.ordinaryCochainSections g).obj
    (CochainComplex.mappingCone (replacementPower g f F n))

/-- The powered cone transition has multiplication by `f` on its source and identity on its
 target, exactly as in the principal Koszul tower. -/
def step (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (n : ℕ) :=
  (FlatPullbackSections.ordinaryCochainSections g).map
    (CochainComplex.mappingCone.map (replacementPower g f F (n + 1))
      (replacementPower g f F n)
      ((Scheme.Hom.globalSectionsMap g f) • 𝟙 (replacement F)) (𝟙 (replacement F)) (by
        rw [Category.comp_id]
        exact (smul_comp_smulPow (Scheme.Hom.globalSectionsMap g f) (replacement F) (n + 1)).symm))

/-- The strict principal Koszul-section tower; no stabilization is needed to define it. -/
abbrev system (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) :
    SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ) :=
  Functor.ofOpSequence (X := fun n => stage g f F n) (step g f F)

/-- The actual resolved Koszul-to-quotient section comparison, using the derived-section
unit and only the inverse of the specified resolution quasi-isomorphism. -/
def stageComparison
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (n : ℕ) :
    DerivedCategory.Q.obj (stage g f F n) ⟶
      (FlatPullbackSections.baseSections g).obj
        ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
          (quotientStage (Scheme.Hom.globalSectionsMap g f)
            ((Scheme.Modules.toRingedSpace X).obj F) n)) :=
  letI := replacementComparison_isIso g f F n
  FlatPullbackSections.ordinaryCochainComparison g
      (CochainComplex.mappingCone (replacementPower g f F n)) ≫
    (FlatPullbackSections.baseSections g).map
      (inv (DerivedCategory.Q.map (replacementComparison g f F n)) ≫
        DerivedCategory.Q.map (toQuotient g f F n))

/-- The actual cone-to-quotient comparisons respect the powered transitions. -/
theorem stageComparison_step
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (n : ℕ) :
    DerivedCategory.Q.map (step g f F n) ≫ stageComparison g f F n =
      stageComparison g f F (n + 1) ≫
        (FlatPullbackSections.baseSections g).map
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).map
            (quotientStep (Scheme.Hom.globalSectionsMap g f)
              ((Scheme.Modules.toRingedSpace X).obj F) n)) := sorry

/-- The cohomology tower comparison induced by the actual Koszul-to-quotient maps. -/
def cohomologyComparison
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    system g f F ⋙ DerivedCategory.Q ⋙ homology p ⟶ quotientCohomologySystem g f F p :=
  NatTrans.ofOpSequence (fun n => (homology p).map (stageComparison g f F n)) (by
    intro n
    simp only [system, Functor.comp_map, CategoryTheory.Linear.PrincipalPower.quotientSystem,
      Functor.ofOpSequence_map_homOfLE_succ]
    change (homology p).map _ ≫ (homology p).map _ =
      (homology p).map _ ≫ (homology p).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (homology p).map (stageComparison_step g f F n))

/-- Kernel stabilization gives an isomorphism on the limits of the cohomology towers,
via the pro-zero kernel tower, rather than an isomorphism at each stage. -/
theorem limitComparison_isIso
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules)
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) (p : ℤ) :
    IsIso (limMap (cohomologyComparison g f F p)) := sorry

/-- The same specified pro-comparison induces an isomorphism on Milnor cokernels. -/
theorem firstDerivedLimitComparison_isIso
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules)
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) (p : ℤ) :
    IsIso (firstDerivedLimitMap (cohomologyComparison g f F p)) := sorry

/-- The cone triangle is mapped through ordinary sections, where shift compatibility is
specified by the ordinary cochain functor. -/
def triangle (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (n : ℕ) :=
  (DerivedCategory.Q : CochainComplex (ModuleCat.{u} A) ℤ ⥤
    DerivedCategory (ModuleCat.{u} A)).mapTriangle.obj
      ((FlatPullbackSections.ordinaryCochainSections g).mapTriangle.obj
        (CochainComplex.mappingCone.triangle (replacementPower g f F n)))

/-- The actual Koszul connecting map, followed by the specified comparison with sections. -/
def stageConnecting
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) (n : ℕ) :
    (homology p).obj (DerivedCategory.Q.obj (stage g f F n)) ⟶
      (homology (p + 1)).obj (sections g F) :=
  DerivedCategory.HomologySequence.δ (triangle g f F n) p (p + 1) rfl ≫
    (homology (p + 1)).map (FlatPullbackSections.baseCochainComparison g (single F))

/-- The cone connecting map is killed by the corresponding power of the base scalar. -/
theorem stageConnecting_mem_torsion
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) (n : ℕ)
    (x : (homology p).obj (DerivedCategory.Q.obj (stage g f F n))) :
    stageConnecting g f F p n x ∈
      ModuleCat.PrincipalPower.torsionSubmodule f ((homology (p + 1)).obj (sections g F))
        (n + 1) := sorry

/-- Restrict the specified connecting homomorphism to its power-torsion codomain. -/
def stageToTorsion
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) (n : ℕ) :=
  ModuleCat.ofHom <| LinearMap.codRestrict
    (ModuleCat.PrincipalPower.torsionSubmodule f ((homology (p + 1)).obj (sections g F))
      (n + 1)) (stageConnecting g f F p n).hom (stageConnecting_mem_torsion g f F p n)

/-- The torsion-valued stage map is the specified Koszul connecting map on elements. -/
@[simp]
theorem stageToTorsion_val
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) (n : ℕ)
    (x : (homology p).obj (DerivedCategory.Q.obj (stage g f F n))) :
    (stageToTorsion g f F p n x).val = stageConnecting g f F p n x := rfl

/-- The actual connecting maps respect the multiplication-by-`f` torsion transitions. -/
theorem stageToTorsion_step
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) (n : ℕ) :
    (homology p).map (DerivedCategory.Q.map (step g f F n)) ≫ stageToTorsion g f F p n =
      stageToTorsion g f F p (n + 1) ≫
        ModuleCat.PrincipalPower.torsionStep f ((homology (p + 1)).obj (sections g F)) n := sorry

/-- The actual principal Koszul boundaries form the comparison to the torsion tower. -/
def toTorsionSystem
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    system g f F ⋙ DerivedCategory.Q ⋙ homology p ⟶
      ModuleCat.PrincipalPower.torsionSystem f ((homology (p + 1)).obj (sections g F)) :=
  NatTrans.ofOpSequence (stageToTorsion g f F p) (by
    intro n
    simpa only [Functor.comp_map, system, Functor.ofOpSequence_map_homOfLE_succ,
      ModuleCat.PrincipalPower.torsionSystem] using stageToTorsion_step g f F p n)

end QuotientKoszul

/-- The top-right edge is induced by the Koszul connecting maps after reversing only the
specified pro-comparison on inverse limits. -/
def topRightMap
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules)
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) (p : ℤ) :
    limit (quotientCohomologySystem g f F p) ⟶ right f (sections g F) p :=
  letI := QuotientKoszul.limitComparison_isIso g f F hstable p
  inv (limMap (QuotientKoszul.cohomologyComparison g f F p)) ≫
    limMap (QuotientKoszul.toTorsionSystem g f F p)

/-- The top-right edge recovers the prescribed connecting map after the fixed forward
Koszul-to-quotient comparison. -/
@[reassoc]
theorem limitComparison_topRightMap
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules)
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) (p : ℤ) :
    limMap (QuotientKoszul.cohomologyComparison g f F p) ≫ topRightMap g f F hstable p =
      limMap (QuotientKoszul.toTorsionSystem g f F p) := by
  letI := QuotientKoszul.limitComparison_isIso g f F hstable p
  simp only [topRightMap, IsIso.hom_inv_id_assoc]

/-- The forward bottom comparison is fixed first: from the actual quotient tower to the
torsion tower, via the specified Koszul pro-comparison and connecting homomorphisms. -/
def errorTermMap
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules)
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) (p : ℤ) :
    firstDerivedLimit (quotientCohomologySystem g f F (p - 1)) ⟶
      bottomLeft f (sections g F) p := by
  letI := QuotientKoszul.firstDerivedLimitComparison_isIso g f F hstable (p - 1)
  exact inv (firstDerivedLimitMap (QuotientKoszul.cohomologyComparison g f F (p - 1))) ≫
    (by simpa only [sub_add_cancel] using
      firstDerivedLimitMap (QuotientKoszul.toTorsionSystem g f F (p - 1)))

/-- The quotient portion of the Koszul stage sequence has surjective transitions, so the
fixed forward error-term comparison is invertible. -/
theorem errorTermMap_isIso
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules)
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) (p : ℤ) :
    IsIso (errorTermMap g f F hstable p) := sorry

/-- The bottom isomorphism is the unique inverse of the specified quotient-to-torsion
comparison, as permitted by D1. -/
def bottomIso
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules)
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) (p : ℤ) :
    bottomLeft f (sections g F) p ≅
      firstDerivedLimit (quotientCohomologySystem g f F (p - 1)) :=
  letI := errorTermMap_isIso g f F hstable p
  (asIso (errorTermMap g f F hstable p)).symm

/-- The inverse direction of the bottom isomorphism is the prescribed forward comparison. -/
@[simp]
theorem bottomIso_inv
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules)
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) (p : ℤ) :
    (bottomIso g f F hstable p).inv = errorTermMap g f F hstable p := rfl

namespace QuotientMilnor

/-- The strict complex tower obtained from the actual sheaf quotients. -/
abbrev system (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) :
    SequentialInverseSystem (CochainComplex (ModuleCat.{u} A) ℤ) :=
  quotientSystem (Scheme.Hom.globalSectionsMap g f) ((Scheme.Modules.toRingedSpace X).obj F) ⋙
    CochainComplex.singleFunctor X.toRingedSpace.Modules (0 : ℤ) ⋙
    FlatPullbackSections.baseCochainSections g

/-- The strict model is compared to the actual quotient-section tower by the specified
K-injective section-unit maps. -/
def cohomologyComparison
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    system g f F ⋙ DerivedCategory.Q ⋙ homology p ⟶ quotientCohomologySystem g f F p :=
  NatTrans.ofOpSequence
    (fun n => (homology p).map (FlatPullbackSections.baseCochainComparison g
      ((CochainComplex.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
        (quotientStage (Scheme.Hom.globalSectionsMap g f)
          ((Scheme.Modules.toRingedSpace X).obj F) n)))) (by
    intro n
    simp only [system, Functor.comp_map, CategoryTheory.Linear.PrincipalPower.quotientSystem,
      Functor.ofOpSequence_map_homOfLE_succ]
    change (homology p).map _ ≫ (homology p).map _ =
      (homology p).map _ ≫ (homology p).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (homology p).map
      (FlatPullbackSections.baseCochainComparison_naturality g
        ((CochainComplex.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).map
          (quotientStep (Scheme.Hom.globalSectionsMap g f)
            ((Scheme.Modules.toRingedSpace X).obj F) n))))

/-- The comparison is invertible at every stage, independently of kernel stabilization. -/
theorem cohomologyComparison_isIso
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    IsIso (cohomologyComparison g f F p) := by
  haveI : ∀ n, IsIso ((cohomologyComparison g f F p).app n) := by
    intro n
    letI := FlatPullbackSections.baseCochainComparison_isIso g
      ((CochainComplex.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
        (quotientStage (Scheme.Hom.globalSectionsMap g f)
          ((Scheme.Modules.toRingedSpace X).obj F) n.unop))
    change IsIso ((homology p).map _)
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The strict model of sections of the ordinary sheaf limit. -/
abbrev limitComplex (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) :=
  (FlatPullbackSections.baseCochainSections g).obj
    ((CochainComplex.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
      (limit (quotientSystem (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))))

/-- Apply the strict section functor to each ordinary-limit projection. -/
def toProduct (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) :
    limitComplex g f F ⟶ ∏ᶜ (system g f F).family :=
  Pi.lift fun n => (FlatPullbackSections.baseCochainSections g).map
    ((CochainComplex.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).map
      (limit.π (quotientSystem (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F)) (op n)))

/-- The strict cone of ordinary-limit projections is killed by the Milnor difference. -/
theorem toProduct_difference
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) :
    toProduct g f F ≫ (system g f F).milnorDifferenceMap = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, derivedLimitDifferenceMap_comp_π]
  simp only [Preadditive.comp_sub, ← Category.assoc, toProduct, Pi.lift_π, zero_comp]
  let Q := quotientSystem (Scheme.Hom.globalSectionsMap g f)
    ((Scheme.Modules.toRingedSpace X).obj F)
  let H := CochainComplex.singleFunctor X.toRingedSpace.Modules (0 : ℤ) ⋙
    FlatPullbackSections.baseCochainSections g
  change H.map (limit.π Q (op n)) -
    H.map (limit.π Q (op (n + 1))) ≫ H.map (Q.map (homOfLE (Nat.le_succ n)).op) = 0
  rw [← Functor.map_comp, limit.w, sub_self]

/-- The actual mapping-cocone model of the derived quotient-section limit. -/
abbrev obj (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) :=
  DerivedCategory.Q.obj (CochainComplex.mappingCocone (system g f F).milnorDifferenceMap)

/-- The forward comparison from ordinary-limit sections is specified by the cone of its
actual projections, with zero nullhomotopy. -/
def ordinaryLimitComparison
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) :
    DerivedCategory.Q.obj (limitComplex g f F) ⟶ obj g f F :=
  DerivedCategory.Q.map (CochainComplex.mappingCocone.lift (system g f F).milnorDifferenceMap
    (toProduct g f F) 0 (by rw [toProduct_difference]; simp))

/-- Quasi-coherence of the quotient tower identifies ordinary-limit sections
with this specified derived quotient-section limit (Stacks `0EI8`). Only its unique inverse is used (D1). -/
theorem ordinaryLimitComparison_isIso
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) [F.IsQuasicoherent] :
    IsIso (ordinaryLimitComparison g f F) := sorry

/-- The actual localized mapping-cocone triangle of the strict quotient-section tower. -/
def triangle (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) :=
  (DerivedCategory.Q : CochainComplex (ModuleCat.{u} A) ℤ ⥤
    DerivedCategory (ModuleCat.{u} A)).mapTriangle.obj
      (CochainComplex.mappingCocone.triangle (system g f F).milnorDifferenceMap)

/-- The connecting map is the boundary of the actual mapping-cocone triangle. -/
def connectingFromProduct
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    ∏ᶜ SequentialInverseSystem.family (system g f F ⋙ DerivedCategory.Q ⋙ homology (p - 1)) ⟶
      (homology p).obj (obj g f F) :=
  inv (DerivedCategory.Product.homologyProductComparison (p - 1) (system g f F).family) ≫
    DerivedCategory.HomologySequence.δ (triangle g f F) (p - 1) p (by omega)

/-- The specified product comparison intertwines the strict and cohomological Milnor
differences, as can be checked on each product projection. -/
theorem homologyProductComparison_difference
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    (homology (p - 1)).map (DerivedCategory.Q.map (system g f F).milnorDifferenceMap) ≫
        DerivedCategory.Product.homologyProductComparison (p - 1) (system g f F).family =
      DerivedCategory.Product.homologyProductComparison (p - 1) (system g f F).family ≫
        SequentialInverseSystem.milnorDifferenceMap
          (system g f F ⋙ DerivedCategory.Q ⋙ homology (p - 1)) := by
  let H := homology (A := A) (p - 1)
  let S := system g f F
  let T : SequentialInverseSystem (ModuleCat.{u} A) := S ⋙ DerivedCategory.Q ⋙ H
  let e : H.obj (DerivedCategory.Q.obj (∏ᶜ S.family)) ⟶ ∏ᶜ T.family :=
    DerivedCategory.Product.homologyProductComparison (p - 1) S.family
  have heπ (n : ℕ) :
      e ≫ Pi.π T.family n = H.map (DerivedCategory.Q.map (Pi.π S.family n)) := by
    apply Pi.lift_π
  change H.map (DerivedCategory.Q.map S.milnorDifferenceMap) ≫ e = e ≫ T.milnorDifferenceMap
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, heπ, ← Functor.map_comp, ← Functor.map_comp,
    SequentialInverseSystem.milnorDifferenceMap_comp_π,
    Functor.map_sub, Functor.map_sub, Functor.map_comp, Functor.map_comp,
    Category.assoc, SequentialInverseSystem.milnorDifferenceMap_comp_π,
    Preadditive.comp_sub, heπ, ← Category.assoc, heπ]
  rfl

/-- The connecting map kills the cohomological Milnor difference and hence descends to R¹. -/
theorem difference_connectingFromProduct
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    SequentialInverseSystem.milnorDifferenceMap
        (system g f F ⋙ DerivedCategory.Q ⋙ homology (p - 1)) ≫
      connectingFromProduct g f F p = 0 := by
  let e := DerivedCategory.Product.homologyProductComparison (p - 1) (system g f F).family
  have hd := homologyProductComparison_difference g f F p
  change (homology (p - 1)).map
      (DerivedCategory.Q.map (system g f F).milnorDifferenceMap) ≫ e =
    e ≫ SequentialInverseSystem.milnorDifferenceMap
      (system g f F ⋙ DerivedCategory.Q ⋙ homology (p - 1)) at hd
  apply (cancel_epi e).1
  dsimp only [connectingFromProduct]
  rw [Limits.comp_zero, ← Category.assoc, ← hd, Category.assoc,
    IsIso.hom_inv_id_assoc]
  exact DerivedCategory.HomologySequence.comp_δ (triangle g f F)
    (DerivedCategory.mappingCocone_triangle_distinguished (system g f F).milnorDifferenceMap)
    (p - 1) p (by omega)

/-- Cokernel descent of the specified quotient-tower Milnor connecting map. -/
def fromFirstDerivedLimit
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    firstDerivedLimit (system g f F ⋙ DerivedCategory.Q ⋙ homology (p - 1)) ⟶
      (homology p).obj (obj g f F) :=
  cokernel.desc _ (connectingFromProduct g f F p)
    (difference_connectingFromProduct g f F p)

/-- Calculation on the canonical Milnor cokernel projection. -/
@[reassoc]
theorem fromFirstDerivedLimit_π
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) (p : ℤ) :
    DerivedLimit.R1.π (system g f F ⋙ DerivedCategory.Q ⋙ homology (p - 1)) ≫
        fromFirstDerivedLimit g f F p = connectingFromProduct g f F p := by
  apply cokernel.π_desc

end QuotientMilnor

/-- The lower middle-column arrow uses the actual quotient-section Milnor boundary and the
specified comparison from sections of the ordinary sheaf limit. -/
def middleBottomMap
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) [F.IsQuasicoherent] (p : ℤ) :
    firstDerivedLimit (quotientCohomologySystem g f F (p - 1)) ⟶
      (homology p).obj (limitSections g f F) :=
  letI := QuotientMilnor.cohomologyComparison_isIso g f F (p - 1)
  letI := QuotientMilnor.ordinaryLimitComparison_isIso g f F
  inv (DerivedLimit.R1.functor.map (QuotientMilnor.cohomologyComparison g f F (p - 1))) ≫
    QuotientMilnor.fromFirstDerivedLimit g f F p ≫
      (homology p).map (inv (QuotientMilnor.ordinaryLimitComparison g f F)) ≫
        (homology p).map (FlatPullbackSections.baseCochainComparison g
          ((CochainComplex.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            (limit (quotientSystem (Scheme.Hom.globalSectionsMap g f)
              ((Scheme.Modules.toRingedSpace X).obj F)))))

end Canonical

/-- The cohomology diagram comparing ordinary completion, derived completion, and cohomology of
the inverse limit of the quotient sheaves, with upward columns from the first-derived-limit
terms. The top-left and upward middle arrows are induced by quotient projections. -/
structure CohomologyDiagram
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) [F.IsQuasicoherent]
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) (p : ℤ) where
  /-- The first map in the ordinary-completion row. -/
  topLeftMap :
    topLeft f
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            ((Scheme.Modules.toRingedSpace X).obj F))) p ⟶
      limit (quotientCohomologySystem g f F p)
  /-- The top-left arrow is induced by the canonical quotient projections. -/
  topLeftMap_eq : topLeftMap = completionCohomologyComparison g f F p
  /-- The second map in the ordinary-completion row. -/
  topRightMap :
    limit (quotientCohomologySystem g f F p) ⟶
      right f
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            ((Scheme.Modules.toRingedSpace X).obj F))) p
  /-- The top-right arrow is induced by the canonical Koszul connecting maps. -/
  topRightMap_eq : topRightMap = Canonical.topRightMap g f F hstable p
  /-- The top-row composite vanishes. -/
  topRowZero : topLeftMap ≫ topRightMap = 0
  /-- The first map in the derived-completion row. -/
  middleLeftMap :
    middleLeft f
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            ((Scheme.Modules.toRingedSpace X).obj F))) p ⟶
      (homology p).obj
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            (limit (quotientSystem
              (Scheme.Hom.globalSectionsMap g f)
              ((Scheme.Modules.toRingedSpace X).obj F)))))
  /-- The first middle-row arrow is the prescribed canonical comparison. -/
  middleLeftMap_eq : middleLeftMap = Canonical.middleLeftMap g f F hstable p
  /-- The second map in the derived-completion row. -/
  middleRightMap :
      (homology p).obj
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            (limit (quotientSystem
              (Scheme.Hom.globalSectionsMap g f)
              ((Scheme.Modules.toRingedSpace X).obj F))))) ⟶
      right f
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            ((Scheme.Modules.toRingedSpace X).obj F))) p
  /-- The second middle-row arrow is the prescribed canonical comparison. -/
  middleRightMap_eq : middleRightMap = Canonical.middleRightMap g f F hstable p
  /-- The middle-row composite vanishes. -/
  middleRowZero : middleLeftMap ≫ middleRightMap = 0
  /-- The upward map from the left error term to derived completion of cohomology. -/
  leftBottomMap :
    bottomLeft f
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            ((Scheme.Modules.toRingedSpace X).obj F))) p ⟶
      middleLeft f
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            ((Scheme.Modules.toRingedSpace X).obj F))) p
  /-- The left lower arrow is the prescribed canonical Milnor comparison. -/
  leftBottomMap_eq : leftBottomMap = Canonical.leftBottomMap g f F p
  /-- The upward map from derived completion of cohomology to ordinary completion. -/
  leftTopMap :
    middleLeft f
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            ((Scheme.Modules.toRingedSpace X).obj F))) p ⟶
      topLeft f
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            ((Scheme.Modules.toRingedSpace X).obj F))) p
  /-- The left upper arrow is the prescribed canonical completion comparison. -/
  leftTopMap_eq : leftTopMap = Canonical.leftTopMap g f F p
  /-- The left-column composite vanishes. -/
  leftColumnZero : leftBottomMap ≫ leftTopMap = 0
  /-- The upward map from the quotient-tower error term to cohomology of the sheaf limit. -/
  middleBottomMap :
    firstDerivedLimit (quotientCohomologySystem g f F (p - 1)) ⟶
      (homology p).obj
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            (limit (quotientSystem
              (Scheme.Hom.globalSectionsMap g f)
              ((Scheme.Modules.toRingedSpace X).obj F)))))
  /-- The lower middle arrow is the prescribed quotient-section Milnor comparison. -/
  middleBottomMap_eq : middleBottomMap = Canonical.middleBottomMap g f F p
  /-- The upward map from cohomology of the sheaf limit to the limit of quotient cohomology. -/
  middleTopMap :
    (homology p).obj
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            (limit (quotientSystem
              (Scheme.Hom.globalSectionsMap g f)
              ((Scheme.Modules.toRingedSpace X).obj F))))) ⟶
      limit (quotientCohomologySystem g f F p)
  /-- The upward comparison is induced by the canonical quotient-limit projections. -/
  middleTopMap_eq : middleTopMap = quotientLimitCohomologyComparison g f F p
  /-- The middle-column composite vanishes. -/
  middleColumnZero : middleBottomMap ≫ middleTopMap = 0
  /-- An isomorphism between the two first-derived-limit error terms. -/
  bottomIso :
    bottomLeft f
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            ((Scheme.Modules.toRingedSpace X).obj F))) p ≅
      firstDerivedLimit (quotientCohomologySystem g f F (p - 1))
  /-- The bottom isomorphism is the prescribed inverse of the error comparison. -/
  bottomIso_eq : bottomIso = Canonical.bottomIso g f F hstable p
  /-- The top row is short exact. -/
  topRowShortExact :
    (ShortComplex.mk topLeftMap topRightMap topRowZero).ShortExact
  /-- The middle row is short exact. -/
  middleRowShortExact :
    (ShortComplex.mk middleLeftMap middleRightMap middleRowZero).ShortExact
  /-- The upward left column is short exact. -/
  leftColumnShortExact :
    (ShortComplex.mk leftBottomMap leftTopMap leftColumnZero).ShortExact
  /-- The upward middle column is short exact. -/
  middleColumnShortExact :
    (ShortComplex.mk middleBottomMap middleTopMap middleColumnZero).ShortExact
  /-- The square between the two middle rows and the top rows commutes on the left. -/
  leftTopSquare : CommSq middleLeftMap leftTopMap middleTopMap topLeftMap
  /-- The square between the two middle rows and the top rows commutes on the right. -/
  rightTopSquare :
    CommSq middleRightMap middleTopMap
      (𝟙 (right f
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            ((Scheme.Modules.toRingedSpace X).obj F))) p)) topRightMap
  /-- The bottom square commutes through the chosen isomorphism. -/
  bottomSquare : CommSq bottomIso.hom leftBottomMap middleBottomMap middleLeftMap

namespace CohomologyDiagram

/-- Build the cohomology diagram from its row maps, upward column maps, bottom isomorphism,
exactness witnesses, commutative squares, and the prescribed quotient-induced comparisons. -/
def ofMaps
    {g : X ⟶ Spec (CommRingCat.of A)} {f : A} {F : X.Modules} [F.IsQuasicoherent]
    {hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))} {p : ℤ}
    (topLeftMap :
      topLeft f
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              ((Scheme.Modules.toRingedSpace X).obj F))) p ⟶
        limit (quotientCohomologySystem g f F p))
    (topRightMap :
      limit (quotientCohomologySystem g f F p) ⟶
        right f
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              ((Scheme.Modules.toRingedSpace X).obj F))) p)
    (topRightMap_eq : topRightMap = Canonical.topRightMap g f F hstable p)
    (topLeftMap_eq : topLeftMap = completionCohomologyComparison g f F p)
    (topRowZero : topLeftMap ≫ topRightMap = 0)
    (middleLeftMap :
      middleLeft f
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              ((Scheme.Modules.toRingedSpace X).obj F))) p ⟶
        (homology p).obj
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              (limit (quotientSystem
                (Scheme.Hom.globalSectionsMap g f)
                ((Scheme.Modules.toRingedSpace X).obj F))))))
    (middleLeftMap_eq : middleLeftMap = Canonical.middleLeftMap g f F hstable p)
    (middleRightMap :
      (homology p).obj
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              (limit (quotientSystem
                (Scheme.Hom.globalSectionsMap g f)
                ((Scheme.Modules.toRingedSpace X).obj F))))) ⟶
        right f
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              ((Scheme.Modules.toRingedSpace X).obj F))) p)
    (middleRightMap_eq : middleRightMap = Canonical.middleRightMap g f F hstable p)
    (middleRowZero : middleLeftMap ≫ middleRightMap = 0)
    (leftBottomMap :
      bottomLeft f
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              ((Scheme.Modules.toRingedSpace X).obj F))) p ⟶
        middleLeft f
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              ((Scheme.Modules.toRingedSpace X).obj F))) p)
    (leftBottomMap_eq : leftBottomMap = Canonical.leftBottomMap g f F p)
    (leftTopMap :
      middleLeft f
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              ((Scheme.Modules.toRingedSpace X).obj F))) p ⟶
        topLeft f
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              ((Scheme.Modules.toRingedSpace X).obj F))) p)
    (leftTopMap_eq : leftTopMap = Canonical.leftTopMap g f F p)
    (leftColumnZero : leftBottomMap ≫ leftTopMap = 0)
    (middleBottomMap :
      firstDerivedLimit (quotientCohomologySystem g f F (p - 1)) ⟶
        (homology p).obj
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            (limit (quotientSystem
              (Scheme.Hom.globalSectionsMap g f)
              ((Scheme.Modules.toRingedSpace X).obj F))))))
    (middleBottomMap_eq : middleBottomMap = Canonical.middleBottomMap g f F p)
    (middleTopMap :
      (homology p).obj
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              (limit (quotientSystem
                (Scheme.Hom.globalSectionsMap g f)
                ((Scheme.Modules.toRingedSpace X).obj F))))) ⟶
        limit (quotientCohomologySystem g f F p))
    (middleTopMap_eq : middleTopMap = quotientLimitCohomologyComparison g f F p)
    (middleColumnZero : middleBottomMap ≫ middleTopMap = 0)
    (bottomIso :
      bottomLeft f
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              ((Scheme.Modules.toRingedSpace X).obj F))) p ≅
        firstDerivedLimit (quotientCohomologySystem g f F (p - 1)))
    (bottomIso_eq : bottomIso = Canonical.bottomIso g f F hstable p)
    (topRowShortExact :
      (ShortComplex.mk topLeftMap topRightMap topRowZero).ShortExact)
    (middleRowShortExact :
      (ShortComplex.mk middleLeftMap middleRightMap middleRowZero).ShortExact)
    (leftColumnShortExact :
      (ShortComplex.mk leftBottomMap leftTopMap leftColumnZero).ShortExact)
    (middleColumnShortExact :
      (ShortComplex.mk middleBottomMap middleTopMap middleColumnZero).ShortExact)
    (leftTopSquare : CommSq middleLeftMap leftTopMap middleTopMap topLeftMap)
    (rightTopSquare :
      CommSq middleRightMap middleTopMap
        (𝟙 (right f
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              ((Scheme.Modules.toRingedSpace X).obj F))) p)) topRightMap)
    (bottomSquare : CommSq bottomIso.hom leftBottomMap middleBottomMap middleLeftMap) :
    CohomologyDiagram g f F hstable p where
  topLeftMap := topLeftMap
  topLeftMap_eq := topLeftMap_eq
  topRightMap := topRightMap
  topRightMap_eq := topRightMap_eq
  topRowZero := topRowZero
  middleLeftMap := middleLeftMap
  middleLeftMap_eq := middleLeftMap_eq
  middleRightMap := middleRightMap
  middleRightMap_eq := middleRightMap_eq
  middleRowZero := middleRowZero
  leftBottomMap := leftBottomMap
  leftBottomMap_eq := leftBottomMap_eq
  leftTopMap := leftTopMap
  leftTopMap_eq := leftTopMap_eq
  leftColumnZero := leftColumnZero
  middleBottomMap := middleBottomMap
  middleBottomMap_eq := middleBottomMap_eq
  middleTopMap := middleTopMap
  middleTopMap_eq := middleTopMap_eq
  middleColumnZero := middleColumnZero
  bottomIso := bottomIso
  bottomIso_eq := bottomIso_eq
  topRowShortExact := topRowShortExact
  middleRowShortExact := middleRowShortExact
  leftColumnShortExact := leftColumnShortExact
  middleColumnShortExact := middleColumnShortExact
  leftTopSquare := leftTopSquare
  rightTopSquare := rightTopSquare
  bottomSquare := bottomSquare

/-- Both rows in the cohomology diagram are short exact. -/
theorem rowsShortExact {g : X ⟶ Spec (CommRingCat.of A)} {f : A} {F : X.Modules}
    [F.IsQuasicoherent]
    {hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))} {p : ℤ}
    (D : CohomologyDiagram g f F hstable p) :
    (ShortComplex.mk D.topLeftMap D.topRightMap D.topRowZero).ShortExact ∧
      (ShortComplex.mk D.middleLeftMap D.middleRightMap D.middleRowZero).ShortExact :=
  ⟨D.topRowShortExact, D.middleRowShortExact⟩

/-- Both upward columns in the cohomology diagram are short exact. -/
theorem columnsShortExact {g : X ⟶ Spec (CommRingCat.of A)} {f : A} {F : X.Modules}
    [F.IsQuasicoherent]
    {hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))} {p : ℤ}
    (D : CohomologyDiagram g f F hstable p) :
    (ShortComplex.mk D.leftBottomMap D.leftTopMap D.leftColumnZero).ShortExact ∧
      (ShortComplex.mk D.middleBottomMap D.middleTopMap D.middleColumnZero).ShortExact :=
  ⟨D.leftColumnShortExact, D.middleColumnShortExact⟩

/-- The two upper squares commute, using the identity on the common Tate term. -/
theorem topSquares {g : X ⟶ Spec (CommRingCat.of A)} {f : A} {F : X.Modules}
    [F.IsQuasicoherent]
    {hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))} {p : ℤ}
    (D : CohomologyDiagram g f F hstable p) :
    CommSq D.middleLeftMap D.leftTopMap D.middleTopMap D.topLeftMap ∧
      CommSq D.middleRightMap D.middleTopMap
        (𝟙 (right f
          ((FlatPullbackSections.baseSections g).obj
            ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
              ((Scheme.Modules.toRingedSpace X).obj F))) p)) D.topRightMap :=
  ⟨D.leftTopSquare, D.rightTopSquare⟩

end CohomologyDiagram

/-- If the kernels of the positive powers of multiplication by `f` on `F` stabilize, derived
global sections of the inverse limit of `F / f ^ n F` are isomorphic to the principal derived
completion of `RΓ(X, F)` over `A`. -/
theorem derivedSectionsLimit_isomorphic_derivedCompletion
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) [F.IsQuasicoherent]
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) :
    IsIsomorphic
      ((FlatPullbackSections.baseSections g).obj
        ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
          (limit (quotientSystem
            (Scheme.Hom.globalSectionsMap g f)
            ((Scheme.Modules.toRingedSpace X).obj F)))))
      (DerivedCategory.derivedCompletionOf (principalIdeal f) (principalIdeal_fg f)
        ((FlatPullbackSections.baseSections g).obj
          ((DerivedCategory.singleFunctor X.toRingedSpace.Modules (0 : ℤ)).obj
            ((Scheme.Modules.toRingedSpace X).obj F)))) := sorry

/-- In every degree `p`, the completion row, the cohomology row, and the two upward Milnor
columns form a commutative diagram with exact rows and columns. -/
theorem existsCohomologyDiagram
    (g : X ⟶ Spec (CommRingCat.of A)) (f : A) (F : X.Modules) [F.IsQuasicoherent]
    (hstable : kernelStabilizes
      (RingedSpace.globalSectionMul (Scheme.Hom.globalSectionsMap g f)
        ((Scheme.Modules.toRingedSpace X).obj F))) (p : ℤ) :
    Nonempty (CohomologyDiagram g f F hstable p) := sorry

end AlgebraicGeometry.Scheme.PrincipalCompletion
