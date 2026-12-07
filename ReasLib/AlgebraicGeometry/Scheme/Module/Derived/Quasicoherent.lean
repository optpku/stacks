module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Coherator
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory

/-!
# Derived Functors for Quasicoherent Modules

This module defines the unbounded right-derived coherator and quasicoherent pushforward using
K-injective resolutions, together with their canonical comparison units and universal-property
instances.
-/

@[expose] public section

open CategoryTheory
open ComplexShape
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh.Derived

/-- Quasicoherent modules use their standard derived category. -/
instance hasDerivedCategory (X : Scheme.{u}) : HasDerivedCategory (QCoh X) :=
  HasDerivedCategory.standard (QCoh X)

/-- The proved generator and exact filtered colimits of ambient module sheaves.
Pin this owner rather than the larger-universe existence instance. -/
theorem ambientModulesGrothendieck (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u} X.Modules :=
  SheafOfModules.isGrothendieckAbelian X.ringCatSheaf

/-- The K-injective right-derived coherator from derived module sheaves to derived
quasicoherent modules. -/
noncomputable abbrev coherator (X : Scheme.{u}) :
    DerivedCategory X.Modules ⥤ DerivedCategory (QCoh X) :=
  letI := ambientModulesGrothendieck X
  Functor.KInjectiveModel.derived.{u} (QCoh.coherator X)

/-- The cochain-level comparison unit for the right-derived coherator. -/
noncomputable abbrev coheratorUnit (X : Scheme.{u}) :
    (QCoh.coherator X).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex (QCoh X) ℤ ⥤ DerivedCategory (QCoh X)) ⟶
      (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules) ⋙
        coherator X :=
  letI := ambientModulesGrothendieck X
  Functor.KInjectiveModel.unit.{u} (QCoh.coherator X)

/-- The derived coherator satisfies the universal property of a right-derived functor. -/
instance coheratorIsRightDerived (X : Scheme.{u}) :
    (coherator X).IsRightDerivedFunctor (coheratorUnit X)
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) :=
  letI := ambientModulesGrothendieck X
  Functor.KInjectiveModel.isRightDerived (QCoh.coherator X)

/-- The Noetherian derived coherator evaluates the explicit affine-cover
coherator on the specified ambient K-injective replacement and localizes it.
Neither the general adjoint-existence instance nor an equivalence preimage is used. -/
noncomputable def noetherianCoherator (X : Scheme.{u}) [IsNoetherian X] :
    DerivedCategory X.Modules ⥤ DerivedCategory (QCoh X) :=
  letI := ambientModulesGrothendieck X
  Functor.KInjectiveModel.derived.{u} (QCoh.noetherianCoherator X)

/-- The actual cochain comparison is application of the explicit coherator
to the specified ambient resolution augmentation. -/
noncomputable def noetherianCoheratorUnit (X : Scheme.{u}) [IsNoetherian X] :
    (QCoh.noetherianCoherator X).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex (QCoh X) ℤ ⥤ DerivedCategory (QCoh X)) ⟶
      (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules) ⋙
        noetherianCoherator X :=
  letI := ambientModulesGrothendieck X
  Functor.KInjectiveModel.unit.{u} (QCoh.noetherianCoherator X)

instance noetherianCoheratorIsRightDerived (X : Scheme.{u}) [IsNoetherian X] :
    (noetherianCoherator X).IsRightDerivedFunctor (noetherianCoheratorUnit X)
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) :=
  letI := ambientModulesGrothendieck X
  Functor.KInjectiveModel.isRightDerived (QCoh.noetherianCoherator X)

/-- The legacy interface computes the same specified Noetherian model. -/
theorem coherator_eq_noetherianCoherator (X : Scheme.{u}) [IsNoetherian X] :
    coherator X = noetherianCoherator X := by
  letI := ambientModulesGrothendieck X
  let D : { F : X.Modules ⥤ QCoh X // F.Additive } →
      (DerivedCategory X.Modules ⥤ DerivedCategory (QCoh X)) := fun F =>
    letI : F.val.Additive := F.property
    Functor.KInjectiveModel.derived.{u} F.val
  have h : (⟨QCoh.coherator X, inferInstance⟩ : { F : X.Modules ⥤ QCoh X // F.Additive }) =
      ⟨QCoh.noetherianCoherator X, inferInstance⟩ :=
    Subtype.ext (QCoh.coherator_of_isNoetherian X)
  exact congrArg D h

namespace NoetherianAdjunction

/-- The specified functorial ambient resolution. -/
abbrev resolution (X : Scheme.{u}) : CochainComplex X.Modules ℤ ⥤ CochainComplex X.Modules ℤ :=
  letI := ambientModulesGrothendieck X
  CochainComplex.KInjectiveResolution.Construction.replacement.{u} X.Modules

/-- The augmentation becomes invertible by its proved ambient quasi-isomorphism. -/
def inputAugmentationIso (X : Scheme.{u}) :
    (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules) ≅
      resolution X ⋙ DerivedCategory.Q := by
  letI := ambientModulesGrothendieck X
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation.{u} X.Modules
  refine NatIso.ofComponents (fun K => Functor.KInjectiveModel.inputAugmentationIso K) ?_
  intro K L f
  change DerivedCategory.Q.map f ≫ DerivedCategory.Q.map (η.app L) =
    DerivedCategory.Q.map (η.app K) ≫ DerivedCategory.Q.map ((resolution X).map f)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg DerivedCategory.Q.map (η.naturality f)

/-- The specified model factorization for the explicit coherator. -/
def modelFac (X : Scheme.{u}) [IsNoetherian X] :
    (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules) ⋙
        noetherianCoherator X ≅
      resolution X ⋙ (QCoh.noetherianCoherator X).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex (QCoh X) ℤ ⥤ DerivedCategory (QCoh X)) :=
  letI := ambientModulesGrothendieck X
  Functor.KInjectiveModel.fac (QCoh.noetherianCoherator X)

/-- The ordinary unit followed by the actual resolution comparison. -/
def unitOnCochains (X : Scheme.{u}) [IsNoetherian X] :
    (DerivedCategory.Q : CochainComplex (QCoh X) ℤ ⥤ DerivedCategory (QCoh X)) ⟶
      DerivedCategory.Q ⋙ ((inclusion X).mapDerivedCategory ⋙ noetherianCoherator X) :=
  let i := (inclusion X).mapHomologicalComplex (up ℤ)
  let q := (QCoh.noetherianCoherator X).mapHomologicalComplex (up ℤ)
  let QA := (DerivedCategory.Q : CochainComplex (QCoh X) ℤ ⥤ DerivedCategory (QCoh X))
  let QB := (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules)
  let L := (inclusion X).mapDerivedCategory
  let R := noetherianCoherator X
  let adj := (QCoh.noetherianCoheratorAdjunction X).mapHomologicalComplexAdjunction (up ℤ)
  (Functor.leftUnitor QA).inv ≫ Functor.whiskerRight adj.unit QA ≫
    (Functor.associator i q QA).hom ≫
    Functor.whiskerLeft i (noetherianCoheratorUnit X) ≫
    (Functor.associator i QB R).inv ≫
    Functor.whiskerRight (inclusion X).mapDerivedCategoryFactors.inv R ≫
    (Functor.associator QA L R).hom

/-- Apply the ordinary counit to each term of the specified ambient model. -/
def counitOnModels (X : Scheme.{u}) [IsNoetherian X] :
    (resolution X ⋙ (QCoh.noetherianCoherator X).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex (QCoh X) ℤ ⥤ DerivedCategory (QCoh X))) ⋙
        (inclusion X).mapDerivedCategory ⟶
      resolution X ⋙ (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules) :=
  let i := (inclusion X).mapHomologicalComplex (up ℤ)
  let q := (QCoh.noetherianCoherator X).mapHomologicalComplex (up ℤ)
  let QA := (DerivedCategory.Q : CochainComplex (QCoh X) ℤ ⥤ DerivedCategory (QCoh X))
  let QB := (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules)
  let L := (inclusion X).mapDerivedCategory
  let adj := (QCoh.noetherianCoheratorAdjunction X).mapHomologicalComplexAdjunction (up ℤ)
  (Functor.associator (resolution X) (q ⋙ QA) L).hom ≫
    Functor.whiskerLeft (resolution X) ((Functor.associator q QA L).hom ≫
      Functor.whiskerLeft q (inclusion X).mapDerivedCategoryFactors.hom ≫
      (Functor.associator q i QB).inv ≫
      Functor.whiskerRight adj.counit QB ≫ (Functor.leftUnitor QB).hom)

/-- Resolve, apply the fixed counit, then reverse the localization of the
proved quasi-isomorphic input augmentation. -/
def counitOnCochains (X : Scheme.{u}) [IsNoetherian X] :
    (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules) ⋙
        (noetherianCoherator X ⋙ (inclusion X).mapDerivedCategory) ⟶ DerivedCategory.Q :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (modelFac X).hom (inclusion X).mapDerivedCategory ≫
    counitOnModels X ≫ (inputAugmentationIso X).inv

/-- Descend the specified unit along the actual localization. -/
def unit (X : Scheme.{u}) [IsNoetherian X] :
    𝟭 (DerivedCategory (QCoh X)) ⟶
      (inclusion X).mapDerivedCategory ⋙ noetherianCoherator X :=
  Localization.liftNatTrans
    (DerivedCategory.Q : CochainComplex (QCoh X) ℤ ⥤ DerivedCategory (QCoh X))
    (HomologicalComplex.quasiIso (QCoh X) (up ℤ)) _ _ _ _ (unitOnCochains X)

/-- Descend the specified model counit along the actual localization. -/
def counit (X : Scheme.{u}) [IsNoetherian X] :
    noetherianCoherator X ⋙ (inclusion X).mapDerivedCategory ⟶
      𝟭 (DerivedCategory X.Modules) :=
  Localization.liftNatTrans
    (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules)
    (HomologicalComplex.quasiIso X.Modules (up ℤ)) _ _ _ _ (counitOnCochains X)

/-- The triangle on the fixed localized unit and counit. -/
theorem left_triangle (X : Scheme.{u}) [IsNoetherian X]
    (K : DerivedCategory (QCoh X)) :
    (inclusion X).mapDerivedCategory.map ((unit X).app K) ≫
      (counit X).app ((inclusion X).mapDerivedCategory.obj K) = 𝟙 _ := by
  sorry

/-- The triangle on the fixed localized unit and counit. -/
theorem right_triangle (X : Scheme.{u}) [IsNoetherian X]
    (K : DerivedCategory X.Modules) :
    (unit X).app ((noetherianCoherator X).obj K) ≫
      (noetherianCoherator X).map ((counit X).app K) = 𝟙 _ := by
  sorry

/-- Derived adjunction with the specified model maps. -/
def adjunction (X : Scheme.{u}) [IsNoetherian X] :
    (inclusion X).mapDerivedCategory ⊣ noetherianCoherator X where
  unit := unit X
  counit := counit X
  left_triangle_components K := left_triangle X K
  right_triangle_components K := right_triangle X K
end NoetherianAdjunction

/-- The K-injective right-derived pushforward on quasicoherent modules along a quasi-compact,
quasi-separated morphism. -/
noncomputable abbrev pushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    DerivedCategory (QCoh X) ⥤ DerivedCategory (QCoh Y) :=
  -- Local instance justification (search instability): pin the K-injective universe for `QCoh X`.
  letI : IsGrothendieckAbelian.{u} (QCoh X) :=
    QCoh.instIsGrothendieckAbelian X
  Functor.RightDerived.KInjective.functor.{u} (QCoh.pushforward f)

/-- The cochain-level comparison unit for right-derived quasicoherent pushforward. -/
noncomputable abbrev pushforwardUnit {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    (QCoh.pushforward f).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex (QCoh Y) ℤ ⥤ DerivedCategory (QCoh Y)) ⟶
      (DerivedCategory.Q : CochainComplex (QCoh X) ℤ ⥤ DerivedCategory (QCoh X)) ⋙
        pushforward f :=
  -- Local instance justification (search instability): pin the K-injective universe for `QCoh X`.
  letI : IsGrothendieckAbelian.{u} (QCoh X) :=
    QCoh.instIsGrothendieckAbelian X
  Functor.RightDerived.KInjective.unit.{u} (QCoh.pushforward f)

/-- Derived quasicoherent pushforward satisfies the universal property of a right-derived
functor. -/
instance pushforwardIsRightDerived {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    (pushforward f).IsRightDerivedFunctor (pushforwardUnit f)
      (HomologicalComplex.quasiIso (QCoh X) (up ℤ)) :=
  -- Local instance justification (search instability): pin the K-injective universe for `QCoh X`.
  letI : IsGrothendieckAbelian.{u} (QCoh X) :=
    QCoh.instIsGrothendieckAbelian X
  Functor.RightDerived.KInjective.isRightDerived (QCoh.pushforward f)

end AlgebraicGeometry.Scheme.QCoh.Derived
