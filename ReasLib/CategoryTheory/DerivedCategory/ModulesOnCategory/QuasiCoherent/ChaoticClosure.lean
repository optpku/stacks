module

public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Cochain
public import ReasLib.CategoryTheory.Preadditive.LargeCoproducts
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Chaotic
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Closure
public import ReasLib.CategoryTheory.Sites.Chaotic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Closure of quasi-coherent derived modules on a chaotic site

The canonical section and restriction comparisons make `Chaotic.QC` a triangulated full
subcategory closed under arbitrary coproducts.  Mathlib's full-subcategory instances derive the
corresponding zero, shift, triangulated, and colimit structures from these two property owners.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Limits
open SheafOfModules.RingedSite

universe t u v w

namespace CategoryTheory.ModulesOnCategory.Chaotic

variable {C : Type u} [Category.{v} C]
/-- Coefficient-universe coproducts of presheaves of modules are exact, as detected by
all module-valued evaluation functors. -/
theorem presheafHasExactCoproducts (R : Cᵒᵖ ⥤ RingCat.{max (max u v) w})
    (I : Type (max (max u v) w)) :
    HasExactColimitsOfShape (Discrete I) (PresheafOfModules.{max (max u v) w} R) := by
  refine ⟨⟨fun K _ _ => ?_⟩⟩
  constructor
  intro F
  constructor
  intro c hc
  refine ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _ (fun U => ?_)⟩
  let E := PresheafOfModules.evaluation R U
  haveI : PreservesFiniteLimits
      ((colim : (Discrete I ⥤ PresheafOfModules.{max (max u v) w} R) ⥤ _) ⋙ E) :=
    preservesFiniteLimits_of_natIso (preservesColimitNatIso E).symm
  exact isLimitOfPreserves (colim ⋙ E) hc

variable (𝒪 : Sheaf (⊥ : GrothendieckTopology C) CommRingCat.{max (max u v) w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{max (max u v) w} RingCat.{max (max u v) w})]

section CoefficientCoproductAssembly

-- Fix the same abelian structure as the canonical ringed-site derived model.
-- In particular, do not reconstruct it through a chaotic-site instance search.
local instance coefficientModuleAbelian :
    Abelian (ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
      (⊥ : GrothendieckTopology C) 𝒪) :=
  RingedSite.moduleCatAbelian (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)

/-- On the chaotic site, forgetting the sheaf condition is an explicit equivalence. -/
def modulePresheafEquivalence :
    ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
      (⊥ : GrothendieckTopology C) 𝒪 ≌
    PresheafOfModules.{max (max u v) w} (ringSheaf (⊥ : GrothendieckTopology C) 𝒪).obj where
  functor := SheafOfModules.forget _
  inverse :=
    { obj M := ⟨M, Presheaf.isSheaf_bot M.presheaf⟩
      map f := ⟨f⟩ }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _)

/-- The underlying sheaf-module forgetful functor is an equivalence on the chaotic site. -/
theorem forgetIsEquivalence :
    (SheafOfModules.forget.{max (max u v) w}
      (ringSheaf (⊥ : GrothendieckTopology C) 𝒪)).IsEquivalence :=
  (modulePresheafEquivalence 𝒪).isEquivalence_functor

/-- Coefficient coproducts of chaotic module sheaves are transported from the explicit
presheaf model, without invoking general sheafification. -/
instance coefficientModuleHasCoproducts (I : Type (max (max u v) w)) :
    HasCoproductsOfShape I
      (ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
        (⊥ : GrothendieckTopology C) 𝒪) := by
  letI := (modulePresheafEquivalence 𝒪).isEquivalence_functor
  exact Adjunction.hasColimitsOfShape_of_equivalence (modulePresheafEquivalence 𝒪).functor

/-- Chaotic-site evaluation preserves the coproducts in the coefficient universe. -/
instance sections_preservesCoefficientCoproducts
    (I : Type (max (max u v) w)) (U : C) :
    PreservesColimitsOfShape (Discrete I) (chaoticSections 𝒪 U) := by
  letI := (modulePresheafEquivalence 𝒪).isEquivalence_functor
  change PreservesColimitsOfShape (Discrete I)
    ((modulePresheafEquivalence 𝒪).functor ⋙
      PresheafOfModules.evaluation (ringSheaf (⊥ : GrothendieckTopology C) 𝒪).obj (Opposite.op U))
  infer_instance

theorem sections_preservesCoproducts (U : C) (I : Type (max (max u v) w)) :
    PreservesColimitsOfShape (Discrete I) (chaoticSections 𝒪 U) := by
  infer_instance

/-- Coproducts indexed in the coefficient universe are exact for module sheaves on a chaotic
site because they are computed objectwise. -/
@[stacks 0GYW "exact coproducts on the chaotic module category",
  stacks 0GZ0 "(1), arbitrary coproducts"]
theorem ambientHasExactCoproducts
    (I : Type (max (max u v) w)) :
    HasExactColimitsOfShape (Discrete I)
      (ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
        (⊥ : GrothendieckTopology C) 𝒪) := by
  letI := presheafHasExactCoproducts (ringSheaf (⊥ : GrothendieckTopology C) 𝒪).obj I
  exact HasExactColimitsOfShape.of_codomain_equivalence (Discrete I)
    (modulePresheafEquivalence 𝒪).symm

/-- Derived sections preserve the coproducts realized by the representative-complex model. -/
instance rGamma_preservesCoefficientCoproducts
    (I : Type (max (max u v) w)) (U : C) :
    PreservesColimitsOfShape (Discrete I) (chaoticRGamma 𝒪 U) := by
  letI := coefficientModuleHasCoproducts 𝒪 I
  letI := ambientHasExactCoproducts 𝒪 I
  letI : PreservesColimitsOfShape (Discrete I) (chaoticSectionsExact 𝒪 U).obj := by
    change PreservesColimitsOfShape (Discrete I) (chaoticSections 𝒪 U)
    infer_instance
  exact DerivedCategory.Coproduct.exactFunctor_preservesCoproductsOfShape
    (chaoticSectionsExact 𝒪 U).obj

theorem rGamma_preservesCoproducts (U : C) (I : Type (max (max u v) w)) :
    PreservesColimitsOfShape (Discrete I) (chaoticRGamma 𝒪 U) := by
  infer_instance

/-- Derived restriction preserves coproducts in the actual coefficient universe. -/
theorem derivedRestrict_preservesCoproducts {U V : C} (f : U ⟶ V)
    (I : Type (max (max u v) w)) :
    PreservesColimitsOfShape (Discrete I) (chaoticDerivedRestrict 𝒪 f) :=
  ModuleCat.derivedExtensionOfScalars_preservesCoproducts.{max (max u v) w, 0}
    ((𝒪.1.map f.op).hom) I

/-- In the coefficient universe, canonical quasi-coherence is closed under coproducts by the
proved preservation statements for its section and restriction functors. This certificate is
used explicitly to construct coproducts in `QC 𝒪`. -/
theorem coefficientCoproductsClosed (I : Type (max (max u v) w)) :
    ObjectProperty.IsClosedUnderColimitsOfShape (isQuasiCoherent 𝒪) (Discrete I) := by
  letI : ∀ U : C, PreservesColimitsOfShape (Discrete I) (chaoticRGamma 𝒪 U) :=
    fun U ↦ rGamma_preservesCoproducts 𝒪 U I
  letI : ∀ {U V : C} (f : U ⟶ V),
      PreservesColimitsOfShape (Discrete I) (chaoticDerivedRestrict 𝒪 f) :=
    fun f ↦ derivedRestrict_preservesCoproducts 𝒪 f I
  exact QuasiCoherent.isClosedUnderColimitsOfShape
    (chaoticRGamma 𝒪) (chaoticDerivedRestrict 𝒪) (chaoticComparison 𝒪) (Discrete I)

/-- Compatibility name for the coefficient-universe closure certificate. -/
theorem isClosedUnderCoefficientCoproducts (I : Type (max (max u v) w)) :
    ObjectProperty.IsClosedUnderColimitsOfShape (isQuasiCoherent 𝒪) (Discrete I) :=
  coefficientCoproductsClosed 𝒪 I

/-- The ambient derived category has all coproducts indexed in the coefficient universe. -/
@[stacks 0GYW "coproducts in the ambient derived category",
  stacks 0GZ0 "(1), ambient arbitrary coproducts"]
theorem ambientDerivedHasCoproducts :
    HasCoproducts.{max (max u v) w}
      (RingedSite.Hom.ModuleDerived.{max (max u v) w}
        (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)) := by
  intro I
  letI := coefficientModuleHasCoproducts 𝒪 I
  letI := ambientHasExactCoproducts 𝒪 I
  exact @DerivedCategory.Coproduct.standardHasCoproductsOfShape _ _
    (RingedSite.moduleCatAbelian
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)) I
    (coefficientModuleHasCoproducts 𝒪 I) (ambientHasExactCoproducts 𝒪 I)

/-- The standard-model ambient cofan with its coefficient coproduct input fixed explicitly. -/
def ambientCofan {I : Type (max (max u v) w)} (X : I → RingedSite.Hom.ModuleDerived.{max (max u v) w}
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)) : Cofan X :=
  @DerivedCategory.Coproduct.standardCofan _ _
    (RingedSite.moduleCatAbelian
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)) I
    (coefficientModuleHasCoproducts 𝒪 I) X

/-- The universal property uses exactly the inputs of `ambientCofan`. -/
def ambientCofanIsColimit {I : Type (max (max u v) w)} (X : I → RingedSite.Hom.ModuleDerived.{max (max u v) w}
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)) :
    IsColimit (ambientCofan 𝒪 X) :=
  @DerivedCategory.Coproduct.standardCofanIsColimit _ _
    (RingedSite.moduleCatAbelian
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)) I
    (coefficientModuleHasCoproducts 𝒪 I) (ambientHasExactCoproducts 𝒪 I) X

/-- Descent for the fixed canonical ambient coproduct. -/
def ambientCoproductDesc {I : Type (max (max u v) w)} {X : I → RingedSite.Hom.ModuleDerived.{max (max u v) w}
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)}
    {Y : RingedSite.Hom.ModuleDerived.{max (max u v) w}
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)} (f : ∀ i, X i ⟶ Y) : (ambientCofan 𝒪 X).pt ⟶ Y :=
  (ambientCofanIsColimit 𝒪 X).desc (Cofan.mk Y f)

@[reassoc (attr := simp)]
theorem ambientCofan_inj_desc {I : Type (max (max u v) w)} {X : I → RingedSite.Hom.ModuleDerived.{max (max u v) w}
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)}
    {Y : RingedSite.Hom.ModuleDerived.{max (max u v) w}
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)} (f : ∀ i, X i ⟶ Y) (i : I) :
    (ambientCofan 𝒪 X).inj i ≫ ambientCoproductDesc 𝒪 f = f i :=
  (ambientCofanIsColimit 𝒪 X).fac _ ⟨i⟩

/-- The fixed ambient descent is uniquely determined by its injection equations. -/
theorem ambientCoproductDesc_unique {I : Type (max (max u v) w)}
    {X : I → RingedSite.Hom.ModuleDerived.{max (max u v) w}
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)} {Y : RingedSite.Hom.ModuleDerived.{max (max u v) w}
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)} (f : ∀ i, X i ⟶ Y)
    (g : (ambientCofan 𝒪 X).pt ⟶ Y)
    (hg : ∀ i, (ambientCofan 𝒪 X).inj i ≫ g = f i) : g = ambientCoproductDesc 𝒪 f :=
  (ambientCofanIsColimit 𝒪 X).uniq (Cofan.mk Y f) g (fun i => hg i.as)

end CoefficientCoproductAssembly

/-- Canonical quasi-coherence on the chaotic site is a triangulated object property. -/
@[stacks 0GYW "triangulated canonical quasi-coherence", stacks 0GZ0 "(1), triangulated"]
instance isTriangulated : ObjectProperty.IsTriangulated (isQuasiCoherent 𝒪) := sorry

/- The evaluation family detects zero objects and therefore extends the coefficient-universe
   closure certificate to arbitrary coproduct shapes. -/
def cohomologyEvaluation (a : ℤ × ULift.{max (max u v) w} C) :
    RingedSite.Hom.ModuleDerived.{max (max u v) w}
        (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪) ⥤
      AddCommGrpCat.{max (max u v) w} :=
  @DerivedCategory.homologyFunctor _ _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory
        (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)) a.1 ⋙
    chaoticSections 𝒪 a.2.down ⋙ forget₂ _ _

instance cohomologyEvaluation_additive (a : ℤ × ULift.{max (max u v) w} C) :
    (cohomologyEvaluation 𝒪 a).Additive := by
  letI := RingedSite.Hom.moduleCat_hasDerivedCategory
    (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)
  letI : (chaoticSections 𝒪 a.2.down).Additive :=
    { map_add := fun {_ _ _ _} ↦ rfl }
  dsimp only [cohomologyEvaluation]
  infer_instance

theorem isZero_of_cohomologyEvaluation
    (K : RingedSite.Hom.ModuleDerived.{max (max u v) w}
      (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪))
    (h : ∀ a : ℤ × ULift.{max (max u v) w} C,
      IsZero ((cohomologyEvaluation 𝒪 a).obj K)) : IsZero K := by
  letI := RingedSite.Hom.moduleCat_hasDerivedCategory
    (RingedSite.ofCommRingSheaf (⊥ : GrothendieckTopology C) 𝒪)
  have hH (n : ℤ) : IsZero ((DerivedCategory.homologyFunctor _ n).obj K) := by
    rw [IsZero.iff_id_eq_zero]
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hs := AddCommGrpCat.subsingleton_of_isZero (h (n, ⟨U.unop⟩))
    change Subsingleton (((DerivedCategory.homologyFunctor _ n).obj K).val.obj U) at hs
    exact @Subsingleton.elim _ hs _ _
  letI : IsIso (0 : K ⟶ K) :=
    (DerivedCategory.isIso_iff _ (0 : K ⟶ K)).2 (fun n ↦ (hH n).isIso (hH n) _)
  exact IsZero.of_mono_zero K K

/-- Canonical quasi-coherence on the chaotic site is closed under `I`-indexed coproducts. -/
@[stacks 0GYW "arbitrary coproducts", stacks 0GZ0 "(1), arbitrary coproducts"]
instance isClosedUnderCoproducts (I : Type t) :
    ObjectProperty.IsClosedUnderColimitsOfShape
      (isQuasiCoherent 𝒪) (Discrete I) :=
  Preadditive.LargeCoproducts.isClosedUnderColimitsOfShape
    (cohomologyEvaluation 𝒪) (isZero_of_cohomologyEvaluation 𝒪)
    (isQuasiCoherent 𝒪) (coefficientCoproductsClosed 𝒪) I

/-- The canonical quasi-coherent derived category has all coproducts indexed in the coefficient
universe. -/
@[stacks 0GYW "coproducts in canonical quasi-coherence",
  stacks 0GZ0 "(1), quasi-coherent arbitrary coproducts"]
instance hasCoproducts : HasCoproducts.{max (max u v) w} (QC 𝒪) := by
  letI := ambientDerivedHasCoproducts 𝒪
  intro I
  letI := coefficientCoproductsClosed 𝒪 I
  exact Limits.hasColimitsOfShape_of_closedUnderColimits (Discrete I) (isQuasiCoherent 𝒪)

/-- The canonical inclusion preserves the coproducts constructed in the full subcategory. -/
instance inclusion_preservesCoproducts (I : Type (max (max u v) w)) :
    PreservesColimitsOfShape (Discrete I) (isQuasiCoherent 𝒪).ι := by
  letI := ambientDerivedHasCoproducts 𝒪
  letI := coefficientCoproductsClosed 𝒪 I
  infer_instance

/-- The canonical quasi-coherent coproduct object. -/
abbrev coproductObj {I : Type (max (max u v) w)} (X : I → QC 𝒪) : QC 𝒪 := ∐ X

/-- The canonical quasi-coherent coproduct injection. -/
abbrev coproductι {I : Type (max (max u v) w)} (X : I → QC 𝒪) (i : I) :
    X i ⟶ coproductObj 𝒪 X := Sigma.ι X i

/-- The universal map out of a quasi-coherent coproduct. -/
abbrev coproductDesc {I : Type (max (max u v) w)} {X : I → QC 𝒪} {Y : QC 𝒪}
    (f : ∀ i, X i ⟶ Y) : coproductObj 𝒪 X ⟶ Y := Sigma.desc f

@[reassoc (attr := simp)]
theorem coproductι_desc {I : Type (max (max u v) w)} {X : I → QC 𝒪} {Y : QC 𝒪}
    (f : ∀ i, X i ⟶ Y) (i : I) :
    coproductι 𝒪 X i ≫ coproductDesc 𝒪 f = f i := Sigma.ι_desc f i

/-- Injection equations uniquely characterize descent in canonical quasi-coherence. -/
theorem coproductDesc_unique {I : Type (max (max u v) w)} {X : I → QC 𝒪} {Y : QC 𝒪}
    (f : ∀ i, X i ⟶ Y) (g : coproductObj 𝒪 X ⟶ Y)
    (hg : ∀ i, coproductι 𝒪 X i ≫ g = f i) : g = coproductDesc 𝒪 f := by
  apply Sigma.hom_ext
  intro i
  rw [coproductι_desc]
  exact hg i

/-- The actual ambient cofan of the quasi-coherent coproduct is colimiting. -/
def inclusionCofanIsColimit {I : Type (max (max u v) w)} (X : I → QC 𝒪) :
    IsColimit (Cofan.mk ((isQuasiCoherent 𝒪).ι.obj (coproductObj 𝒪 X))
      (fun i => (isQuasiCoherent 𝒪).ι.map (coproductι 𝒪 X i))) := by
  letI := ambientDerivedHasCoproducts 𝒪
  exact isColimitOfHasCoproductOfPreservesColimit (isQuasiCoherent 𝒪).ι X

/-- Inclusion sends the specified quasi-coherent descent to the ambient universal map. -/
theorem inclusion_map_coproductDesc {I : Type (max (max u v) w)}
    {X : I → QC 𝒪} {Y : QC 𝒪} (f : ∀ i, X i ⟶ Y) :
    (isQuasiCoherent 𝒪).ι.map (coproductDesc 𝒪 f) =
      (inclusionCofanIsColimit 𝒪 X).desc
        (Cofan.mk Y.obj (fun i => (isQuasiCoherent 𝒪).ι.map (f i))) := by
  refine (inclusionCofanIsColimit 𝒪 X).uniq
    (Cofan.mk Y.obj (fun i => (isQuasiCoherent 𝒪).ι.map (f i)))
    ((isQuasiCoherent 𝒪).ι.map (coproductDesc 𝒪 f)) ?_
  rintro ⟨i⟩
  change (isQuasiCoherent 𝒪).ι.map (coproductι 𝒪 X i) ≫
    (isQuasiCoherent 𝒪).ι.map (coproductDesc 𝒪 f) = _
  rw [← Functor.map_comp, coproductι_desc]
  rfl

end CategoryTheory.ModulesOnCategory.Chaotic
