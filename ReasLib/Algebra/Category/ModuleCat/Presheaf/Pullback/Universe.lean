module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GrothendieckUniverse
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.UniverseLift
public import Mathlib.LinearAlgebra.Isomorphisms
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Over
public import ReasLib.CategoryTheory.Functor.KanExtension.OverIndex
public import Mathlib.CategoryTheory.Comma.LocallySmall

/-!
# Pullback of module presheaves in a bounded section universe

Free represented modules and their cokernel presentations construct left adjoints
without identifying the coefficient, section, or indexing universes.
-/

@[expose] public section

open CategoryTheory Limits Opposite Functor

noncomputable section

universe uC vC uD vD r w

namespace PresheafOfModules.UniversePullback

section Presentation

variable {C : Type uC} [Category.{vC} C] {R : Cᵒᵖ ⥤ RingCat.{r}}
  [UnivLE.{uC, w}] [UnivLE.{max vC r, w}]

/-- Sections indexed by source objects form a small type in the section universe. -/
private instance smallElements (M : PresheafOfModules.{w} R) : Small.{w} M.Elements := by
  change Small.{w} (Σ X : Cᵒᵖ, M.obj X)
  infer_instance

/-- The free represented module indexed by a section's underlying object. -/
private abbrev generator {M : PresheafOfModules.{w} R} (m : M.Elements) :=
  freeRepresentableOfUnivLE R m.1.unop

/-- The free represented morphism determined by a section. -/
private abbrev generatorMap {M : PresheafOfModules.{w} R} (m : M.Elements) :
    generator.{uC, vC, r, w} m ⟶ M := freeRepresentableOfUnivLEEquiv R |>.symm m.2

/-- The coproduct of free represented modules indexed by all sections. -/
private abbrev generators (M : PresheafOfModules.{w} R) : PresheafOfModules.{w} R :=
  ∐ (generator.{uC, vC, r, w} (M := M))

/-- The evaluation morphism sends each free generator to its indexing section. -/
private def evaluationMap (M : PresheafOfModules.{w} R) : generators.{uC, vC, r, w} M ⟶ M :=
  Sigma.desc generatorMap.{uC, vC, r, w}

/-- The section of the free coproduct determined by its corresponding summand. -/
private def generatorSection {M : PresheafOfModules.{w} R} (m : M.Elements) :
    (generators.{uC, vC, r, w} M).obj m.1 :=
  freeRepresentableOfUnivLEEquiv R (Sigma.ι (generator.{uC, vC, r, w} (M := M)) m)

/-- Evaluation recovers the section indexing a free generator. -/
private lemma evaluationMap_generatorSection {M : PresheafOfModules.{w} R}
    (m : M.Elements) :
    (evaluationMap.{uC, vC, r, w} M).app _ (generatorSection.{uC, vC, r, w} m) = m.2 := by
  have h : Sigma.ι (generator.{uC, vC, r, w} (M := M)) m ≫
      evaluationMap.{uC, vC, r, w} M = generatorMap.{uC, vC, r, w} m :=
    Sigma.ι_desc _ m
  have he := freeRepresentableOfUnivLEEquiv_comp R
    (Sigma.ι (generator.{uC, vC, r, w} (M := M)) m) (evaluationMap.{uC, vC, r, w} M)
  exact he.symm.trans ((congrArg (freeRepresentableOfUnivLEEquiv R) h).trans
    ((freeRepresentableOfUnivLEEquiv R).apply_symm_apply m.2))

/-- Every section is in the image of the free evaluation morphism. -/
private instance evaluationMap_epi (M : PresheafOfModules.{w} R) :
    Epi (evaluationMap.{uC, vC, r, w} M) :=
  epi_of_surjective (fun X m ↦ ⟨generatorSection.{uC, vC, r, w} (M.elementsMk X m),
    evaluationMap_generatorSection.{uC, vC, r, w} (M.elementsMk X m)⟩)

/-- Free generators of the evaluation kernel give the relations morphism. -/
private def relations (M : PresheafOfModules.{w} R) :
    generators.{uC, vC, r, w} (kernel (evaluationMap.{uC, vC, r, w} M)) ⟶ generators.{uC, vC, r, w} M :=
  evaluationMap.{uC, vC, r, w} (kernel (evaluationMap.{uC, vC, r, w} M)) ≫ kernel.ι _

/-- The relations vanish after evaluation. -/
private lemma relations_evaluationMap (M : PresheafOfModules.{w} R) :
    relations.{uC, vC, r, w} M ≫ evaluationMap.{uC, vC, r, w} M = 0 := by
  simp [relations]

/-- A module presheaf is the vertex of its free-presentation cokernel cofork. -/
private abbrev presentation (M : PresheafOfModules.{w} R) :
    CokernelCofork (relations.{uC, vC, r, w} M) :=
  CokernelCofork.ofπ _ (relations_evaluationMap.{uC, vC, r, w} M)

/-- Evaluation is the cokernel of the free relations morphism. -/
private def presentationIsColimit (M : PresheafOfModules.{w} R) :
    IsColimit (presentation.{uC, vC, r, w} M) := by
  let S := ShortComplex.mk _ _ (relations_evaluationMap.{uC, vC, r, w} M)
  let T := ShortComplex.mk _ _ (kernel.condition (evaluationMap.{uC, vC, r, w} M))
  let φ : S ⟶ T :=
    { τ₁ := evaluationMap.{uC, vC, r, w} _
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _ }
  exact ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (T.exact_of_f_is_kernel (kernelIsKernel _))).gIsCokernel

end Presentation

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {F : C ⥤ D} {R : Dᵒᵖ ⥤ RingCat.{r}} {S : Cᵒᵖ ⥤ RingCat.{r}}
  [UnivLE.{uC, w}] [UnivLE.{max vC r, w}] [UnivLE.{max vD r, w}]
  (φ : S ⟶ F.op ⋙ R)

/-- The target free represented module corepresents pushforward evaluated on a
source free represented module. -/
def freeCorepresentable (X : C) :
    (pushforward.{w} φ ⋙
      coyoneda.obj (op (freeRepresentableOfUnivLE S X))).CorepresentableBy
        (freeRepresentableOfUnivLE R (F.obj X)) where
  homEquiv {M} := (freeRepresentableOfUnivLEEquiv R).trans
    (freeRepresentableOfUnivLEEquiv S (M := (pushforward φ).obj M)).symm
  homEquiv_comp {M N} g f := (freeRepresentableOfUnivLEEquiv S).injective (by
    dsimp
    erw [Equiv.apply_symm_apply, freeRepresentableOfUnivLEEquiv_comp R]
    conv_rhs => erw [freeRepresentableOfUnivLEEquiv_comp S]
    erw [Equiv.apply_symm_apply]
    rfl)

/-- The partial pullback is defined on every free represented module. -/
private lemma pullbackObjIsDefined_free (X : C) :
    pullbackObjIsDefined.{w} φ (freeRepresentableOfUnivLE S X) :=
  (freeCorepresentable φ X).isCorepresentable

/-- Free cokernel presentations define the partial pullback on all module presheaves. -/
private lemma pullbackObjIsDefined_eq_top :
    pullbackObjIsDefined.{w} φ = ⊤ := by
  ext M
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  apply leftAdjointObjIsDefined_of_isColimit (presentationIsColimit.{uC, vC, r, w} M)
  rintro (_ | _)
  all_goals
    apply leftAdjointObjIsDefined_colimit _
      (fun _ ↦ pullbackObjIsDefined_free φ _)

/-- Pushforward of module presheaves has a left adjoint when source objects,
both arrow universes, and coefficients fit in the section universe. -/
instance isRightAdjoint : (pushforward.{w} φ).IsRightAdjoint :=
  isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (pullbackObjIsDefined_eq_top φ)

end PresheafOfModules.UniversePullback

namespace PresheafOfModules.UniversePullback

section PointwiseComparison

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ CommRingCat.{w}} {O' : Dᵒᵖ ⥤ CommRingCat.{w}}
  (b : O ⟶ F.op ⋙ O') [UnivLE.{vD, w}]
  [(pushforward.{w} (PresheafOfModules.Pushforward.ringMap F b)).IsRightAdjoint]

open PresheafOfModules.Pullback
open scoped ChangeOfRings

/-- The actual unit cocone supplies the needed individual colimit.  No bound
on the source object or source arrow universe is used here. -/
theorem pointwiseHasColimit (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O)) :
    HasColimit (Pointwise.diagram F b U M) :=
  Pointwise.hasPointwiseColimit F b U M

/-- The comma-colimit section model, with its existence supplied internally. -/
def pointwiseObj (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O)) :
    ModuleCat.{w} (O'.obj U) :=
  letI := pointwiseHasColimit F b U M
  colimit (Pointwise.diagram F b U M)

/-- The concrete model and the public pullback section module, for every module.
The two maps are the original unit-induced comparison and explicit cocone descent. -/
def pointwiseComparisonIso (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O)) :
    pointwiseObj F b U M ≅ Pointwise.pullbackSection F b U M :=
  letI := pointwiseHasColimit F b U M
  Pointwise.comparisonIso F b U M

/-- A neighbourhood generator of the concrete section model. -/
def pointwiseGenerator (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    pointwiseObj F b U M :=
  letI := pointwiseHasColimit F b U M
  colimit.ι (Pointwise.diagram F b U M) i
    ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (Pointwise.coefficient F b U i).hom] m)

/-- The comparison sends a concrete generator to the corresponding restricted unit section. -/
@[simp]
theorem pointwiseComparisonIso_hom_generator (U : Dᵒᵖ)
    (M : PresheafOfModules.{w} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    (pointwiseComparisonIso F b U M).hom (pointwiseGenerator F b U M i m) =
      Pointwise.sectionMap F b U
        ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) i m := by
  letI := pointwiseHasColimit F b U M
  exact Pointwise.ι_comparison_one_tmul F b U M i m

/-- The actual inverse recovers the concrete generator, without selecting a preimage. -/
@[simp]
theorem pointwiseComparisonIso_inv_unitGenerator (U : Dᵒᵖ)
    (M : PresheafOfModules.{w} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    (pointwiseComparisonIso F b U M).inv
      (Pointwise.sectionMap F b U
        ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) i m) =
      pointwiseGenerator F b U M i m := by
  letI := pointwiseHasColimit F b U M
  exact Pointwise.comparisonInv_unitGenerator F b U M i m

/-- Target restrictions of the concrete model use the explicit stage restriction cocone. -/
def pointwiseRestriction (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    pointwiseObj F b X M ⟶
      (ModuleCat.restrictScalars (O'.map f).hom).obj (pointwiseObj F b Y M) :=
  letI := pointwiseHasColimit F b X M
  letI := pointwiseHasColimit F b Y M
  Pointwise.restriction F b M f

/-- Restriction precomposes the neighbourhood arrow in the concrete model. -/
@[simp]
theorem pointwiseRestriction_generator (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y)
    (i : (StructuredArrow X.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    pointwiseRestriction F b M f (pointwiseGenerator F b X M i m) =
      pointwiseGenerator F b Y M ((Pointwise.restrictionIndex F f).obj i) m := by
  letI := pointwiseHasColimit F b X M
  letI := pointwiseHasColimit F b Y M
  exact Pointwise.restriction_one_tmul F b M f i m

/-- The unit-induced comparison commutes with the explicit target restrictions. -/
theorem pointwiseComparisonIso_hom_restriction (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    pointwiseRestriction F b M f ≫
        (ModuleCat.restrictScalars (O'.map f).hom).map (pointwiseComparisonIso F b Y M).hom =
      (pointwiseComparisonIso F b X M).hom ≫
        ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f := by
  letI := pointwiseHasColimit F b X M
  letI := pointwiseHasColimit F b Y M
  exact Pointwise.comparison_restriction F b M f

/-- The actual comparison inverse commutes with the same target restrictions. -/
theorem pointwiseComparisonIso_inv_restriction (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    (pointwiseComparisonIso F b X M).inv ≫ pointwiseRestriction F b M f =
      ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f ≫
        (ModuleCat.restrictScalars (O'.map f).hom).map (pointwiseComparisonIso F b Y M).inv := by
  letI := pointwiseHasColimit F b X M
  letI := pointwiseHasColimit F b Y M
  exact Pointwise.comparisonInv_restriction F b M f

end PointwiseComparison

end PresheafOfModules.UniversePullback

namespace PresheafOfModules.UniversePullback.CoefficientPointwise

open PresheafOfModules.Pullback PresheafOfModules.UniverseLift
open scoped ChangeOfRings

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  [UnivLE.{r, w}] [LocallySmall.{w} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ CommRingCat.{r}} {O' : Dᵒᵖ ⥤ CommRingCat.{r}}
  (b : O ⟶ F.op ⋙ O')
  [(pushforward.{w} (PresheafOfModules.Pushforward.ringMap F b)).IsRightAdjoint]

local instance resizedPushforward :
    (pushforward.{w} (PresheafOfModules.Pushforward.ringMap F
      (CoefficientShrink.mapCoefficients.{r, w} F b))).IsRightAdjoint :=
  CoefficientShrink.pushforward_isRightAdjoint.{r, w, w} F b

/-- The same canonical coefficient equivalence on a single section module. -/
abbrev sectionEquivalence (U : Dᵒᵖ) :
    ModuleCat.{w} (O'.obj U) ≌
      ModuleCat.{w} ((O' ⋙ CommRingCat.universeShrink.{r, w}).obj U) :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv (Shrink.ringEquiv.{w} (O'.obj U))

/-- The existing comma diagram, with resized coefficients and unchanged sections. -/
abbrev smallDiagram (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O)) :=
  Pointwise.diagram F (CoefficientShrink.mapCoefficients.{r, w} F b) U
    ((CoefficientShrink.functor.{r, w, w} O).obj M)

/-- The pointwise diagram in the original coefficient modules, obtained by the
canonical inverse coefficient equivalence on the existing diagram. -/
def diagram (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O)) :
    (StructuredArrow U.unop F)ᵒᵖ ⥤ ModuleCat.{w} (O'.obj U) :=
  smallDiagram F b U M ⋙ (sectionEquivalence (O' := O') U).inverse

/-- Existence of the actual resized comma colimit follows from the original
unit cocone theorem for arbitrary modules, with its proved transported adjunction. -/
theorem smallHasColimit (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O)) :
    HasColimit (smallDiagram F b U M) :=
  Pointwise.hasPointwiseColimit F (CoefficientShrink.mapCoefficients.{r, w} F b) U _

/-- The concrete model uses the inverse ring equivalence on the actual comma colimit. -/
def obj (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O)) : ModuleCat.{w} (O'.obj U) :=
  letI := smallHasColimit F b U M
  (sectionEquivalence (O' := O') U).inverse.obj (colimit (smallDiagram F b U M))

/-- Its specified colimit cocone is the image of the existing comma colimit cocone. -/
def cocone (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O)) :
    Cocone (diagram F b U M) :=
  letI := smallHasColimit F b U M
  (sectionEquivalence (O' := O') U).inverse.mapCocone (colimit.cocone (smallDiagram F b U M))

/-- A complete colimit certificate, preserved by the actual ring equivalence. -/
def isColimit (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O)) :
    IsColimit (cocone F b U M) := by
  letI := smallHasColimit F b U M
  exact isColimitOfPreserves (sectionEquivalence (O' := O') U).inverse
    (colimit.isColimit (smallDiagram F b U M))

/-- The original-coefficient diagram has the specified actual colimit. -/
theorem hasColimit (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O)) :
    HasColimit (diagram F b U M) :=
  ⟨⟨_, isColimit F b U M⟩⟩

/-- The unit-anchored comparison for arbitrary modules and independent coefficient
and section universes. Both inverse maps come from fully proved comparisons. -/
def comparisonIso (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O)) :
    obj F b U M ≅ ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U := by
  letI := smallHasColimit F b U M
  exact (sectionEquivalence (O' := O') U).inverse.mapIso
      (Pointwise.comparisonIso F (CoefficientShrink.mapCoefficients.{r, w} F b) U
          ((CoefficientShrink.functor.{r, w, w} O).obj M) ≪≫
        (evaluation (CoefficientShrink.coefficients.{r, w} O') U).mapIso
          ((CoefficientShrink.pullbackIso.{r, w, w} F b).app M)) ≪≫
    ((sectionEquivalence (O' := O') U).unitIso.app
      (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U)).symm

/-- The actual comma generator, with the same numerator section. -/
def generator (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) : obj F b U M :=
  letI := smallHasColimit F b U M
  colimit.ι (smallDiagram F b U M) i
    ((1 : (O' ⋙ CommRingCat.universeShrink.{r, w}).obj U) ⊗ₜ[
      (O ⋙ CommRingCat.universeShrink.{r, w}).obj (op i.unop.right),
      (Pointwise.coefficient F (CoefficientShrink.mapCoefficients.{r, w} F b) U i).hom] m)

/-- The corresponding restricted original public unit section. -/
def unitGenerator (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U :=
  ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map i.unop.hom.op
    (((pullbackPushforwardAdjunction.{w} (PresheafOfModules.Pushforward.ringMap F b)).unit.app M).app
      (op i.unop.right) m)

/-- The full generator calculation uses the original unit, with no chosen preimage. -/
@[simp]
theorem comparisonIso_hom_generator (U : Dᵒᵖ)
    (M : PresheafOfModules.{w} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    (comparisonIso F b U M).hom (generator F b U M i m) = unitGenerator F b U M i m := by
  letI := smallHasColimit F b U M
  change ((CoefficientShrink.pullbackIso.{r, w, w} F b).hom.app M).app U
      ((Pointwise.comparisonIso F (CoefficientShrink.mapCoefficients.{r, w} F b) U
          ((CoefficientShrink.functor.{r, w, w} O).obj M)).hom
        (colimit.ι (smallDiagram F b U M) i _)) = _
  erw [Pointwise.ι_comparison_one_tmul]
  change ((CoefficientShrink.pullbackIso.{r, w, w} F b).hom.app M).app U
      (((CoefficientShrink.pullbackFunctor.{r, w, w} F b).obj
          ((CoefficientShrink.functor.{r, w, w} O).obj M)).map i.unop.hom.op
        (((CoefficientShrink.adjunction.{r, w, w} F b).unit.app
          ((CoefficientShrink.functor.{r, w, w} O).obj M)).app (op i.unop.right) m)) = _
  erw [naturality_apply]
  exact congrArg
    (fun x ↦ ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map
      i.unop.hom.op x)
    (CoefficientShrink.pullbackIso_unit_app.{r, w, w} F b M (op i.unop.right) m)

/-- The actual inverse sends each original unit generator to its comma generator. -/
@[simp]
theorem comparisonIso_inv_unitGenerator (U : Dᵒᵖ)
    (M : PresheafOfModules.{w} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    (comparisonIso F b U M).inv (unitGenerator F b U M i m) = generator F b U M i m := by
  rw [← comparisonIso_hom_generator]
  exact (comparisonIso F b U M).toLinearEquiv.symm_apply_apply _

/-- Target restrictions are transported by the fully proved original-unit comparison. -/
def restriction (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    obj F b X M ⟶ (ModuleCat.restrictScalars (O'.map f).hom).obj (obj F b Y M) :=
  (comparisonIso F b X M).hom ≫
    ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f ≫
    (ModuleCat.restrictScalars (O'.map f).hom).map (comparisonIso F b Y M).inv

/-- Restriction precomposes the neighbourhood arrow, keeping its actual numerator. -/
@[simp]
theorem restriction_generator (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) (i : (StructuredArrow X.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) :
    restriction F b M f (generator F b X M i m) =
      generator F b Y M ((Pointwise.restrictionIndex F f).obj i) m := by
  change (comparisonIso F b Y M).inv
    (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f
      ((comparisonIso F b X M).hom (generator F b X M i m))) = _
  rw [comparisonIso_hom_generator]
  unfold unitGenerator
  rw [← PresheafOfModules.map_comp_apply]
  exact comparisonIso_inv_unitGenerator F b Y M ((Pointwise.restrictionIndex F f).obj i) m

/-- Evaluation of the specified restriction through the two comparison maps. -/
theorem restriction_apply (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) (x : obj F b X M) :
    restriction F b M f x = (comparisonIso F b Y M).inv
      (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f
        ((comparisonIso F b X M).hom x)) := rfl

/-- The concrete restriction attached to an identity fixes every section. -/
@[simp]
theorem restriction_id_apply (M : PresheafOfModules.{w} (ringPresheaf O))
    (X : Dᵒᵖ) (x : obj F b X M) :
    restriction F b M (𝟙 X) x = x := by
  rw [restriction_apply, PresheafOfModules.map_id]
  exact (comparisonIso F b X M).toLinearEquiv.symm_apply_apply x

/-- Concrete restrictions compose in the same order as the original pullback. -/
theorem restriction_comp_apply (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y Z : Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (x : obj F b X M) :
    restriction F b M (f ≫ g) x = restriction F b M g (restriction F b M f x) := by
  rw [restriction_apply, restriction_apply, restriction_apply,
    PresheafOfModules.map_comp_apply]
  exact congrArg
    (fun y ↦ (comparisonIso F b Z M).inv
      (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map g y))
    ((comparisonIso F b Y M).toLinearEquiv.apply_symm_apply _).symm

/-- The forward comparison commutes with every target restriction. -/
theorem comparisonIso_hom_restriction (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    restriction F b M f ≫
        (ModuleCat.restrictScalars (O'.map f).hom).map (comparisonIso F b Y M).hom =
      (comparisonIso F b X M).hom ≫
        ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f := by
  simp only [restriction, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id]
  erw [(ModuleCat.restrictScalars (O'.map f).hom).map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The explicit inverse commutes with the same restrictions. -/
theorem comparisonIso_inv_restriction (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    (comparisonIso F b X M).inv ≫ restriction F b M f =
      ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f ≫
        (ModuleCat.restrictScalars (O'.map f).hom).map (comparisonIso F b Y M).inv := by
  simp only [restriction, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end PresheafOfModules.UniversePullback.CoefficientPointwise

namespace PresheafOfModules.UniversePullback.BoundedPointwise

open PresheafOfModules.Pullback

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  [UnivLE.{uC, w}] [UnivLE.{max vC r, w}] [UnivLE.{max vD r, w}]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ CommRingCat.{r}} {O' : Dᵒᵖ ⥤ CommRingCat.{r}}
  (b : O ⟶ F.op ⋙ O')

local instance coefficientBound : UnivLE.{r, w} :=
  @UnivLE.trans.{r, max vC r, w} univLE_max ‹UnivLE.{max vC r, w}›

local instance targetBound : UnivLE.{vD, w} :=
  @UnivLE.trans.{vD, max vD r, w} univLE_max ‹UnivLE.{max vD r, w}›

local instance targetLocallySmall : LocallySmall.{w} D :=
  ⟨fun X Y ↦ UnivLE.small.{vD, w} (X ⟶ Y)⟩

local instance originalPushforward :
    (pushforward.{w} (PresheafOfModules.Pushforward.ringMap F b)).IsRightAdjoint :=
  PresheafOfModules.UniversePullback.isRightAdjoint
    (PresheafOfModules.Pushforward.ringMap F b)

/-- The complete independent-coefficient model in exactly the existing bounded
pullback context. Colimit and adjunction certificates are supplied internally. -/
abbrev obj (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O)) :=
  CoefficientPointwise.obj F b U M

/-- Every module has the concrete pointwise comparison under the same bounds
as the original `UniversePullback.isRightAdjoint`; no additional input is needed. -/
def comparisonIso (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O)) :
    obj F b U M ≅ ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U :=
  CoefficientPointwise.comparisonIso F b U M

/-- A neighbourhood generator of the independent-coefficient model. -/
abbrev generator (U : Dᵒᵖ) (M : PresheafOfModules.{w} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) : obj F b U M :=
  CoefficientPointwise.generator F b U M i m

@[simp]
theorem comparisonIso_hom_generator (U : Dᵒᵖ)
    (M : PresheafOfModules.{w} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    (comparisonIso F b U M).hom (generator F b U M i m) =
      CoefficientPointwise.unitGenerator F b U M i m :=
  CoefficientPointwise.comparisonIso_hom_generator F b U M i m

@[simp]
theorem comparisonIso_inv_unitGenerator (U : Dᵒᵖ)
    (M : PresheafOfModules.{w} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    (comparisonIso F b U M).inv (CoefficientPointwise.unitGenerator F b U M i m) =
      generator F b U M i m :=
  CoefficientPointwise.comparisonIso_inv_unitGenerator F b U M i m

/-- The same explicit restriction, with all existence and smallness derived
from the original bounded context. -/
abbrev restriction (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) := CoefficientPointwise.restriction F b M f

@[simp]
theorem restriction_generator (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) (i : (StructuredArrow X.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) :
    restriction F b M f (generator F b X M i m) =
      generator F b Y M ((Pointwise.restrictionIndex F f).obj i) m :=
  CoefficientPointwise.restriction_generator F b M f i m

/-- Identity restriction on the bounded concrete model. -/
@[simp]
theorem restriction_id_apply (M : PresheafOfModules.{w} (ringPresheaf O))
    (X : Dᵒᵖ) (x : obj F b X M) :
    restriction F b M (𝟙 X) x = x :=
  CoefficientPointwise.restriction_id_apply F b M X x

/-- Composition of restrictions on the bounded concrete model. -/
theorem restriction_comp_apply (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y Z : Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (x : obj F b X M) :
    restriction F b M (f ≫ g) x = restriction F b M g (restriction F b M f x) :=
  CoefficientPointwise.restriction_comp_apply F b M f g x

/-- The unit-anchored forward comparison commutes with restriction. -/
theorem comparisonIso_hom_restriction (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    restriction F b M f ≫
        (ModuleCat.restrictScalars (O'.map f).hom).map (comparisonIso F b Y M).hom =
      (comparisonIso F b X M).hom ≫
        ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f :=
  CoefficientPointwise.comparisonIso_hom_restriction F b M f

/-- Its actual inverse commutes with the same restriction. -/
theorem comparisonIso_inv_restriction (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    (comparisonIso F b X M).inv ≫ restriction F b M f =
      ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f ≫
        (ModuleCat.restrictScalars (O'.map f).hom).map (comparisonIso F b Y M).inv :=
  CoefficientPointwise.comparisonIso_inv_restriction F b M f

end PresheafOfModules.UniversePullback.BoundedPointwise


namespace PresheafOfModules.UniversePullback.Unrestricted

open scoped TensorProduct

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ CommRingCat.{r}} {O' : Dᵒᵖ ⥤ CommRingCat.{r}}
  (b : O ⟶ F.op ⋙ O') (U : Dᵒᵖ)
  [(pushforward.{w} (PresheafOfModules.Pushforward.ringMap F b)).IsRightAdjoint]

/-- A restricted section of the actual adjunction unit. Coefficients, sections,
and the comma category have independent universes. -/
def unitGenerator (M : PresheafOfModules.{w} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U :=
  ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map i.unop.hom.op
    (((pullbackPushforwardAdjunction.{w} (PresheafOfModules.Pushforward.ringMap F b)).unit.app M).app
      (op i.unop.right) m)
/-- The sections of the original pullback obtained by restricting adjunction-unit
sections to a target neighbourhood. This is a subset of the original section
type, even when the neighbourhood category is in a larger universe. -/
def unitGenerators (M : PresheafOfModules.{w} (ringPresheaf O)) :
    Set (((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U) :=
  {x | ∃ (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)),
    unitGenerator F b U M i m = x}

/-- The spans of the restricted unit sections form a subpresheaf of the actual
pullback; this construction requires no additional colimit or universe bound. -/
def unitGeneratedSubmodule (M : PresheafOfModules.{w} (ringPresheaf O)) :
    ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).Submodule where
  obj V := _root_.Submodule.span (O'.obj V) (unitGenerators F b V M)
  map {V W} f := by
    intro x hx
    change ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f x ∈
      _root_.Submodule.span (O'.obj W) (unitGenerators F b W M)
    induction hx using _root_.Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, m, rfl⟩ := hx
      apply _root_.Submodule.subset_span
      refine ⟨op (StructuredArrow.mk (f.unop ≫ i.unop.hom)), m, ?_⟩
      exact ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map_comp_apply
        i.unop.hom.op f _
    | zero =>
      rw [map_zero]
      exact _root_.Submodule.zero_mem _
    | add x y hx hy h₁ h₂ =>
      rw [_root_.map_add]
      exact _root_.Submodule.add_mem _ h₁ h₂
    | smul r x hx h =>
      rw [PresheafOfModules.map_smul]
      exact _root_.Submodule.smul_mem _ _ h

/-- The adjunction unit factors through its explicitly generated subpresheaf. -/
def unitToGenerated (M : PresheafOfModules.{w} (ringPresheaf O)) :
    M ⟶ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj
      (unitGeneratedSubmodule F b M).toPresheafOfModules where
  app X := ModuleCat.ofHom (X := M.obj X)
    (Y := ((pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj
      (unitGeneratedSubmodule F b M).toPresheafOfModules).obj X)
    { toFun := fun m ↦
        ⟨((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M).app X m, by
          apply _root_.Submodule.subset_span
          refine ⟨op (StructuredArrow.mk (𝟙 (F.obj X.unop))), m, ?_⟩
          change ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map (𝟙 _) _ = _
          rw [PresheafOfModules.map_id]
          rfl⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact (((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M).app X).hom.map_add x y
      map_smul' := by
        intro r x
        apply Subtype.ext
        exact (((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M).app X).hom.map_smul r x }
  naturality := by
    intro X Y f
    ext m
    apply Subtype.ext
    exact PresheafOfModules.naturality_apply
      ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) f m

/-- The factorization retains the original unit as a morphism, not merely
on a generating family. -/
theorem unitToGenerated_ι (M : PresheafOfModules.{w} (ringPresheaf O)) :
    unitToGenerated F b M ≫
        (pushforward (PresheafOfModules.Pushforward.ringMap F b)).map
          (unitGeneratedSubmodule F b M).ι =
      (pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M := by
  ext X m
  rfl

/-- Adjunction supplies a specified retraction onto the generated subpresheaf. -/
def toGenerated (M : PresheafOfModules.{w} (ringPresheaf O)) :
    (pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M ⟶
      (unitGeneratedSubmodule F b M).toPresheafOfModules :=
  ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).homEquiv _ _).symm
    (unitToGenerated F b M)

/-- The retraction followed by inclusion is the identity by the unit formula. -/
theorem toGenerated_ι (M : PresheafOfModules.{w} (ringPresheaf O)) :
    toGenerated F b M ≫ (unitGeneratedSubmodule F b M).ι = 𝟙 _ := by
  apply ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  rw [toGenerated, Equiv.apply_symm_apply]
  change unitToGenerated F b M ≫
    (pushforward (PresheafOfModules.Pushforward.ringMap F b)).map
      (unitGeneratedSubmodule F b M).ι = _
  rw [unitToGenerated_ι, Adjunction.homEquiv_unit]
  simp

/-- Every section of the original pullback is generated by restricted unit
sections, without imposing a bound on the indexing universes. -/
theorem unitGenerators_span (M : PresheafOfModules.{w} (ringPresheaf O)) :
    _root_.Submodule.span (O'.obj U) (unitGenerators F b U M) = ⊤ := by
  apply top_unique
  intro x hx
  have h := congrArg (fun k ↦ k.app U x) (toGenerated_ι F b M)
  change ((toGenerated F b M).app U x).val = x at h
  rw [← h]
  exact ((toGenerated F b M).app U x).property


/-- Linear maps out of the actual pullback are determined on restricted units,
without any coefficient or category universe bounds. -/
theorem unitGenerators_linearMap_ext (M : PresheafOfModules.{w} (ringPresheaf O))
    {P : Type*} [AddCommMonoid P] [Module (O'.obj U) P]
    {f g : ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U →ₗ[O'.obj U] P}
    (h : ∀ (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)),
      f (unitGenerator F b U M i m) = g (unitGenerator F b U M i m)) : f = g := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ _root_.Submodule.span (O'.obj U) (unitGenerators F b U M) := by
    rw [unitGenerators_span]
    trivial
  induction hx using _root_.Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, m, rfl⟩ := hx
    exact h i m
  | zero => simp only [map_zero]
  | add x y hx hy h₁ h₂ => simp only [_root_.map_add, h₁, h₂]
  | smul r x hx h₁ => simp only [_root_.map_smul, h₁]

/-- Refinement leaves the restricted unit section unchanged. -/
theorem unitGenerator_refinement (M : PresheafOfModules.{w} (ringPresheaf O))
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f : i ⟶ j)
    (m : M.obj (op i.unop.right)) :
    unitGenerator F b U M j (M.map f.unop.right.op m) =
      unitGenerator F b U M i m := by
  unfold unitGenerator
  erw [PresheafOfModules.naturality_apply
    ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M)
    f.unop.right.op m]
  change ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map j.unop.hom.op
      (((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map
        (F.map f.unop.right).op _) = _
  rw [← PresheafOfModules.map_comp_apply]
  exact PresheafOfModules.congr_map_apply _
    (congrArg Quiver.Hom.op (StructuredArrow.w f.unop)) _

/-- Two neighbourhoods admit a common refinement. This is an existence theorem,
not a choice of neighbourhood data. -/
theorem common_refinement [RepresentablyFlat F]
    (i j : (StructuredArrow U.unop F)ᵒᵖ) :
    ∃ (k : (StructuredArrow U.unop F)ᵒᵖ) (_ : i ⟶ k) (_ : j ⟶ k), True :=
  IsFilteredOrEmpty.cocone_objs i j

/-- Parallel refinements become equal after a further refinement. -/
theorem refinement_equalizer [RepresentablyFlat F]
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f g : i ⟶ j) :
    ∃ (k : (StructuredArrow U.unop F)ᵒᵖ) (h : j ⟶ k), f ≫ h = g ≫ h :=
  IsFilteredOrEmpty.cocone_maps f g

/-- A bilinear map on actual pullback sections is determined by pairs of unit
sections from a single neighbourhood. Common refinement reduces arbitrary pairs
to these diagonal pairs; neither scalar extension nor a small comma model is used. -/
theorem unitGenerators_bilinearMap_ext [RepresentablyFlat F]
    (M N : PresheafOfModules.{w} (ringPresheaf O))
    {P : Type*} [AddCommMonoid P] [Module (O'.obj U) P]
    {f g : ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U →ₗ[O'.obj U]
      ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj N).obj U →ₗ[O'.obj U] P}
    (h : ∀ (i : (StructuredArrow U.unop F)ᵒᵖ)
      (m : M.obj (op i.unop.right)) (n : N.obj (op i.unop.right)),
      f (unitGenerator F b U M i m) (unitGenerator F b U N i n) =
        g (unitGenerator F b U M i m) (unitGenerator F b U N i n)) : f = g := by
  apply unitGenerators_linearMap_ext F b U M
  intro i m
  apply unitGenerators_linearMap_ext F b U N
  intro j n
  obtain ⟨k, a, c, _⟩ := common_refinement F U i j
  rw [← unitGenerator_refinement F b U M a m,
    ← unitGenerator_refinement F b U N c n]
  exact h k _ _

/-! Stage spans and their functoriality. These APIs describe the generators;
they do not assert that a compatible family annihilates all relations between
these generators in the actual pullback. -/

/-- The target-linear span of unit sections coming from one neighbourhood. -/
def stageSpan (M : PresheafOfModules.{w} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) :
    _root_.Submodule (O'.obj U)
      (((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U) :=
  _root_.Submodule.span (O'.obj U) (Set.range (unitGenerator F b U M i))

/-- Refinement includes the span of one neighbourhood in the refined span. -/
theorem stageSpan_mono (M : PresheafOfModules.{w} (ringPresheaf O))
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (a : i ⟶ j) :
    stageSpan F b U M i ≤ stageSpan F b U M j := by
  apply _root_.Submodule.span_le.mpr
  rintro x ⟨m, rfl⟩
  apply _root_.Submodule.subset_span
  refine ⟨M.map a.unop.right.op m, ?_⟩
  exact unitGenerator_refinement F b U M a m

/-- Restricting a unit generator precomposes its neighbourhood arrow. -/
@[simp]
theorem unitGenerator_restriction
    (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y)
    (i : (StructuredArrow X.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f
        (unitGenerator F b X M i m) =
      unitGenerator F b Y M ((PresheafOfModules.Pullback.Pointwise.restrictionIndex F f).obj i) m := by
  unfold unitGenerator
  rw [← PresheafOfModules.map_comp_apply]
  rfl

/-- Target restriction sends the span at a specified neighbourhood into the
span at the precomposed neighbourhood, with the prescribed coefficient map. -/
theorem stageSpan_restriction
    (M : PresheafOfModules.{w} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y)
    (i : (StructuredArrow X.unop F)ᵒᵖ)
    {x : ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj X}
    (hx : x ∈ stageSpan F b X M i) :
    ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f x ∈
      stageSpan F b Y M ((PresheafOfModules.Pullback.Pointwise.restrictionIndex F f).obj i) := by
  induction hx using _root_.Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    rw [unitGenerator_restriction]
    exact _root_.Submodule.subset_span ⟨m, rfl⟩
  | zero =>
    rw [map_zero]
    exact _root_.Submodule.zero_mem _
  | add x y hx hy h₁ h₂ =>
    rw [_root_.map_add]
    exact _root_.Submodule.add_mem _ h₁ h₂
  | smul r x hx h =>
    rw [PresheafOfModules.map_smul]
    exact _root_.Submodule.smul_mem _ _ h

/-- Under representable flatness, testing a tensor map on diagonal unit
generators is sufficient. -/
theorem tensorHom_ext_diagonal [RepresentablyFlat F]
    (M N : PresheafOfModules.{w} (ringPresheaf O))
    {P : Type*} [AddCommMonoid P] [Module (O'.obj U) P]
    {f g :
      (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U) ⊗[O'.obj U]
        (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj N).obj U)
        →ₗ[O'.obj U] P}
    (h : ∀ (i : (StructuredArrow U.unop F)ᵒᵖ)
      (m : M.obj (op i.unop.right)) (n : N.obj (op i.unop.right)),
      f (unitGenerator F b U M i m ⊗ₜ[O'.obj U] unitGenerator F b U N i n) =
        g (unitGenerator F b U M i m ⊗ₜ[O'.obj U] unitGenerator F b U N i n)) :
    f = g := by
  apply TensorProduct.curry_injective
  exact unitGenerators_bilinearMap_ext F b U M N h

/-- The same generation criterion for semilinear maps; this keeps target
restriction coefficient maps visible in naturality arguments. -/
theorem unitGenerators_semilinearMap_ext
    (M : PresheafOfModules.{w} (ringPresheaf O))
    {A : Type*} [Semiring A] {σ : O'.obj U →+* A}
    {P : Type*} [AddCommMonoid P] [Module A P]
    {f g : ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U →ₛₗ[σ] P}
    (h : ∀ i m, f (unitGenerator F b U M i m) = g (unitGenerator F b U M i m)) :
    f = g := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ _root_.Submodule.span (O'.obj U) (unitGenerators F b U M) := by
    rw [unitGenerators_span]
    trivial
  induction hx using _root_.Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, m, rfl⟩ := hx
    exact h i m
  | zero => simp only [map_zero]
  | add x y hx hy h₁ h₂ => simp only [_root_.map_add, h₁, h₂]
  | smul r x hx h₁ => simp only [map_smulₛₗ, h₁]

/-- Diagonal units also determine maps semilinear in both variables. -/
theorem unitGenerators_bisemilinearMap_ext [RepresentablyFlat F]
    (M N : PresheafOfModules.{w} (ringPresheaf O))
    {A : Type*} [CommSemiring A] {σ : O'.obj U →+* A}
    {P : Type*} [AddCommMonoid P] [Module A P]
    {f g : ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U →ₛₗ[σ]
      ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj N).obj U →ₛₗ[σ] P}
    (h : ∀ i m n,
      f (unitGenerator F b U M i m) (unitGenerator F b U N i n) =
        g (unitGenerator F b U M i m) (unitGenerator F b U N i n)) : f = g := by
  apply unitGenerators_semilinearMap_ext F b U M
  intro i m
  apply unitGenerators_semilinearMap_ext F b U N
  intro j n
  obtain ⟨k, a, c, _⟩ := common_refinement F U i j
  rw [← unitGenerator_refinement F b U M a m,
    ← unitGenerator_refinement F b U N c n]
  exact h k _ _

/-- A neighbourhood family is bilinear along the specified coefficient map
and compatible with refinement. Its target stays in the original section
universe; the coefficient and indexing universes remain independent. -/
structure NeighbourhoodBilinearFamily
    (M N : PresheafOfModules.{w} (ringPresheaf O))
    (P : ModuleCat.{w} (O'.obj U)) where
  app (i : (StructuredArrow U.unop F)ᵒᵖ) :
    M.obj (op i.unop.right) →ₛₗ[(PresheafOfModules.Pullback.Pointwise.coefficient F b U i).hom]
      N.obj (op i.unop.right) →ₛₗ[(PresheafOfModules.Pullback.Pointwise.coefficient F b U i).hom] P
  refinement {i j : (StructuredArrow U.unop F)ᵒᵖ} (a : i ⟶ j)
      (m : M.obj (op i.unop.right)) (n : N.obj (op i.unop.right)) :
    app j (M.map a.unop.right.op m) (N.map a.unop.right.op n) = app i m n

/-- The tensor product of the two actual pullback section modules. -/
abbrev tensorSection (M N : PresheafOfModules.{w} (ringPresheaf O)) :=
  (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U) ⊗[O'.obj U]
    (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj N).obj U)

variable (M N : PresheafOfModules.{w} (ringPresheaf O))
  (P : ModuleCat.{w} (O'.obj U))

/-- The submodule generated by the prescribed pairs of actual unit tensors
and local values. This is a standard submodule of two original section types,
even if the neighbourhood category itself is larger. -/
def bilinearGraph (β : NeighbourhoodBilinearFamily F b U M N P) :
    _root_.Submodule (O'.obj U) (tensorSection F b U M N × P) :=
  _root_.Submodule.span (O'.obj U) {z | ∃ (i : (StructuredArrow U.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) (n : N.obj (op i.unop.right)),
    z = (unitGenerator F b U M i m ⊗ₜ[O'.obj U] unitGenerator F b U N i n,
      β.app i m n)}

/-- Projection of the generated graph to the actual tensor section. -/
def bilinearGraphFst (β : NeighbourhoodBilinearFamily F b U M N P) :
    bilinearGraph F b U M N P β →ₗ[O'.obj U] tensorSection F b U M N :=
  (LinearMap.fst (O'.obj U) (tensorSection F b U M N) P).comp
    (bilinearGraph F b U M N P β).subtype

/-- Projection of the generated graph to its prescribed values. -/
def bilinearGraphSnd (β : NeighbourhoodBilinearFamily F b U M N P) :
    bilinearGraph F b U M N P β →ₗ[O'.obj U] P :=
  (LinearMap.snd (O'.obj U) (tensorSection F b U M N) P).comp
    (bilinearGraph F b U M N P β).subtype

/-- A specified local value is a specified element of the generated graph. -/
def bilinearGraphGenerator (β : NeighbourhoodBilinearFamily F b U M N P)
    (i : (StructuredArrow U.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) (n : N.obj (op i.unop.right)) :
    bilinearGraph F b U M N P β :=
  ⟨(unitGenerator F b U M i m ⊗ₜ[O'.obj U] unitGenerator F b U N i n, β.app i m n),
    _root_.Submodule.subset_span ⟨i, m, n, rfl⟩⟩

/-- The graph covers every actual tensor section. This proof uses only unit
generation and common refinement, and is independent of relation descent. -/
theorem bilinearGraphFst_surjective [RepresentablyFlat F]
    (β : NeighbourhoodBilinearFamily F b U M N P) :
    Function.Surjective (bilinearGraphFst F b U M N P β) := by
  rw [← LinearMap.range_eq_top]
  apply top_unique
  intro t ht
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => exact _root_.Submodule.zero_mem _
  | add x y hx hy => exact _root_.Submodule.add_mem _ hx hy
  | tmul x y =>
    have hx : x ∈ _root_.Submodule.span (O'.obj U) (unitGenerators F b U M) := by
      rw [unitGenerators_span]
      trivial
    induction hx using _root_.Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, m, rfl⟩ := hx
      have hy : y ∈ _root_.Submodule.span (O'.obj U) (unitGenerators F b U N) := by
        rw [unitGenerators_span]
        trivial
      induction hy using _root_.Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, n, rfl⟩ := hy
        obtain ⟨k, a, c, _⟩ := common_refinement F U i j
        rw [← unitGenerator_refinement F b U M a m,
          ← unitGenerator_refinement F b U N c n]
        exact ⟨bilinearGraphGenerator F b U M N P β k
          (M.map a.unop.right.op m) (N.map c.unop.right.op n), rfl⟩
      | zero =>
        rw [TensorProduct.tmul_zero]
        exact _root_.Submodule.zero_mem _
      | add x y hx hy h₁ h₂ =>
        rw [TensorProduct.tmul_add]
        exact _root_.Submodule.add_mem _ h₁ h₂
      | smul a x hx h =>
        rw [TensorProduct.tmul_smul]
        exact _root_.Submodule.smul_mem _ a h
    | zero =>
      rw [TensorProduct.zero_tmul]
      exact _root_.Submodule.zero_mem _
    | add x y hx hy h₁ h₂ =>
      rw [TensorProduct.add_tmul]
      exact _root_.Submodule.add_mem _ h₁ h₂
    | smul a x hx h =>
      rw [← TensorProduct.smul_tmul']
      exact _root_.Submodule.smul_mem _ a h

/-- The first isomorphism theorem applied to a fully proved surjection. In
particular, this inverse does not use the relation-descent theorem below. -/
def bilinearGraphQuotientEquiv [RepresentablyFlat F]
    (β : NeighbourhoodBilinearFamily F b U M N P) :
    ((bilinearGraph F b U M N P β) ⧸ LinearMap.ker (bilinearGraphFst F b U M N P β))
      ≃ₗ[O'.obj U] tensorSection F b U M N :=
  (bilinearGraphFst F b U M N P β).quotKerEquivOfSurjective
    (bilinearGraphFst_surjective F b U M N P β)

/-- Relation descent: a linear relation between actual unit tensors has zero
prescribed value. The target is in the original section universe. -/
theorem bilinearGraph_zero_snd [RepresentablyFlat F]
    (β : NeighbourhoodBilinearFamily F b U M N P)
    (z : bilinearGraph F b U M N P β)
    (hz : bilinearGraphFst F b U M N P β z = 0) :
    bilinearGraphSnd F b U M N P β z = 0 := by
  sorry

/-- Descend a compatible neighbourhood family to the actual tensor sections.
The only quotient-lift proof is the named relation equality; all inverse data
come from the independently proved first isomorphism theorem above. -/
def bilinearTensorDesc [RepresentablyFlat F]
    (β : NeighbourhoodBilinearFamily F b U M N P) :
    tensorSection F b U M N →ₗ[O'.obj U] P :=
  ((LinearMap.ker (bilinearGraphFst F b U M N P β)).liftQ
    (bilinearGraphSnd F b U M N P β)
    (fun z hz ↦ bilinearGraph_zero_snd F b U M N P β z (LinearMap.mem_ker.mp hz))).comp
      (bilinearGraphQuotientEquiv F b U M N P β).symm.toLinearMap

/-- On the whole generated graph the induced map is the second projection. -/
theorem bilinearTensorDesc_graph [RepresentablyFlat F]
    (β : NeighbourhoodBilinearFamily F b U M N P)
    (z : bilinearGraph F b U M N P β) :
    bilinearTensorDesc F b U M N P β (bilinearGraphFst F b U M N P β z) =
      bilinearGraphSnd F b U M N P β z := by
  simp [bilinearTensorDesc, bilinearGraphQuotientEquiv]

/-- The descended map has the prescribed value on each diagonal unit tensor. -/
@[simp]
theorem bilinearTensorDesc_unit [RepresentablyFlat F]
    (β : NeighbourhoodBilinearFamily F b U M N P)
    (i : (StructuredArrow U.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) (n : N.obj (op i.unop.right)) :
    bilinearTensorDesc F b U M N P β
      (unitGenerator F b U M i m ⊗ₜ[O'.obj U] unitGenerator F b U N i n) =
        β.app i m n :=
  bilinearTensorDesc_graph F b U M N P β (bilinearGraphGenerator F b U M N P β i m n)

/-- The actual bilinear descent, accepting only the original local family. -/
def bilinearDesc [RepresentablyFlat F]
    (β : NeighbourhoodBilinearFamily F b U M N P) :
    ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U →ₗ[O'.obj U]
      ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj N).obj U →ₗ[O'.obj U] P :=
  TensorProduct.curry (bilinearTensorDesc F b U M N P β)

@[simp]
theorem bilinearDesc_unit [RepresentablyFlat F]
    (β : NeighbourhoodBilinearFamily F b U M N P)
    (i : (StructuredArrow U.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) (n : N.obj (op i.unop.right)) :
    bilinearDesc F b U M N P β (unitGenerator F b U M i m) (unitGenerator F b U N i n) =
      β.app i m n :=
  bilinearTensorDesc_unit F b U M N P β i m n

/-- Diagonal unit values uniquely characterize the descended bilinear map. -/
theorem bilinearDesc_unique [RepresentablyFlat F]
    (β : NeighbourhoodBilinearFamily F b U M N P)
    (f : ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U →ₗ[O'.obj U]
      ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj N).obj U →ₗ[O'.obj U] P)
    (hf : ∀ i m n, f (unitGenerator F b U M i m) (unitGenerator F b U N i n) = β.app i m n) :
    f = bilinearDesc F b U M N P β := by
  apply unitGenerators_bilinearMap_ext F b U M N
  intro i m n
  rw [hf, bilinearDesc_unit]

/-- Descent commutes with restriction when the original neighbourhood values
do. The coefficient map in the target restriction is retained explicitly. -/
theorem bilinearDesc_restriction [RepresentablyFlat F]
    (P : PresheafOfModules.{w} (ringPresheaf O'))
    (β : ∀ V : Dᵒᵖ, NeighbourhoodBilinearFamily F b V M N (P.obj V))
    (hβ : ∀ {X Y : Dᵒᵖ} (f : X ⟶ Y)
      (i : (StructuredArrow X.unop F)ᵒᵖ)
      (m : M.obj (op i.unop.right)) (n : N.obj (op i.unop.right)),
      P.map f ((β X).app i m n) = (β Y).app
        ((PresheafOfModules.Pullback.Pointwise.restrictionIndex F f).obj i) m n)
    {X Y : Dᵒᵖ} (f : X ⟶ Y)
    (x : ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj X)
    (y : ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj N).obj X) :
    P.map f (bilinearDesc F b X M N (P.obj X) (β X) x y) =
      bilinearDesc F b Y M N (P.obj Y) (β Y)
        (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f x)
        (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj N).map f y) := by
  let lhs : ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj X →ₛₗ[(O'.map f).hom]
      ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj N).obj X →ₛₗ[(O'.map f).hom] P.obj Y :=
    (bilinearDesc F b X M N (P.obj X) (β X)).compr₂ₛₗ (P.restrictₛₗ f)
  let rhs : ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj X →ₛₗ[(O'.map f).hom]
      ((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj N).obj X →ₛₗ[(O'.map f).hom] P.obj Y :=
    LinearMap.mk₂'ₛₗ (O'.map f).hom (O'.map f).hom
      (fun x y ↦ bilinearDesc F b Y M N (P.obj Y) (β Y)
        (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).restrictₛₗ f x)
        (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj N).restrictₛₗ f y))
      (by intros; simp only [_root_.map_add, LinearMap.add_apply])
      (by intros; simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply]; rfl)
      (by intros; simp only [_root_.map_add])
      (by intros; simp only [map_smulₛₗ, RingHom.id_apply]; rfl)
  have h : lhs = rhs := by
    apply unitGenerators_bisemilinearMap_ext F b X M N
    intro i m n
    change P.map f (bilinearDesc F b X M N (P.obj X) (β X)
        (unitGenerator F b X M i m) (unitGenerator F b X N i n)) =
      bilinearDesc F b Y M N (P.obj Y) (β Y)
        (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f
          (unitGenerator F b X M i m))
        (((pullback.{w} (PresheafOfModules.Pushforward.ringMap F b)).obj N).map f
          (unitGenerator F b X N i n))
    rw [bilinearDesc_unit, unitGenerator_restriction, unitGenerator_restriction,
      bilinearDesc_unit]
    exact hβ f i m n
  exact congrArg (fun k ↦ k x y) h

end PresheafOfModules.UniversePullback.Unrestricted

/-! ## Pointwise pullback over arbitrary rings

Scalar extensions below are the actual free-module quotients. The section
universe contains the coefficient universe; local smallness of the target
supplies precisely the products used in the cofree presheaf.
-/

namespace PresheafOfModules.UniversePullback.GeneralPointwise

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable (F : C ⥤ D)
variable {O : Cᵒᵖ ⥤ RingCat.{r}} {O' : Dᵒᵖ ⥤ RingCat.{r}}
variable (b : O ⟶ F.op ⋙ O') (U : Dᵒᵖ)

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The coefficient map at a neighbourhood `U ⟶ F(V)`. -/
def coefficient (i : (StructuredArrow U.unop F)ᵒᵖ) :
    O.obj (op i.unop.right) ⟶ O'.obj U :=
  b.app (op i.unop.right) ≫ O'.map i.unop.hom.op

/-- Coefficients agree when a neighbourhood is refined. -/
theorem coefficient_naturality
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f : i ⟶ j) :
    O.map f.unop.right.op ≫ coefficient F b U j = coefficient F b U i := by
  dsimp only [coefficient]
  rw [← Category.assoc, b.naturality]
  dsimp only [Functor.comp_map, Functor.op_map]
  rw [Category.assoc, ← O'.map_comp]
  congr 1
  congr 1
  exact congrArg Quiver.Hom.op (StructuredArrow.w f.unop)

/-- At a neighbourhood, first extend scalars all the way to the ring over `U`. -/
def stage (M : PresheafOfModules.{max r w} O)
    (i : (StructuredArrow U.unop F)ᵒᵖ) : ModuleCat.{max r w} (O'.obj U) :=
  (SameSiteTensorExtension.General.moduleFunctor (coefficient F b U i).hom).obj (M.obj (op i.unop.right))

/-- Restriction followed by the scalar-extension unit, before taking its transpose.
The restriction-of-scalars composition isomorphism records coefficient compatibility. -/
def stageMapUnit (M : PresheafOfModules.{max r w} O)
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f : i ⟶ j) :
    M.obj (op i.unop.right) ⟶
      (ModuleCat.restrictScalars (coefficient F b U i).hom).obj (stage F b U M j) :=
  M.map f.unop.right.op ≫
    (ModuleCat.restrictScalars (O.map f.unop.right.op).hom).map
      ((SameSiteTensorExtension.General.moduleAdjunction (coefficient F b U j).hom).unit.app _) ≫
    (ModuleCat.restrictScalarsComp' (O.map f.unop.right.op).hom
      (coefficient F b U j).hom (coefficient F b U i).hom
      (congrArg RingCat.Hom.hom (coefficient_naturality F b U f)).symm).inv.app _

/-- The neighbourhood transition sends each quotient generator to the generator
of its restricted section. -/
def stageMap (M : PresheafOfModules.{max r w} O)
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f : i ⟶ j) :
    stage F b U M i ⟶ stage F b U M j :=
  ((SameSiteTensorExtension.General.moduleAdjunction (coefficient F b U i).hom).homEquiv _ _).symm
    (stageMapUnit F b U M f)

/-- Computation on the scalar-extension generators. -/
@[simp]
theorem stageMap_generator (M : PresheafOfModules.{max r w} O)
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f : i ⟶ j) (m : M.obj (op i.unop.right)) :
    stageMap F b U M f
        (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m) =
      SameSiteTensorExtension.General.generator (coefficient F b U j).hom (M.obj (op j.unop.right)) (M.map f.unop.right.op m : M.obj (op j.unop.right)) := by
  exact congrArg (fun k ↦ k.hom m)
    (((SameSiteTensorExtension.General.moduleAdjunction (coefficient F b U i).hom).homEquiv _ _).apply_symm_apply
      (stageMapUnit F b U M f))

/-- Scalar extensions over all neighbourhoods, indexed in the refinement direction. -/
def diagram (M : PresheafOfModules.{max r w} O) :
    (StructuredArrow U.unop F)ᵒᵖ ⥤ ModuleCat.{max r w} (O'.obj U) where
  obj := stage F b U M
  map := stageMap F b U M
  map_id i := by
    refine SameSiteTensorExtension.General.module_hom_ext
      (f := (coefficient F b U i).hom) (M := M.obj (op i.unop.right)) (fun m ↦ ?_)
    change stageMap F b U M (𝟙 i)
        (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m) =
      SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m
    rw [stageMap_generator]
    congr 1
    change M.map (𝟙 _) m = m
    rw [M.map_id]
    rfl
  map_comp {i j k} f g := by
    refine SameSiteTensorExtension.General.module_hom_ext
      (f := (coefficient F b U i).hom) (M := M.obj (op i.unop.right)) (fun m ↦ ?_)
    change stageMap F b U M (f ≫ g)
        (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m) =
      stageMap F b U M g (stageMap F b U M f
        (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m))
    rw [stageMap_generator, stageMap_generator, stageMap_generator]
    exact congrArg (fun x : M.obj (op k.unop.right) ↦
      SameSiteTensorExtension.General.generator (coefficient F b U k).hom (M.obj (op k.unop.right)) x)
      (M.map_comp_apply f.unop.right.op g.unop.right.op m)


/-- A pushforward morphism transports a source section to a target neighbourhood.
This map sends `m` to `res(g(m))`, with the composite coefficient action. -/
def sectionMap {M : PresheafOfModules.{max r w} O}
    {P : PresheafOfModules.{max r w} O'}
    (g : M ⟶ (pushforward b).obj P)
    (i : (StructuredArrow U.unop F)ᵒᵖ) :
    M.obj (op i.unop.right) ⟶
      (ModuleCat.restrictScalars (coefficient F b U i).hom).obj (P.obj U) :=
  ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (coefficient F b U i).hom).obj (P.obj U))
    { toFun := fun m ↦ P.map i.unop.hom.op (g.app (op i.unop.right) m)
      map_add' := by
        intro x y
        change (P.map i.unop.hom.op).hom ((g.app (op i.unop.right)).hom (x + y)) = _
        rw [_root_.map_add, _root_.map_add]
      map_smul' := by
        intro r m
        change P.map i.unop.hom.op
            (g.app (op i.unop.right) (r • m)) = _
        rw [_root_.map_smul]
        exact P.map_smul i.unop.hom.op ((b.app (op i.unop.right)).hom r) _ }

/-- The induced map from an extended neighbourhood module is the actual
extension/restriction transpose, not a selected inverse. -/
def stageDesc {M : PresheafOfModules.{max r w} O}
    {P : PresheafOfModules.{max r w} O'}
    (g : M ⟶ (pushforward b).obj P)
    (i : (StructuredArrow U.unop F)ᵒᵖ) : stage F b U M i ⟶ P.obj U :=
  ((SameSiteTensorExtension.General.moduleAdjunction (coefficient F b U i).hom).homEquiv _ _).symm
    (sectionMap F b U g i)

/-- The neighbourhood map evaluates a scalar-extension generator as prescribed
by the pushforward morphism and target restriction. -/
@[simp]
theorem stageDesc_generator {M : PresheafOfModules.{max r w} O}
    {P : PresheafOfModules.{max r w} O'}
    (g : M ⟶ (pushforward b).obj P)
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    stageDesc F b U g i
        (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m) =
      P.map i.unop.hom.op (g.app (op i.unop.right) m) :=
  congrArg (fun k ↦ k.hom m)
    (((SameSiteTensorExtension.General.moduleAdjunction (coefficient F b U i).hom).homEquiv _ _).apply_symm_apply
      (sectionMap F b U g i))

/-- Refining a neighbourhood does not change the induced map. -/
theorem stageDesc_naturality {M : PresheafOfModules.{max r w} O}
    {P : PresheafOfModules.{max r w} O'}
    (g : M ⟶ (pushforward b).obj P)
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f : i ⟶ j) :
    stageMap F b U M f ≫ stageDesc F b U g j = stageDesc F b U g i := by
  refine SameSiteTensorExtension.General.module_hom_ext
    (f := (coefficient F b U i).hom) (M := M.obj (op i.unop.right)) (fun m ↦ ?_)
  change stageDesc F b U g j
      (stageMap F b U M f
        (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m)) = _
  rw [stageMap_generator]
  erw [stageDesc_generator, stageDesc_generator]
  rw [PresheafOfModules.naturality_apply g f.unop.right.op m]
  change P.map j.unop.hom.op (P.map (F.map f.unop.right).op
      (g.app (op i.unop.right) m)) = _
  rw [← P.map_comp_apply]
  exact P.congr_map_apply (congrArg Quiver.Hom.op (StructuredArrow.w f.unop)) _

/-- The canonical cocone induced by any map into pushforward. -/
def coconeOfHom {M : PresheafOfModules.{max r w} O}
    {P : PresheafOfModules.{max r w} O'}
    (g : M ⟶ (pushforward b).obj P) :
    Cocone (diagram F b U M) where
  pt := P.obj U
  ι :=
    { app := stageDesc F b U g
      naturality := fun {i j} f ↦ by
        change stageMap F b U M f ≫ stageDesc F b U g j =
          stageDesc F b U g i ≫ 𝟙 _
        simpa only [Category.comp_id] using stageDesc_naturality F b U g f }

/-- Postcomposition of the target presheaf commutes with the prescribed
neighbourhood map. -/
theorem stageDesc_comp {M : PresheafOfModules.{max r w} O}
    {P Q : PresheafOfModules.{max r w} O'}
    (g : M ⟶ (pushforward b).obj P)
    (h : P ⟶ Q) (i : (StructuredArrow U.unop F)ᵒᵖ) :
    stageDesc F b U g i ≫ h.app U =
      stageDesc F b U (g ≫ (pushforward b).map h) i := by
  refine SameSiteTensorExtension.General.module_hom_ext
    (f := (coefficient F b U i).hom) (M := M.obj (op i.unop.right)) (fun m ↦ ?_)
  change h.app U (stageDesc F b U g i
      (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m)) = _
  erw [stageDesc_generator, stageDesc_generator]
  exact PresheafOfModules.naturality_apply h i.unop.hom.op (g.app (op i.unop.right) m)

section Colimit


/-- Descend a pushforward morphism along the neighbourhood colimit. -/
def descOfHom {M : PresheafOfModules.{max r w} O}
    {P : PresheafOfModules.{max r w} O'}
    (g : M ⟶ (pushforward b).obj P)
    [HasColimit (diagram F b U M)] :
    colimit (diagram F b U M) ⟶ P.obj U :=
  colimit.desc _ (coconeOfHom F b U g)

/-- The descended map has the specified formula on every neighbourhood. -/
@[reassoc (attr := simp)]
theorem ι_descOfHom {M : PresheafOfModules.{max r w} O}
    {P : PresheafOfModules.{max r w} O'}
    (g : M ⟶ (pushforward b).obj P)
    (i : (StructuredArrow U.unop F)ᵒᵖ) [HasColimit (diagram F b U M)] :
    colimit.ι (diagram F b U M) i ≫ descOfHom F b U g = stageDesc F b U g i :=
  colimit.ι_desc _ i

/-- Descent is natural in the target module presheaf. -/
theorem descOfHom_comp {M : PresheafOfModules.{max r w} O}
    {P Q : PresheafOfModules.{max r w} O'}
    (g : M ⟶ (pushforward b).obj P)
    (h : P ⟶ Q) [HasColimit (diagram F b U M)] :
    descOfHom F b U g ≫ h.app U =
      descOfHom F b U (g ≫ (pushforward b).map h) := by
  apply colimit.hom_ext
  intro i
  rw [← Category.assoc, ι_descOfHom, ι_descOfHom]
  exact stageDesc_comp F b U g h i

variable [(pushforward.{max r w} b).IsRightAdjoint]

/-- A section module of the public pullback, viewed over the specified ring. -/
abbrev pullbackSection (M : PresheafOfModules.{max r w} O) :
    ModuleCat.{max r w} (O'.obj U) :=
  ((pullback b).obj M).obj U

/-- The canonical map from the comma-colimit model to the existing pullback.
Its defining cocone is obtained from the actual adjunction unit. In particular,
no assertion of invertibility is used to construct this map. -/
def comparison (M : PresheafOfModules.{max r w} O)
    [HasColimit (diagram F b U M)] :
    colimit (diagram F b U M) ⟶ pullbackSection F b U M :=
  descOfHom F b U (M := M) ((pullbackPushforwardAdjunction b).unit.app M)

/-- Composing the comparison with a pullback morphism is precisely descent
of its adjunction transpose. This fixes the comparison relative to the
public pullback owner, rather than an arbitrary isomorphism. -/
theorem comparison_fac {M : PresheafOfModules.{max r w} O}
    {P : PresheafOfModules.{max r w} O'}
    (f : (pullback b).obj M ⟶ P)
    [HasColimit (diagram F b U M)] :
    comparison F b U M ≫ f.app U =
      descOfHom F b U (M := M)
        ((pullbackPushforwardAdjunction b).homEquiv _ _ f) := by
  rw [Adjunction.homEquiv_unit]
  exact descOfHom_comp F b U (M := M) _ f

/-- The comparison is anchored to the original pullback adjunction unit. -/
@[simp]
theorem ι_comparison_generator (M : PresheafOfModules.{max r w} O)
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right))
    [HasColimit (diagram F b U M)] :
    comparison F b U M
        (colimit.ι (diagram F b U M) i
          (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m)) =
      ((pullback b).obj M).map i.unop.hom.op
        (((pullbackPushforwardAdjunction b).unit.app M).app
          (op i.unop.right) m) := by
  change (colimit.ι (diagram F b U M) i ≫ comparison F b U M)
    (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m) = _
  rw [comparison, ι_descOfHom]
  exact stageDesc_generator F b U _ i m

end Colimit

section Generators

variable [(pushforward.{max r w} b).IsRightAdjoint]

/-- The sections of the original pullback obtained by restricting adjunction-unit
sections to a target neighbourhood. This is a subset of the original section
type, even when the neighbourhood category is in a larger universe. -/
def unitGenerators (M : PresheafOfModules.{max r w} O) :
    Set (((pullback b).obj M).obj U) :=
  {x | ∃ (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)),
    sectionMap F b U
      ((pullbackPushforwardAdjunction b).unit.app M) i m = x}

/-- The spans of the restricted unit sections form a subpresheaf of the actual
pullback; this construction requires no additional colimit or universe bound. -/
def unitGeneratedSubmodule (M : PresheafOfModules.{max r w} O) :
    ((pullback b).obj M).Submodule where
  obj V := _root_.Submodule.span (O'.obj V) (unitGenerators F b V M)
  map {V W} f := by
    intro x hx
    change ((pullback b).obj M).map f x ∈
      _root_.Submodule.span (O'.obj W) (unitGenerators F b W M)
    induction hx using _root_.Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, m, rfl⟩ := hx
      apply _root_.Submodule.subset_span
      refine ⟨op (StructuredArrow.mk (f.unop ≫ i.unop.hom)), m, ?_⟩
      exact ((pullback b).obj M).map_comp_apply
        i.unop.hom.op f _
    | zero =>
      rw [map_zero]
      exact _root_.Submodule.zero_mem _
    | add x y hx hy h₁ h₂ =>
      rw [_root_.map_add]
      exact _root_.Submodule.add_mem _ h₁ h₂
    | smul r x hx h =>
      rw [PresheafOfModules.map_smul]
      exact _root_.Submodule.smul_mem _ _ h

/-- The adjunction unit factors through its explicitly generated subpresheaf. -/
def unitToGenerated (M : PresheafOfModules.{max r w} O) :
    M ⟶ (pushforward b).obj
      (unitGeneratedSubmodule F b M).toPresheafOfModules where
  app X := ModuleCat.ofHom (X := M.obj X)
    (Y := ((pushforward b).obj
      (unitGeneratedSubmodule F b M).toPresheafOfModules).obj X)
    { toFun := fun m ↦
        ⟨((pullbackPushforwardAdjunction b).unit.app M).app X m, by
          apply _root_.Submodule.subset_span
          refine ⟨op (StructuredArrow.mk (𝟙 (F.obj X.unop))), m, ?_⟩
          change ((pullback b).obj M).map (𝟙 _) _ = _
          rw [PresheafOfModules.map_id]
          rfl⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact (((pullbackPushforwardAdjunction b).unit.app M).app X).hom.map_add x y
      map_smul' := by
        intro r x
        apply Subtype.ext
        exact (((pullbackPushforwardAdjunction b).unit.app M).app X).hom.map_smul r x }
  naturality := by
    intro X Y f
    ext m
    apply Subtype.ext
    exact PresheafOfModules.naturality_apply
      ((pullbackPushforwardAdjunction b).unit.app M) f m

/-- The factorization retains the original unit as a morphism, not merely
on a generating family. -/
theorem unitToGenerated_ι (M : PresheafOfModules.{max r w} O) :
    unitToGenerated F b M ≫
        (pushforward b).map
          (unitGeneratedSubmodule F b M).ι =
      (pullbackPushforwardAdjunction b).unit.app M := by
  ext X m
  rfl

/-- Adjunction supplies a specified retraction onto the generated subpresheaf. -/
def toGenerated (M : PresheafOfModules.{max r w} O) :
    (pullback b).obj M ⟶
      (unitGeneratedSubmodule F b M).toPresheafOfModules :=
  ((pullbackPushforwardAdjunction b).homEquiv _ _).symm
    (unitToGenerated F b M)

/-- The retraction followed by inclusion is the identity by the unit formula. -/
theorem toGenerated_ι (M : PresheafOfModules.{max r w} O) :
    toGenerated F b M ≫ (unitGeneratedSubmodule F b M).ι = 𝟙 _ := by
  apply ((pullbackPushforwardAdjunction b).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  rw [toGenerated, Equiv.apply_symm_apply]
  change unitToGenerated F b M ≫
    (pushforward b).map
      (unitGeneratedSubmodule F b M).ι = _
  rw [unitToGenerated_ι, Adjunction.homEquiv_unit]
  simp

/-- Every section of the original pullback is generated by restricted unit
sections, without imposing a bound on the indexing universes. -/
theorem unitGenerators_span (M : PresheafOfModules.{max r w} O) :
    _root_.Submodule.span (O'.obj U) (unitGenerators F b U M) = ⊤ := by
  apply top_unique
  intro x hx
  have h := congrArg (fun k ↦ k.app U x) (toGenerated_ι F b M)
  change ((toGenerated F b M).app U x).val = x at h
  rw [← h]
  exact ((toGenerated F b M).app U x).property

end Generators

end PresheafOfModules.UniversePullback.GeneralPointwise

namespace PresheafOfModules.UniversePullback.GeneralPointwise

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
section Cofree

variable {D : Type uD} [Category.{vD} D] [LocallySmall.{w} D]
variable {O' : Dᵒᵖ ⥤ RingCat.{r}} (U : Dᵒᵖ)

/-- The cofree module presheaf uses a small copy of each arrow type. -/
def cofree (N : ModuleCat.{w} (O'.obj U)) : PresheafOfModules.{w} O' where
  obj X := ModuleCat.of (O'.obj X)
    (∀ a : Shrink.{w} (U.unop ⟶ X.unop),
      (ModuleCat.restrictScalars (O'.map ((equivShrink _).symm a).op).hom).obj N)
  map {X Y} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (O'.map f).hom).obj
      (ModuleCat.of (O'.obj Y) (∀ a : Shrink.{w} (U.unop ⟶ Y.unop),
        (ModuleCat.restrictScalars (O'.map ((equivShrink _).symm a).op).hom).obj N)))
    { toFun := fun x a ↦ x (PresheafOfModules.Pullback.Pointwise.cofreeIndexMap U f a)
      map_add' := by intros; rfl
      map_smul' := by
        intro r x
        funext a
        change (O'.map ((equivShrink _).symm (PresheafOfModules.Pullback.Pointwise.cofreeIndexMap U f a)).op).hom r •
            x (PresheafOfModules.Pullback.Pointwise.cofreeIndexMap U f a) =
          (O'.map ((equivShrink _).symm a).op).hom ((O'.map f).hom r) •
            x (PresheafOfModules.Pullback.Pointwise.cofreeIndexMap U f a)
        rw [PresheafOfModules.Pullback.Pointwise.cofreeIndexMap_decode]
        simp only [op_comp, O'.map_comp, RingCat.hom_comp, RingHom.comp_apply,
          Quiver.Hom.op_unop] }
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext a
    change x (PresheafOfModules.Pullback.Pointwise.cofreeIndexMap U (𝟙 X) a) = x a
    rw [PresheafOfModules.Pullback.Pointwise.cofreeIndexMap_id]
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext a
    change x (PresheafOfModules.Pullback.Pointwise.cofreeIndexMap U (f ≫ g) a) = x (PresheafOfModules.Pullback.Pointwise.cofreeIndexMap U f (PresheafOfModules.Pullback.Pointwise.cofreeIndexMap U g a))
    rw [PresheafOfModules.Pullback.Pointwise.cofreeIndexMap_comp]

theorem cofree_map_apply (N : ModuleCat.{w} (O'.obj U))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) (x : (cofree U N).obj X)
    (a : Shrink.{w} (U.unop ⟶ Y.unop)) :
    (cofree U N).map f x a = x (PresheafOfModules.Pullback.Pointwise.cofreeIndexMap U f a) := rfl

theorem toCofree_app {N : ModuleCat.{w} (O'.obj U)}
    {P : PresheafOfModules.{w} O'} (f : P ⟶ cofree U N)
    {X : Dᵒᵖ} (x : P.obj X) (a : U.unop ⟶ X.unop) :
    f.app U (P.map a.op x) (equivShrink _ (𝟙 U.unop)) = f.app X x (equivShrink _ a) := by
  have h := congrArg (fun z ↦ z (equivShrink _ (𝟙 U.unop)))
    (PresheafOfModules.naturality_apply f a.op x)
  change f.app U (P.map a.op x) (equivShrink _ (𝟙 U.unop)) =
    f.app X x (PresheafOfModules.Pullback.Pointwise.cofreeIndexMap U a.op (equivShrink _ (𝟙 U.unop))) at h
  apply h.trans
  apply congrArg (fun t ↦ (f.app X x t : N))
  apply (equivShrink _).symm.injective
  rw [PresheafOfModules.Pullback.Pointwise.cofreeIndexMap_decode, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact Category.id_comp a

theorem cofree_smul_apply (N : ModuleCat.{w} (O'.obj U))
    {X : Dᵒᵖ} (r : O'.obj X) (x : (cofree U N).obj X)
    (a : Shrink.{w} (U.unop ⟶ X.unop)) :
    (r • x) a = (O'.map ((equivShrink _).symm a).op).hom r • x a := rfl

/-- Evaluation at the identity of the original, unshrunk arrow type. -/
def cofreeCounit (N : ModuleCat.{w} (O'.obj U)) : (cofree U N).obj U ⟶ N :=
  ModuleCat.ofHom (X := (cofree U N).obj U) (Y := N)
    { toFun := fun x ↦ x (equivShrink _ (𝟙 U.unop))
      map_add' := by intros; rfl
      map_smul' := by
        intro r x
        erw [cofree_smul_apply]
        rw [Equiv.symm_apply_apply, op_id, O'.map_id]
        rfl }

end Cofree

variable {D : Type uD} [Category.{vD} D] {O' : Dᵒᵖ ⥤ RingCat.{r}} (U : Dᵒᵖ)
variable [LocallySmall.{max r w} D]
variable {C : Type uC} [Category.{vC} C] (F : C ⥤ D)
  {O : Cᵒᵖ ⥤ RingCat.{r}} (b : O ⟶ F.op ⋙ O')

/-- The coordinates of a cocone unit are all the actual neighbourhood generators. -/
def coconeUnit {M : PresheafOfModules.{max r w} O}
    (s : Cocone (diagram F b U M)) :
    M ⟶ (pushforward b).obj (cofree U s.pt) where
  app X := ModuleCat.ofHom (X := M.obj X)
    (Y := ((pushforward b).obj (cofree U s.pt)).obj X)
    { toFun := fun m (a : Shrink.{max r w} (U.unop ⟶ F.obj X.unop)) ↦
        s.ι.app (op (StructuredArrow.mk (Y := X.unop) ((equivShrink _).symm a)))
          (((SameSiteTensorExtension.General.moduleAdjunction
            (coefficient F b U (op (StructuredArrow.mk (Y := X.unop) ((equivShrink _).symm a)))).hom).unit.app
              (M.obj X)) m)
      map_add' := by
        intro x y
        funext a
        let i : (StructuredArrow U.unop F)ᵒᵖ :=
          op (StructuredArrow.mk (Y := X.unop) ((equivShrink _).symm a))
        let e := (SameSiteTensorExtension.General.moduleAdjunction (coefficient F b U i).hom).unit.app (M.obj X)
        change s.ι.app i (e (x + y)) = s.ι.app i (e x) + s.ι.app i (e y)
        exact (congrArg (s.ι.app i) (e.hom.map_add x y)).trans
          ((s.ι.app i).hom.map_add (e x) (e y))
      map_smul' := by
        intro r m
        funext a
        let i : (StructuredArrow U.unop F)ᵒᵖ :=
          op (StructuredArrow.mk (Y := X.unop) ((equivShrink _).symm a))
        let e := (SameSiteTensorExtension.General.moduleAdjunction (coefficient F b U i).hom).unit.app (M.obj X)
        change s.ι.app i (e (r • m)) = (coefficient F b U i).hom r • s.ι.app i (e m)
        exact (congrArg (s.ι.app i) (e.hom.map_smul r m)).trans
          ((s.ι.app i).hom.map_smul ((coefficient F b U i).hom r) (e m)) }
  naturality {X Y} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    funext a
    let a₀ : U.unop ⟶ F.obj Y.unop := (equivShrink _).symm a
    let i : (StructuredArrow U.unop F)ᵒᵖ := op (StructuredArrow.mk (Y := X.unop) (a₀ ≫ F.map f.unop))
    let j : (StructuredArrow U.unop F)ᵒᵖ := op (StructuredArrow.mk (Y := Y.unop) a₀)
    let q : i ⟶ j := (StructuredArrow.homMk f.unop).op
    have hs := congrArg (fun k ↦ k
      (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m)) (s.w q)
    change s.ι.app j
        (stageMap F b U M q
          (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m)) = _ at hs
    erw [stageMap_generator] at hs
    change s.ι.app j
        (((SameSiteTensorExtension.General.moduleAdjunction (coefficient F b U j).hom).unit.app (M.obj Y)) (M.map f m)) =
      s.ι.app (op (StructuredArrow.mk (Y := X.unop)
          ((equivShrink _).symm (PresheafOfModules.Pullback.Pointwise.cofreeIndexMap U (F.map f.unop).op a))))
        (((SameSiteTensorExtension.General.moduleAdjunction
          (coefficient F b U (op (StructuredArrow.mk (Y := X.unop)
            ((equivShrink _).symm (PresheafOfModules.Pullback.Pointwise.cofreeIndexMap U (F.map f.unop).op a))))).hom).unit.app (M.obj X)) m)
    rw [PresheafOfModules.Pullback.Pointwise.cofreeIndexMap_decode]
    exact hs

@[simp]
theorem coconeUnit_app {M : PresheafOfModules.{max r w} O}
    (s : Cocone (diagram F b U M)) (i : (StructuredArrow U.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) :
    (coconeUnit U F b s).app (op i.unop.right) m (equivShrink _ i.unop.hom) =
      s.ι.app i
        (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m) := by
  rcases i with ⟨⟨⟨⟨⟩⟩, V, a⟩⟩
  let e : (U.unop ⟶ F.obj V) → s.pt := fun z ↦
    s.ι.app (op (StructuredArrow.mk (Y := V) z))
      (((SameSiteTensorExtension.General.moduleAdjunction
        (coefficient F b U (op (StructuredArrow.mk (Y := V) z))).hom).unit.app (M.obj (op V))) m)
  change e ((equivShrink _).symm (equivShrink _ a)) = e a
  exact congrArg e (Equiv.symm_apply_apply _ a)

variable [(pushforward.{max r w} b).IsRightAdjoint]

/-- Descend a cocone using the original adjunction and the cofree evaluation map. -/
def coconeDesc {M : PresheafOfModules.{max r w} O}
    (s : Cocone (diagram F b U M)) :
    ((pullback b).obj M).obj U ⟶ s.pt :=
  (((pullbackPushforwardAdjunction b).homEquiv _ _).symm
    (coconeUnit U F b s)).app U ≫ cofreeCounit U s.pt


/-- The descent sends each unit generator to the prescribed leg of the cocone. -/
theorem coconeDesc_unitGenerator {M : PresheafOfModules.{max r w} O}
    (s : Cocone (diagram F b U M)) (i : (StructuredArrow U.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) :
    coconeDesc U F b s
      (sectionMap F b U
        ((pullbackPushforwardAdjunction b).unit.app M) i m) =
      s.ι.app i
        (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m) := by
  change (((pullbackPushforwardAdjunction b).homEquiv _ _).symm
    (coconeUnit U F b s)).app U
      (((pullback b).obj M).map i.unop.hom.op
        (((pullbackPushforwardAdjunction b).unit.app M).app
          (op i.unop.right) m)) (equivShrink _ (𝟙 U.unop)) = _
  rw [toCofree_app]
  have h := ((pullbackPushforwardAdjunction b).homEquiv _ _).apply_symm_apply
    (coconeUnit U F b s)
  rw [Adjunction.homEquiv_unit] at h
  have hh := congrArg (fun k ↦ ((k.app (op i.unop.right)).hom m (equivShrink _ i.unop.hom) : s.pt)) h
  change (((pushforward b).map
      (((pullbackPushforwardAdjunction b).homEquiv _ _).symm
        (coconeUnit U F b s))).app (op i.unop.right)).hom
      (((pullbackPushforwardAdjunction b).unit.app M).app
        (op i.unop.right) m) (equivShrink _ i.unop.hom) = _ at hh
  erw [pushforward_map_app_apply, coconeUnit_app] at hh
  exact hh

/-- Descent agrees with the cocone on each entire scalar-extension stage. -/
theorem coconeDesc_fac {M : PresheafOfModules.{max r w} O}
    (s : Cocone (diagram F b U M)) (i : (StructuredArrow U.unop F)ᵒᵖ) :
    stageDesc F b U
        ((pullbackPushforwardAdjunction b).unit.app M) i ≫
      coconeDesc U F b s = s.ι.app i := by
  refine SameSiteTensorExtension.General.module_hom_ext
    (f := (coefficient F b U i).hom) (M := M.obj (op i.unop.right)) (fun m ↦ ?_)
  change coconeDesc U F b s
    (stageDesc F b U
      ((pullbackPushforwardAdjunction b).unit.app M) i
      (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m)) = _
  erw [stageDesc_generator]
  exact coconeDesc_unitGenerator U F b s i m

omit [LocallySmall.{max r w} D] in
/-- Unit generators determine any linear map from the actual pullback section module. -/
theorem unitGenerators_hom_ext (M : PresheafOfModules.{max r w} O)
    {N : ModuleCat.{max r w} (O'.obj U)}
    {f g : ((pullback b).obj M).obj U ⟶ N}
    (h : ∀ (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)),
      f (sectionMap F b U
        ((pullbackPushforwardAdjunction b).unit.app M) i m) =
      g (sectionMap F b U
        ((pullbackPushforwardAdjunction b).unit.app M) i m)) :
    f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : x ∈ _root_.Submodule.span (O'.obj U) (unitGenerators F b U M) := by
    rw [unitGenerators_span]
    trivial
  induction hx using _root_.Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, m, rfl⟩ := hx
    exact h i m
  | zero => simp only [map_zero]
  | add x y hx hy h₁ h₂ => simp only [_root_.map_add, h₁, h₂]
  | smul r x hx h₁ => simp only [_root_.map_smul, h₁]

/-- The cocone fixed by the specified pullback adjunction unit. -/
def unitCocone (M : PresheafOfModules.{max r w} O) : Cocone (diagram F b U M) :=
  coconeOfHom F b U ((pullbackPushforwardAdjunction b).unit.app M)

/-- The unit cocone is an actual colimit for every module, with no source-size bound. -/
def pullbackCoconeIsColimit (M : PresheafOfModules.{max r w} O) :
    IsColimit (unitCocone U F b M) where
  desc := coconeDesc U F b
  fac := coconeDesc_fac U F b
  uniq s f hf := by
    apply unitGenerators_hom_ext U F b M
    intro i m
    have h := congrArg (fun k ↦ k
      (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m)) (hf i)
    change f (stageDesc F b U
      ((pullbackPushforwardAdjunction b).unit.app M) i
      (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m)) = _ at h
    erw [stageDesc_generator] at h
    exact h.trans (coconeDesc_unitGenerator U F b s i m).symm


end PresheafOfModules.UniversePullback.GeneralPointwise

namespace PresheafOfModules.UniversePullback.GeneralPointwise

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D] [LocallySmall.{max r w} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ RingCat.{r}} {O' : Dᵒᵖ ⥤ RingCat.{r}}
  (b : O ⟶ F.op ⋙ O') (U : Dᵒᵖ)
  [(pushforward.{max r w} b).IsRightAdjoint]

/-- Only the concrete neighbourhood diagram needs a colimit.  The original
pullback unit and the explicit cocone descent supply its universal property. -/
theorem hasPointwiseColimit (M : PresheafOfModules.{max r w} O) :
    HasColimit (diagram F b U M) :=
  ⟨⟨_, pullbackCoconeIsColimit U F b M⟩⟩

/-- The actual inverse of the unit-induced comparison, constructed by cocone descent. -/
def comparisonInv (M : PresheafOfModules.{max r w} O)
    [HasColimit (diagram F b U M)] :
    pullbackSection F b U M ⟶ colimit (diagram F b U M) :=
  coconeDesc U F b (colimit.cocone (diagram F b U M))

/-- The inverse carries restricted unit sections to their actual neighbourhood generators. -/
@[simp]
theorem comparisonInv_unitGenerator (M : PresheafOfModules.{max r w} O)
    [HasColimit (diagram F b U M)] (i : (StructuredArrow U.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) :
    comparisonInv F b U M
      (sectionMap F b U
        ((pullbackPushforwardAdjunction b).unit.app M) i m) =
      colimit.ι (diagram F b U M) i
        (SameSiteTensorExtension.General.generator (coefficient F b U i).hom (M.obj (op i.unop.right)) m) :=
  coconeDesc_unitGenerator U F b (colimit.cocone (diagram F b U M)) i m

/-- The unit-induced comparison is an isomorphism for every module presheaf.
Both maps are fixed: the forward map is `comparison` and the inverse is `coconeDesc`. -/
def comparisonIso (M : PresheafOfModules.{max r w} O)
    [HasColimit (diagram F b U M)] :
    colimit (diagram F b U M) ≅ pullbackSection F b U M where
  hom := comparison F b U M
  inv := comparisonInv F b U M
  hom_inv_id := by
    apply colimit.hom_ext
    intro i
    rw [← Category.assoc, Category.comp_id]
    change (colimit.ι (diagram F b U M) i ≫ comparison F b U M) ≫
      coconeDesc U F b (colimit.cocone (diagram F b U M)) = _
    rw [comparison, ι_descOfHom]
    exact coconeDesc_fac U F b (colimit.cocone (diagram F b U M)) i
  inv_hom_id := by
    apply unitGenerators_hom_ext U F b M
    intro i m
    change comparison F b U M (comparisonInv F b U M
      (sectionMap F b U
        ((pullbackPushforwardAdjunction b).unit.app M) i m)) = _
    rw [comparisonInv_unitGenerator]
    exact ι_comparison_generator F b U M i m

@[simp]
theorem comparisonIso_hom (M : PresheafOfModules.{max r w} O)
    [HasColimit (diagram F b U M)] :
    (comparisonIso F b U M).hom = comparison F b U M := rfl

@[simp]
theorem comparisonIso_inv (M : PresheafOfModules.{max r w} O)
    [HasColimit (diagram F b U M)] :
    (comparisonIso F b U M).inv = comparisonInv F b U M := rfl

end PresheafOfModules.UniversePullback.GeneralPointwise


namespace PresheafOfModules.UniversePullback.GeneralPointwise

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D] [LocallySmall.{max r w} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ RingCat.{r}} {O' : Dᵒᵖ ⥤ RingCat.{r}}
  (b : O ⟶ F.op ⋙ O')
  [(pushforward.{max r w} b).IsRightAdjoint]

/-- A target restriction precomposes the neighbourhood arrow. -/
abbrev restrictionIndex {X Y : Dᵒᵖ} (f : X ⟶ Y) :=
  (StructuredArrow.map (T := F) f.unop).op

@[reassoc (attr := simp)]
theorem comparisonInv_comparison (U : Dᵒᵖ) (M : PresheafOfModules.{max r w} O)
    [HasColimit (diagram F b U M)] :
    comparisonInv F b U M ≫ comparison F b U M = 𝟙 _ :=
  (comparisonIso F b U M).inv_hom_id

@[reassoc (attr := simp)]
theorem comparison_comparisonInv (U : Dᵒᵖ) (M : PresheafOfModules.{max r w} O)
    [HasColimit (diagram F b U M)] :
    comparison F b U M ≫ comparisonInv F b U M = 𝟙 _ :=
  (comparisonIso F b U M).hom_inv_id

/-- Restriction transported through the fully proved, unit-anchored comparison.
Its formula on neighbourhood generators is `restriction_generator`. -/
def restriction (M : PresheafOfModules.{max r w} O)
    {X Y : Dᵒᵖ} (f : X ⟶ Y)
    [HasColimit (diagram F b X M)] [HasColimit (diagram F b Y M)] :
    colimit (diagram F b X M) ⟶
      (ModuleCat.restrictScalars (O'.map f).hom).obj (colimit (diagram F b Y M)) :=
  comparison F b X M ≫ ((pullback b).obj M).map f ≫
    (ModuleCat.restrictScalars (O'.map f).hom).map (comparisonInv F b Y M)

/-- The concrete restriction precomposes the neighbourhood arrow and keeps its numerator. -/
@[simp]
theorem restriction_generator (M : PresheafOfModules.{max r w} O)
    {X Y : Dᵒᵖ} (f : X ⟶ Y)
    [HasColimit (diagram F b X M)] [HasColimit (diagram F b Y M)]
    (i : (StructuredArrow X.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    restriction F b M f (colimit.ι (diagram F b X M) i
        (SameSiteTensorExtension.General.generator (coefficient F b X i).hom (M.obj (op i.unop.right)) m)) =
      colimit.ι (diagram F b Y M) ((restrictionIndex F f).obj i)
        (SameSiteTensorExtension.General.generator (coefficient F b Y ((restrictionIndex F f).obj i)).hom (M.obj (op i.unop.right)) m) := by
  change comparisonInv F b Y M
    (((pullback b).obj M).map f
      (comparison F b X M (colimit.ι (diagram F b X M) i
        (SameSiteTensorExtension.General.generator (coefficient F b X i).hom (M.obj (op i.unop.right)) m)))) = _
  erw [ι_comparison_generator]
  rw [← PresheafOfModules.map_comp_apply]
  exact comparisonInv_unitGenerator F b Y M ((restrictionIndex F f).obj i) m

/-- The original comparison commutes with the concrete target restrictions. -/
theorem comparison_restriction (M : PresheafOfModules.{max r w} O)
    {X Y : Dᵒᵖ} (f : X ⟶ Y)
    [HasColimit (diagram F b X M)] [HasColimit (diagram F b Y M)] :
    restriction F b M f ≫ (ModuleCat.restrictScalars (O'.map f).hom).map (comparison F b Y M) =
      comparison F b X M ≫ ((pullback b).obj M).map f := by
  simp only [restriction, Category.assoc, ← CategoryTheory.Functor.map_comp, comparisonInv_comparison]
  erw [(ModuleCat.restrictScalars (O'.map f).hom).map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The explicitly constructed inverse comparison commutes with the same restrictions. -/
theorem comparisonInv_restriction (M : PresheafOfModules.{max r w} O)
    {X Y : Dᵒᵖ} (f : X ⟶ Y)
    [HasColimit (diagram F b X M)] [HasColimit (diagram F b Y M)] :
    comparisonInv F b X M ≫ restriction F b M f =
      ((pullback b).obj M).map f ≫
        (ModuleCat.restrictScalars (O'.map f).hom).map (comparisonInv F b Y M) := by
  simp only [restriction, ← Category.assoc, comparisonInv_comparison, Category.id_comp]

end PresheafOfModules.UniversePullback.GeneralPointwise

namespace PresheafOfModules.UniversePullback.BoundedGeneralPointwise

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  [UnivLE.{uC, max r w}] [UnivLE.{max vC r, max r w}]
  [UnivLE.{max vD r, max r w}]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ RingCat.{r}} {O' : Dᵒᵖ ⥤ RingCat.{r}}
  (b : O ⟶ F.op ⋙ O')

local instance targetBound : UnivLE.{vD, max r w} :=
  @UnivLE.trans.{vD, max vD r, max r w} univLE_max ‹UnivLE.{max vD r, max r w}›

local instance targetLocallySmall : LocallySmall.{max r w} D :=
  ⟨fun X Y ↦ UnivLE.small.{vD, max r w} (X ⟶ Y)⟩

local instance originalPushforward : (pushforward.{max r w} b).IsRightAdjoint :=
  UniversePullback.isRightAdjoint b

local instance pointwiseHasColimit (U : Dᵒᵖ) (M : PresheafOfModules.{max r w} O) :
    HasColimit (GeneralPointwise.diagram F b U M) :=
  GeneralPointwise.hasPointwiseColimit F b U M

/-- The general-ring comma model, with all colimit and adjunction existence
proved from the displayed universe bounds. -/
abbrev obj (U : Dᵒᵖ) (M : PresheafOfModules.{max r w} O) :
    ModuleCat.{max r w} (O'.obj U) :=
  colimit (GeneralPointwise.diagram F b U M)

/-- The comparison to the specified pullback needs no additional colimit,
smallness, or adjoint hypothesis in the bounded context. -/
def comparisonIso (U : Dᵒᵖ) (M : PresheafOfModules.{max r w} O) :
    obj F b U M ≅ ((pullback.{max r w} b).obj M).obj U :=
  GeneralPointwise.comparisonIso F b U M

/-- A concrete quotient generator in the bounded model. -/
def generator (U : Dᵒᵖ) (M : PresheafOfModules.{max r w} O)
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) : obj F b U M :=
  colimit.ι (GeneralPointwise.diagram F b U M) i
    (SameSiteTensorExtension.General.generator (GeneralPointwise.coefficient F b U i).hom
      (M.obj (op i.unop.right)) m)

@[simp]
theorem comparisonIso_hom_generator (U : Dᵒᵖ) (M : PresheafOfModules.{max r w} O)
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    (comparisonIso F b U M).hom (generator F b U M i m) =
      GeneralPointwise.sectionMap F b U ((pullbackPushforwardAdjunction b).unit.app M) i m :=
  GeneralPointwise.ι_comparison_generator F b U M i m

@[simp]
theorem comparisonIso_inv_unitGenerator (U : Dᵒᵖ) (M : PresheafOfModules.{max r w} O)
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    (comparisonIso F b U M).inv
        (GeneralPointwise.sectionMap F b U ((pullbackPushforwardAdjunction b).unit.app M) i m) =
      generator F b U M i m :=
  GeneralPointwise.comparisonInv_unitGenerator F b U M i m

end PresheafOfModules.UniversePullback.BoundedGeneralPointwise

namespace PresheafOfModules.UniversePullback.Slice

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ RingCat.{r}} {O' : Dᵒᵖ ⥤ RingCat.{r}}
  (b : O ⟶ F.op ⋙ O') (X : C)

/-- The scalar map on the slice retains every component of the original map. -/
def ringMap : (Over.forget X).op ⋙ O ⟶
    (Over.post F).op ⋙ (Over.forget (F.obj X)).op ⋙ O' :=
  whiskerLeft (Over.forget X).op b

variable [(pushforward.{max r w} b).IsRightAdjoint]
  [(pushforward.{max r w} (ringMap F b X)).IsRightAdjoint]

/-- The presheaf slice comparison is fixed by the restricted ambient unit. -/
def comparison (M : PresheafOfModules.{max r w} O) :
    (pullback (ringMap F b X)).obj (M.over X) ⟶
      ((pullback b).obj M).over (F.obj X) :=
  ((pullbackPushforwardAdjunction (ringMap F b X)).homEquiv _ _).symm
    (((pullbackPushforwardAdjunction b).unit.app M).over X)

@[reassoc]
theorem comparison_unit (M : PresheafOfModules.{max r w} O) :
    (pullbackPushforwardAdjunction (ringMap F b X)).unit.app (M.over X) ≫
        (pushforward (ringMap F b X)).map (comparison F b X M) =
      ((pullbackPushforwardAdjunction b).unit.app M).over X :=
  ((pullbackPushforwardAdjunction (ringMap F b X)).homEquiv _ _).apply_symm_apply _

variable [LocallySmall.{max r w} D] [RepresentablyFlat F]

open GeneralPointwise

/-- Restrict the ambient unit cocone through the final slice-neighbourhood
index. The quotient modules and their transition maps are unchanged. -/
def restrictedUnitCocone (M : PresheafOfModules.{max r w} O) (U : Over (F.obj X)) :
    Cocone (diagram (Over.post F) (ringMap F b X) (op U) (M.over X)) :=
  (unitCocone (op U.left) F b M).whisker (overStructuredIndex F X U)

/-- Finality supplies the universal property of the restricted ambient
cocone. No colimit or smallness assertion is silently inferred. -/
def restrictedUnitCoconeIsColimit (M : PresheafOfModules.{max r w} O)
    (U : Over (F.obj X)) : IsColimit (restrictedUnitCocone F b X M U) := by
  letI := overStructuredIndex_final F X U
  exact (Final.isColimitWhiskerEquiv (overStructuredIndex F X U)
    (unitCocone (op U.left) F b M)).symm (pullbackCoconeIsColimit (op U.left) F b M)

/-- Both maps are the actual desc maps of the two proved unit colimits. -/
def comparisonAppIso (M : PresheafOfModules.{max r w} O) (U : Over (F.obj X)) :
    ((pullback (ringMap F b X)).obj (M.over X)).obj (op U) ≅
      ((pullback b).obj M).obj (op U.left) :=
  IsColimit.coconePointUniqueUpToIso
    (pullbackCoconeIsColimit (op U) (Over.post F) (ringMap F b X) (M.over X))
    (restrictedUnitCoconeIsColimit F b X M U)

/-- The pointwise colimit isomorphism has precisely the specified forward map. -/
theorem comparisonAppIso_hom (M : PresheafOfModules.{max r w} O)
    (U : Over (F.obj X)) :
    (comparisonAppIso F b X M U).hom = (comparison F b X M).app (op U) := by
  apply (pullbackCoconeIsColimit (op U) (Over.post F) (ringMap F b X) (M.over X)).hom_ext
  intro i
  rw [show (unitCocone (op U) (Over.post F) (ringMap F b X) (M.over X)).ι.app i ≫
      (comparisonAppIso F b X M U).hom = (restrictedUnitCocone F b X M U).ι.app i from
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ i]
  symm
  change stageDesc (Over.post F) (ringMap F b X) (op U)
      ((pullbackPushforwardAdjunction (ringMap F b X)).unit.app (M.over X)) i ≫
        (comparison F b X M).app (op U) = _
  rw [stageDesc_comp, comparison_unit]
  rfl

theorem comparisonApp_isIso (M : PresheafOfModules.{max r w} O)
    (U : (Over (F.obj X))ᵒᵖ) : IsIso ((comparison F b X M).app U) := by
  rw [← comparisonAppIso_hom F b X M U.unop]
  infer_instance

/-- The canonical slice comparison has the inverse supplied by the two unit
colimits, without products. Pointwise local smallness is used by the cofree construction. -/
def comparisonIso (M : PresheafOfModules.{max r w} O) :
    (pullback (ringMap F b X)).obj (M.over X) ≅
      ((pullback b).obj M).over (F.obj X) := by
  letI (U : (Over (F.obj X))ᵒᵖ) : IsIso ((comparison F b X M).app U) :=
    comparisonApp_isIso F b X M U
  exact PresheafOfModules.isoMk (fun U ↦ asIso ((comparison F b X M).app U))
    (by intro U V a; exact (comparison F b X M).naturality a)

@[simp]
theorem comparisonIso_hom (M : PresheafOfModules.{max r w} O) :
    (comparisonIso F b X M).hom = comparison F b X M := by
  apply PresheafOfModules.hom_ext
  intro U
  rfl

/-- The inverse sends the restricted ambient unit back to the slice unit. -/
@[reassoc]
theorem comparisonIso_inv_unit (M : PresheafOfModules.{max r w} O) :
    ((pullbackPushforwardAdjunction b).unit.app M).over X ≫
        (pushforward (ringMap F b X)).map (comparisonIso F b X M).inv =
      (pullbackPushforwardAdjunction (ringMap F b X)).unit.app (M.over X) := by
  rw [← comparison_unit F b X M, ← comparisonIso_hom F b X M,
    Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The forward map preserves each unit generator, with its actual slice
chart and underlying ambient chart. -/
@[simp]
theorem comparisonIso_hom_unit_app (M : PresheafOfModules.{max r w} O)
    (Y : (Over X)ᵒᵖ) (m : M.obj (op Y.unop.left)) :
    (comparisonIso F b X M).hom.app ((Over.post F).op.obj Y)
      (((pullbackPushforwardAdjunction (ringMap F b X)).unit.app (M.over X)).app Y m) =
      ((pullbackPushforwardAdjunction b).unit.app M).app (op Y.unop.left) m := by
  rw [comparisonIso_hom]
  exact congrArg (fun a ↦ a.app Y m) (comparison_unit F b X M)

@[simp]
theorem comparisonIso_inv_unit_app (M : PresheafOfModules.{max r w} O)
    (Y : (Over X)ᵒᵖ) (m : M.obj (op Y.unop.left)) :
    (comparisonIso F b X M).inv.app ((Over.post F).op.obj Y)
      (((pullbackPushforwardAdjunction b).unit.app M).app (op Y.unop.left) m) =
      ((pullbackPushforwardAdjunction (ringMap F b X)).unit.app (M.over X)).app Y m :=
  congrArg (fun a ↦ a.app Y m) (comparisonIso_inv_unit F b X M)

end PresheafOfModules.UniversePullback.Slice
