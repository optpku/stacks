module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.Algebra.Homology.DerivedCategory.Ext.ShortExactClassification
public import ReasLib.Algebra.Homology.DerivedCategory.Ext.TwoTermFactorization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.OnSheaf
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.Free
import ReasLib.Algebra.Category.ModuleCat.Sheaf.UniverseLift
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Conormal classes of polynomial presentations on ringed sites

Maps from the conormal source of a polynomial presentation determine derived extension
classes of its presentation model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf
open SheafOfModules.RingedSite
open scoped DerivedExt

noncomputable section

universe c v w x

namespace SheafOfModules.RingedSite.NaiveCotangent

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {A B : Sheaf J CommRingCat.{w}}
variable (φ : A ⟶ B)
variable (G : SheafOfModules (ringSheaf J (Under.mk φ).right))
variable [derivedCategory : HasDerivedCategory (SheafOfModules (ringSheaf J (Under.mk φ).right))]

-- Keep the free-differential implementation private to avoid exporting square-zero names.
set_option backward.privateInPublic true

namespace Presentation

omit derivedCategory in
/-- The presentation model, with its actual support in degrees `-1` and `0`. -/
def ofGeneratorsTwoTerm
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ)) :
    TwoTermComplex (SheafOfModules.{w} (ringSheaf J (Under.mk φ).right)) where
  K := ofGenerators E α
  isStrictlyLE := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    rcases i with n | n
    · cases n with
      | zero =>
        change (0 : ℤ) < 0 at hi
        omega
      | succ n => exact Limits.isZero_zero _
    · cases n with
      | zero => omega
      | succ n => exact Limits.isZero_zero _
  isStrictlyGE := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    rcases i with n | n
    · cases n with
      | zero =>
        change (0 : ℤ) < -1 at hi
        omega
      | succ n => exact Limits.isZero_zero _
    · cases n with
      | zero => omega
      | succ n => exact Limits.isZero_zero _

@[expose] private def differentialsFreeIsoImpl
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ)) :
    conormalTensorTerm (FreeAlgebra.base A E)
        (FreeAlgebra.evaluation (Under.mk φ) E α).right ≅
      (SheafOfModules.freeOnSheaf (ringSheaf J B)).obj E :=
  (extendAlong (FreeAlgebra.evaluation (Under.mk φ) E α).right).mapIso
      (SheafOfModules.RingedSite.RelativeDifferentials.Free.iso A E).symm ≪≫
    SheafOfModules.RingedSite.RelativeDifferentials.Free.extendIso
      (FreeAlgebra.underlying A E) B
      (FreeAlgebra.evaluation (Under.mk φ) E α).right E

@[expose] private def localModuleHomEquiv (E : Sheaf J (Type w))
    (N : SheafOfModules.{w} (ringSheaf J B)) :
    (((SheafOfModules.freeOnSheaf (ringSheaf J B)).obj E) ⟶ N) ≃
      (E.obj ⟶ N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
  SheafOfModules.RingedSite.RelativeDifferentials.Free.moduleHomEquiv B E N

@[expose] private def localModuleGenerator (E : Sheaf J (Type w)) :
    E.obj ⟶ ((SheafOfModules.freeOnSheaf (ringSheaf J B)).obj E).val.presheaf ⋙
      CategoryTheory.forget AddCommGrpCat :=
  SheafOfModules.RingedSite.RelativeDifferentials.Free.moduleGenerator B E

omit derivedCategory in
private theorem localModuleHomEquiv_apply (E : Sheaf J (Type w))
    {N : SheafOfModules.{w} (ringSheaf J B)}
    (f : ((SheafOfModules.freeOnSheaf (ringSheaf J B)).obj E) ⟶ N)
    (U : Cᵒᵖ) (e : E.obj.obj U) :
    (localModuleHomEquiv E N f).app U e =
      f.val.app U ((localModuleGenerator E).app U e) :=
  SheafOfModules.RingedSite.RelativeDifferentials.Free.moduleHomEquiv_apply B E f U e

/-- The actual degree-zero conormal tensor term is free on the chosen sheaf of
polynomial generators. Freeness here does not assert global projectivity. -/
def differentialsFreeIso
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ)) :
    conormalTensorTerm (FreeAlgebra.base A E)
        (FreeAlgebra.evaluation (Under.mk φ) E α).right ≅
      (SheafOfModules.freeOnSheaf (ringSheaf J B)).obj E :=
  differentialsFreeIsoImpl φ E α

/-- The free-module identification applies to the term of the presentation complex itself. -/
def degreeZeroFreeIso
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ)) :
    (ofGenerators E α).X 0 ≅
      (SheafOfModules.freeOnSheaf (ringSheaf J B)).obj E :=
  differentialsFreeIso φ E α

/-- The canonical generator of the differential term, using its actual free-module
identification rather than a basis of global sections. -/
def differentialsGenerator
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ)) :
    E.obj ⟶ ((ofGenerators E α).X 0).val.presheaf ⋙
      CategoryTheory.forget AddCommGrpCat :=
  localModuleHomEquiv E _
    (degreeZeroFreeIso φ E α).inv

/-- Forget a module sheaf to its sheaf of local elements. -/
def moduleElements : SheafOfModules.{w} (ringSheaf J B) ⥤ Sheaf J (Type w) :=
  SheafOfModules.toSheaf (ringSheaf J B) ⋙
    sheafCompose J (CategoryTheory.forget AddCommGrpCat)

/-- The universal differential assignment as a map of sheaves of sets. -/
def differentialsGeneratorSheaf
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ)) :
    E ⟶ (moduleElements (B := B)).obj ((ofGenerators E α).X 0) :=
  ObjectProperty.homMk (differentialsGenerator φ E α)

/-- The refined generators are exactly `E ×_Ω H`, formed in sheaves of sets. -/
def obstructionRefinement
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    Sheaf J (Type w) :=
  Limits.pullback (differentialsGeneratorSheaf φ E α) ((moduleElements (B := B)).map p)

/-- The refined assignment evaluates the original label of each pair. -/
def obstructionRefinementAssignment
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    obstructionRefinement φ E α p ⟶ FreeAlgebra.Presentation.generators (Under.mk φ) :=
  Limits.pullback.fst _ _ ≫ α

omit derivedCategory in
/-- The defining square records the chosen local lift of every refined generator. -/
theorem obstructionRefinement_condition
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    Limits.pullback.fst (differentialsGeneratorSheaf φ E α) ((moduleElements (B := B)).map p) ≫
        differentialsGeneratorSheaf φ E α =
      Limits.pullback.snd (differentialsGeneratorSheaf φ E α) ((moduleElements (B := B)).map p) ≫
        (moduleElements (B := B)).map p :=
  Limits.pullback.condition

omit derivedCategory in
/-- The first projection of the refinement is locally surjective for any
quotient of module sheaves. This does not require a global section of the quotient. -/
theorem obstructionRefinement_fst_isLocallySurjective
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0)
    [Epi p] :
    IsLocallySurjective (Limits.pullback.fst
      (differentialsGeneratorSheaf φ E α) ((moduleElements (B := B)).map p)) := by
  have hp := UniverseLift.FixedCoefficients.isLocallySurjective_of_epi
    (ringSheaf J B) p
  constructor
  intro U e
  apply J.superset_covering _
    (hp.imageSieve_mem ((differentialsGeneratorSheaf φ E α).hom.app _ e))
  intro V i hi
  obtain ⟨t, ht⟩ := hi
  let ev := sheafToPresheaf J (Type w) ⋙
    (CategoryTheory.evaluation Cᵒᵖ (Type w)).obj (Opposite.op V)
  have hpb := (IsPullback.of_hasPullback
    (differentialsGeneratorSheaf φ E α) ((moduleElements (B := B)).map p)).map ev
  obtain ⟨z, hz, _⟩ := CategoryTheory.Limits.Types.exists_of_isPullback hpb
    (E.obj.map i.op e) t
    ((NatTrans.naturality_apply (differentialsGeneratorSheaf φ E α).hom i.op e).trans ht.symm)
  exact ⟨z, hz⟩

omit derivedCategory in
/-- Apply local surjectivity of the refinement projection to a short exact representative. -/
theorem obstructionRefinement_fst_isLocallySurjective_of_shortExact
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (i : G ⟶ H)
    (p : H ⟶ (ofGenerators E α).X 0) (z : i ≫ p = 0)
    (h : (ShortComplex.mk i p z).ShortExact) :
    IsLocallySurjective (Limits.pullback.fst
      (differentialsGeneratorSheaf φ E α) ((moduleElements (B := B)).map p)) := by
  letI : Epi p := h.epi_g
  exact obstructionRefinement_fst_isLocallySurjective φ E α p

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
omit derivedCategory in
/-- A locally surjective generator assignment stays locally surjective under
obstruction refinement. In particular this applies to the canonical assignment. -/
theorem obstructionRefinementAssignment_isLocallySurjective
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0)
    [Epi p] [IsLocallySurjective α] :
    IsLocallySurjective (obstructionRefinementAssignment φ E α p) := by
  letI : IsLocallySurjective (Limits.pullback.fst
    (differentialsGeneratorSheaf φ E α) ((moduleElements (B := B)).map p)) :=
    obstructionRefinement_fst_isLocallySurjective φ E α p
  exact Sheaf.isLocallySurjective_comp _ _


omit derivedCategory in
/-- Obstruction refinement preserves local surjectivity of evaluation, even
when the original assignment of generators is not locally surjective. -/
theorem obstructionRefinement_evaluation_isLocallySurjective
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0)
    [Epi p] [IsLocallySurjective (FreeAlgebra.evaluation (Under.mk φ) E α).right] :
    IsLocallySurjective (FreeAlgebra.evaluation (Under.mk φ)
      (obstructionRefinement φ E α p) (obstructionRefinementAssignment φ E α p)).right := by
  let g := Limits.pullback.fst (differentialsGeneratorSheaf φ E α)
    ((moduleElements (B := B)).map p)
  letI : IsLocallySurjective g := obstructionRefinement_fst_isLocallySurjective φ E α p
  letI := reindexMiddle_isLocallySurjective (A := A) g
  have h := Sheaf.isLocallySurjective_comp (reindexMiddle (A := A) g)
    (FreeAlgebra.evaluation (Under.mk φ) E α).right
  rw [reindexMiddle_evaluation] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
omit derivedCategory in
/-- The refined evaluation is locally surjective whenever the original
assignment is locally surjective (including the canonical presentation). -/
theorem obstructionRefinement_evaluation_isLocallySurjective_of_assignment
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0)
    [Epi p] [IsLocallySurjective α] :
    IsLocallySurjective (FreeAlgebra.evaluation (Under.mk φ)
      (obstructionRefinement φ E α p) (obstructionRefinementAssignment φ E α p)).right := by
  letI := obstructionRefinementAssignment_isLocallySurjective φ E α p
  infer_instance

/-- The new presentation complex maps to the old one by the first projection
on generator labels. No inverse to a quasi-isomorphism is used. -/
def obstructionRefinementComparison
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    ofGenerators (obstructionRefinement φ E α p)
      (obstructionRefinementAssignment φ E α p) ⟶ ofGenerators E α :=
  reindexMap (Limits.pullback.fst (differentialsGeneratorSheaf φ E α)
    ((moduleElements (B := B)).map p)) α

omit derivedCategory in
/-- The first-projection comparison commutes with the canonical complex map. -/
theorem obstructionRefinementComparison_comp_toCanonicalMap
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    obstructionRefinementComparison φ E α p ≫ toCanonicalMap E α =
      toCanonicalMap (obstructionRefinement φ E α p)
        (obstructionRefinementAssignment φ E α p) :=
  reindexMap_comp_toCanonicalMap _ α

/-- The first-projection comparison also commutes after passage to the derived category. -/
theorem obstructionRefinementComparison_comp_derivedComparison
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    DerivedCategory.Q.map (obstructionRefinementComparison φ E α p) ≫
      derivedComparison E α =
        derivedComparison (obstructionRefinement φ E α p)
          (obstructionRefinementAssignment φ E α p) :=
  reindexMap_comp_derivedComparison _ α

omit derivedCategory in
/-- The refinement comparison respects the degree-zero single inclusions. -/
theorem obstructionRefinementComparison_inclusion
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    TwoTermComplex.inclusion (ofGeneratorsTwoTerm φ
        (obstructionRefinement φ E α p) (obstructionRefinementAssignment φ E α p)) ≫
        obstructionRefinementComparison φ E α p =
      (CochainComplex.singleFunctor _ 0).map
        ((obstructionRefinementComparison φ E α p).f 0) ≫
        TwoTermComplex.inclusion (ofGeneratorsTwoTerm φ E α) := by
  apply HomologicalComplex.from_single_hom_ext
  simp [TwoTermComplex.inclusion, ofGeneratorsTwoTerm, CochainComplex.singleFunctor,
    CochainComplex.singleFunctors, HomologicalComplex.single_map_f_self]

/-- Freeness extends the second projection to a module map; no global lifting
property is assumed. -/
def obstructionRefinementLift
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    (SheafOfModules.freeOnSheaf (ringSheaf J B)).obj
      (obstructionRefinement φ E α p) ⟶ H :=
  (localModuleHomEquiv
    (obstructionRefinement φ E α p) H).symm
      (Limits.pullback.snd (differentialsGeneratorSheaf φ E α)
        ((moduleElements (B := B)).map p)).hom

/-- The map from the refined differential term to the old one is induced on
local generators by the first projection of `E ×_Ω H`. -/
def obstructionRefinementMap
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    (SheafOfModules.freeOnSheaf (ringSheaf J B)).obj
      (obstructionRefinement φ E α p) ⟶ (ofGenerators E α).X 0 :=
  (localModuleHomEquiv
    (obstructionRefinement φ E α p) _).symm
      ((Limits.pullback.fst (differentialsGeneratorSheaf φ E α)
        ((moduleElements (B := B)).map p)) ≫ differentialsGeneratorSheaf φ E α).hom

omit derivedCategory in
/-- The differential generator is the scalar-extension image of the differential
of the corresponding polynomial variable. -/
theorem differentialsGenerator_apply
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    (U : Cᵒᵖ) (e : E.obj.obj U) :
    (differentialsGenerator φ E α).app U e =
      ((extendRestrictAdj (FreeAlgebra.evaluation (Under.mk φ) E α).right).unit.app
        (relativeDifferentials (FreeAlgebra.base A E))).val.app U
          ((relativeDifferential (FreeAlgebra.base A E)).d
            ((FreeAlgebra.generator A E).hom.app U e)) := by
  rw [differentialsGenerator, localModuleHomEquiv_apply]
  exact RelativeDifferentials.Free.extendedIso_inv_generator A E B
    (FreeAlgebra.evaluation (Under.mk φ) E α).right U e

omit derivedCategory in
private theorem identityExtension_hom_adj (M : SheafOfModules (ringSheaf J B)) :
    (extendRestrictAdj (𝟙 B)).homEquiv _ _ ((extendIdIso B).hom.app M) =
      (SheafOfModules.Restriction.idIso' (ringSheafMap (𝟙 B))
        (ringSheafMap_id B)).hom.app M := by
  dsimp only [extendIdIso]
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  exact Category.id_comp _

omit derivedCategory in
private theorem identityRestriction_hom_apply
    (M : SheafOfModules (ringSheaf J B)) (U : Cᵒᵖ) (m : M.val.obj U) :
    ((SheafOfModules.Restriction.idIso' (ringSheafMap (𝟙 B))
      (ringSheafMap_id B)).hom.app M).val.app U m = m := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
omit derivedCategory in
/-- Relabelling a presentation carries each differential generator to the
old generator with its relabelled index. -/
theorem reindexMap_differentialsGenerator
    {E' E : Sheaf J (Type w)} (g : E' ⟶ E)
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ)) :
    differentialsGenerator φ E' (g ≫ α) ≫
        Functor.whiskerRight
          ((PresheafOfModules.toPresheaf (ringSheaf J B).obj).map
            ((reindexMap g α).f 0).val)
          (CategoryTheory.forget AddCommGrpCat) =
      g.hom ≫ differentialsGenerator φ E α := by
  have hid (K : CochainComplex (SheafOfModules (ringSheaf J B)) ℤ) :
      ((extendComplexIdIso B).inv.app K).f 0 =
        (extendIdIso B).inv.app (K.X 0) := by
    simp [extendComplexIdIso]
  have hm : (extendRestrictAdj (𝟙 B)).homEquiv _ _
      (Hom.Differentials.map (reindexHom g α)) =
      (SheafOfModules.Restriction.idIso' (ringSheafMap (𝟙 B))
        (ringSheafMap_id B)).hom.app _ ≫
        (restrictionAlong (𝟙 B)).map ((reindexMap g α).f 0) := by
    calc
      _ = (extendRestrictAdj (𝟙 B)).homEquiv _ _
          ((extendIdIso B).hom.app _ ≫ (reindexMap g α).f 0) := by
        congr 1
        erw [reindexMap_f_zero, hid]
        simp
      _ = _ := by
        erw [Adjunction.homEquiv_naturality_right, identityExtension_hom_adj]
  ext U e
  change ((reindexMap g α).f 0).val.app U
    ((differentialsGenerator φ E' (g ≫ α)).app U e) =
      (differentialsGenerator φ E α).app U (g.hom.app U e)
  rw [differentialsGenerator_apply, differentialsGenerator_apply]
  have h := Hom.Differentials.map_adj_unit_d (reindexHom g α) U
    ((FreeAlgebra.generator A E').hom.app U e)
  change ((extendRestrictAdj (𝟙 B)).homEquiv _ _
    (Hom.Differentials.map (reindexHom g α))).val.app U _ = _ at h
  erw [hm] at h
  have hg := congrArg (fun k ↦ k.hom.app U e)
    (FreeAlgebra.evaluation_generator (FreeAlgebra.obj A E) E'
      (g ≫ FreeAlgebra.generator A E))
  change (reindexMiddle g).hom.app U ((FreeAlgebra.generator A E').hom.app U e) =
    (FreeAlgebra.generator A E).hom.app U (g.hom.app U e) at hg
  simp only [reindexHom, hg] at h
  change ((reindexMap g α).f 0).val.app U
    (((SheafOfModules.Restriction.idIso' (ringSheafMap (𝟙 B))
      (ringSheafMap_id B)).hom.app ((ofGenerators E' (g ≫ α)).X 0)).val.app U _) = _ at h
  rw [identityRestriction_hom_apply] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
omit derivedCategory in
/-- Under the explicit free-module identification, the degree-zero component
of the refinement comparison is precisely the map induced by the first projection. -/
theorem obstructionRefinementComparison_f_zero
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    (degreeZeroFreeIso φ (obstructionRefinement φ E α p)
      (obstructionRefinementAssignment φ E α p)).inv ≫
        (obstructionRefinementComparison φ E α p).f 0 =
      obstructionRefinementMap φ E α p := by
  apply (localModuleHomEquiv (obstructionRefinement φ E α p) _).injective
  rw [obstructionRefinementMap, Equiv.apply_symm_apply]
  have h := reindexMap_differentialsGenerator φ
    (Limits.pullback.fst (differentialsGeneratorSheaf φ E α)
      ((moduleElements (B := B)).map p)) α
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro e
  rw [localModuleHomEquiv_apply]
  change ((obstructionRefinementComparison φ E α p).f 0).val.app U
    ((degreeZeroFreeIso φ _ (obstructionRefinementAssignment φ E α p)).inv.val.app U
      ((localModuleGenerator (obstructionRefinement φ E α p)).app U e)) = _
  have he := localModuleHomEquiv_apply (obstructionRefinement φ E α p)
    (degreeZeroFreeIso φ _ (obstructionRefinementAssignment φ E α p)).inv U e
  exact (congrArg (fun z ↦ ((obstructionRefinementComparison φ E α p).f 0).val.app U z)
    he.symm).trans (congrArg (fun k ↦ k.app U e) h)

omit derivedCategory in
/-- The induced map on free modules factors through `H`, by the defining
fiber-product equation on local generators. -/
theorem obstructionRefinementLift_comp
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    obstructionRefinementLift φ E α p ≫ p = obstructionRefinementMap φ E α p := by
  apply (localModuleHomEquiv
    (obstructionRefinement φ E α p) _).injective
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro e
  rw [localModuleHomEquiv_apply]
  change p.val.app U
    ((obstructionRefinementLift φ E α p).val.app U
      ((localModuleGenerator
        (obstructionRefinement φ E α p)).app U e)) = _
  rw [← localModuleHomEquiv_apply]
  simp only [obstructionRefinementLift, obstructionRefinementMap, Equiv.apply_symm_apply]
  exact (congrArg (fun f ↦ f.hom.app U e)
    (obstructionRefinement_condition φ E α p)).symm

/-- The lift on the actual differential term of the refined presentation. -/
def obstructionRefinementDifferentialsLift
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    (ofGenerators (obstructionRefinement φ E α p)
      (obstructionRefinementAssignment φ E α p)).X 0 ⟶ H :=
  (degreeZeroFreeIso φ _ (obstructionRefinementAssignment φ E α p)).hom ≫
    obstructionRefinementLift φ E α p

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
omit derivedCategory in
/-- The lift factors the degree-zero component of the comparison through the quotient. -/
theorem obstructionRefinementDifferentialsLift_comp
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    obstructionRefinementDifferentialsLift φ E α p ≫ p =
      (obstructionRefinementComparison φ E α p).f 0 := by
  rw [obstructionRefinementDifferentialsLift, Category.assoc]
  erw [obstructionRefinementLift_comp]
  apply (cancel_epi (degreeZeroFreeIso φ _
    (obstructionRefinementAssignment φ E α p)).inv).1
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact (obstructionRefinementComparison_f_zero φ E α p).symm

/-- An explicit section of the pullback of `H` to the refined free module. -/
def obstructionRefinementSection
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    (SheafOfModules.freeOnSheaf (ringSheaf J B)).obj
      (obstructionRefinement φ E α p) ⟶
        Limits.pullback p (obstructionRefinementMap φ E α p) :=
  Limits.pullback.lift (obstructionRefinementLift φ E α p) (𝟙 _)
    (by simpa using obstructionRefinementLift_comp φ E α p)

omit derivedCategory in
/-- The displayed pullback section is a right inverse to the quotient map. -/
theorem obstructionRefinementSection_snd
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (p : H ⟶ (ofGenerators E α).X 0) :
    obstructionRefinementSection φ E α p ≫
      Limits.pullback.snd p (obstructionRefinementMap φ E α p) = 𝟙 _ := by
  exact Limits.pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
omit derivedCategory in
/-- A represented obstruction vanishes on the refined free module. -/
theorem obstructionRefinement_kills_extClass
    [HasExt.{x} (SheafOfModules.{w} (ringSheaf J (Under.mk φ).right))]
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (i : G ⟶ H)
    (p : H ⟶ (ofGenerators E α).X 0) (z : i ≫ p = 0)
    (h : (ShortComplex.mk i p z).ShortExact) :
    (CategoryTheory.Abelian.Ext.mk₀.{x}
        (C := SheafOfModules.{w} (ringSheaf J (Under.mk φ).right)) (obstructionRefinementMap φ E α p)).comp
      (h.extClass : CategoryTheory.Abelian.Ext.{x} _ _ 1) (zero_add 1) = 0 :=
  h.comp_extClass_eq_zero_of_lift _ (obstructionRefinementLift φ E α p)
    (obstructionRefinementLift_comp φ E α p)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
omit derivedCategory in
/-- The obstruction vanishes after pullback by the actual degree-zero
component of the comparison of presentation complexes. -/
theorem obstructionRefinementComparison_kills_extClass
    [HasExt.{x} (SheafOfModules.{w} (ringSheaf J (Under.mk φ).right))]
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    {H : SheafOfModules.{w} (ringSheaf J B)} (i : G ⟶ H)
    (p : H ⟶ (ofGenerators E α).X 0) (z : i ≫ p = 0)
    (h : (ShortComplex.mk i p z).ShortExact) :
    (CategoryTheory.Abelian.Ext.mk₀.{x}
        (C := SheafOfModules.{w} (ringSheaf J (Under.mk φ).right))
        ((obstructionRefinementComparison φ E α p).f 0)).comp
      (h.extClass : CategoryTheory.Abelian.Ext.{x} _ _ 1) (zero_add 1) = 0 := by
  exact h.comp_extClass_eq_zero_of_lift _
    (obstructionRefinementDifferentialsLift φ E α p)
    (obstructionRefinementDifferentialsLift_comp φ E α p)

end Presentation

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The connecting map of a short exact representative equals the prescribed
obstruction in the derived category of module sheaves. -/
theorem exists_differentialsObstruction_connecting
    [HasExt.{x} (SheafOfModules.{w} (ringSheaf J (Under.mk φ).right))]
    [EnoughInjectives (SheafOfModules.{w} (ringSheaf J (Under.mk φ).right))]
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    (η : CategoryTheory.Abelian.Ext.{x} ((Presentation.ofGenerators E α).X 0) G 1) :
    ∃ (H : SheafOfModules.{w} (ringSheaf J B)) (i : G ⟶ H)
      (p : H ⟶ (Presentation.ofGenerators E α).X 0) (z : i ≫ p = 0)
      (h : (ShortComplex.mk i p z).ShortExact), h.singleδ = η.hom :=
  ShortComplex.ShortExact.exists_representative_singleδ η

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
omit derivedCategory in
/-- An obstruction on the actual differential term has a short exact representative
whose connecting morphism is the obstruction. The hypotheses concern module sheaves;
no theorem about two-term complexes of ordinary modules is used. -/
theorem exists_differentialsObstruction_representative
    [HasExt.{x} (SheafOfModules.{w} (ringSheaf J (Under.mk φ).right))]
    [EnoughInjectives (SheafOfModules.{w} (ringSheaf J (Under.mk φ).right))]
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    (η : CategoryTheory.Abelian.Ext.{x} ((Presentation.ofGenerators E α).X 0) G 1) :
    ∃ (H : SheafOfModules.{w} (ringSheaf J B)) (i : G ⟶ H)
      (p : H ⟶ (Presentation.ofGenerators E α).X 0) (z : i ≫ p = 0)
      (h : (ShortComplex.mk i p z).ShortExact),
      h.extClass = η ∧ (CategoryTheory.Abelian.Ext.mk₀.{x}
        (C := SheafOfModules.{w} (ringSheaf J (Under.mk φ).right)) p).comp η (zero_add 1) = 0 :=
  ShortComplex.ShortExact.exists_representative_killed_by_epi η

set_option backward.privateInPublic false

/-- Incoming differentials into degree `-1` of a presentation model vanish after composing with
a map out of the conormal source. -/
theorem ofGenerators_d_comp_conormalHom
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    (f : (Presentation.ofGenerators E α).X (-1) ⟶ G)
    (i : ℤ) (hi : (ComplexShape.up ℤ).Rel i (-1)) :
    (Presentation.ofGenerators E α).d i (-1) ≫ f = 0 := by
  have hi' : i = -2 := by
    change i + 1 = -1 at hi
    omega
  subst i
  change CochainComplex.of.d _ _ (-2) (-1) ≫ f = 0
  simp only [CochainComplex.of.d, Presentation.differential]
  exact CategoryTheory.Limits.zero_comp

/-- The derived `Ext⁽1⁾` class of a `B`-linear map from the conormal source of a polynomial
presentation of `B`. -/
def conormalHomClass
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    (f : (Presentation.ofGenerators E α).X (-1) ⟶ G) :
    Ext⁽(1 : ℤ)⁾(DerivedCategory.Q.obj (Presentation.ofGenerators E α),
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj G)) :=
  DerivedCategory.Q.map
      (HomologicalComplex.mkHomToSingle f (ofGenerators_d_comp_conormalHom φ G E α f)) ≫
    ((DerivedCategory.singleFunctors _).shiftIso (1 : ℤ) (-1) 0
      (add_neg_cancel (1 : ℤ))).inv.app G

/-- `conormalHomClass` is `DerivedCategory.Q.map` of `HomologicalComplex.mkHomToSingle`, composed
with the canonical identification of `G` in degree `-1` with the shift of `G` in degree `0`. -/
theorem conormalHomClass_def
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ))
    (f : (Presentation.ofGenerators E α).X (-1) ⟶ G) :
    conormalHomClass φ G E α f =
      DerivedCategory.Q.map
          (HomologicalComplex.mkHomToSingle f (ofGenerators_d_comp_conormalHom φ G E α f)) ≫
        ((DerivedCategory.singleFunctors _).shiftIso (1 : ℤ) (-1) 0
          (add_neg_cancel (1 : ℤ))).inv.app G := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Every derived extension class of the naive cotangent complex admits a locally surjective
polynomial presentation on which it is the class of a map out of the conormal source. -/
theorem exists_conormalHomClass
    (ξ : Ext⁽(1 : ℤ)⁾(DerivedCategory.Q.obj (obj A (Under.mk φ)),
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj G))) :
    ∃ (E : Sheaf J (Type w))
      (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ)),
      IsLocallySurjective (FreeAlgebra.evaluation (Under.mk φ) E α).right ∧
        ∃ (f : (Presentation.ofGenerators E α).X (-1) ⟶ G),
          Presentation.derivedComparison E α ≫ ξ = conormalHomClass φ G E α f := by
  let E := FreeAlgebra.Presentation.generators (Under.mk φ)
  let α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk φ) := 𝟙 E
  let T := Presentation.ofGeneratorsTwoTerm φ E α
  let ξ₀ := Presentation.derivedComparison E α ≫ ξ
  let η := DerivedCategory.Q.map (TwoTermComplex.inclusion T) ≫ ξ₀
  obtain ⟨H, i, p, z, h, hh⟩ :=
    ShortComplex.ShortExact.exists_representative_of_derived_hom η
  let E' := Presentation.obstructionRefinement φ E α p
  let α' := Presentation.obstructionRefinementAssignment φ E α p
  let T' := Presentation.ofGeneratorsTwoTerm φ E' α'
  let q := Presentation.obstructionRefinementComparison φ E α p
  have hnat : TwoTermComplex.inclusion T' ≫ q =
      (CochainComplex.singleFunctor _ 0).map (q.f 0) ≫ TwoTermComplex.inclusion T :=
    Presentation.obstructionRefinementComparison_inclusion φ E α p
  have hkill : (DerivedCategory.singleFunctor _ 0).map (q.f 0) ≫ η = 0 := by
    have hz := CategoryTheory.Pretriangulated.comp_distTriang_mor_zero₂₃
      h.singleTriangle h.singleTriangle_distinguished
    change (DerivedCategory.singleFunctor _ 0).map p ≫ h.singleδ = 0 at hz
    rw [← hh, ← Presentation.obstructionRefinementDifferentialsLift_comp φ E α p]
    simp only [Functor.map_comp, Category.assoc, hz, Limits.comp_zero]
  have hrestriction : DerivedCategory.Q.map (TwoTermComplex.inclusion T') ≫
      (DerivedCategory.Q.map q ≫ ξ₀) = 0 := by
    rw [← Category.assoc, ← Functor.map_comp, hnat, Functor.map_comp, Category.assoc]
    exact hkill
  obtain ⟨f, hf⟩ := DerivedCategory.twoTerm_hom_factorization T' G
    (DerivedCategory.Q.map q ≫ ξ₀) hrestriction
  letI : Epi p := h.epi_g
  letI : IsLocallySurjective α := by
    dsimp [α]
    infer_instance
  refine ⟨E', α',
    Presentation.obstructionRefinement_evaluation_isLocallySurjective_of_assignment φ E α p,
    f, ?_⟩
  calc
    Presentation.derivedComparison E' α' ≫ ξ = DerivedCategory.Q.map q ≫ ξ₀ := by
      dsimp only [ξ₀]
      rw [← Category.assoc]
      congr 1
      exact (Presentation.obstructionRefinementComparison_comp_derivedComparison φ E α p).symm
    _ = conormalHomClass φ G E' α' f := by
      simpa only [TwoTermComplex.mapToNegativeSingle, conormalHomClass_def] using hf

end SheafOfModules.RingedSite.NaiveCotangent
