module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Presheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology.FilteredColimit
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Colimits of ordinary higher direct images of module sheaves

The local hypothesis concerns cohomology before sheafification.  No filteredness
assumption is needed for this assembly step (Stacks, Tag 0H7B).
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe uX vX uY vY w z t s

namespace RingedSite.Hom.HigherDirectImage

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}

/-- Objectwise cohomology is derived from the source module-sheaf inclusion,
then pushed forward as a module presheaf. -/
abbrev objectwiseCohomologyPresheafFunctor (f : Hom X Y) (i : ℕ)
    [UnivLE.{max uX vX, z}]
    [HasInjectiveResolutions (ModuleCat.{z} X)] :
    ModuleCat.{z} X ⥤ PresheafOfModules.{z} Y.structureSheaf.obj :=
  Presheaf.cohomologyFunctor f i

section Comparison

variable (f : Hom X Y) (i : ℕ)
variable [UnivLE.{max uX vX, z}]
variable [HasInjectiveResolutions (ModuleCat.{z} X)]
variable {I : Type t} [Category.{s} I] (F : I ⥤ ModuleCat.{z} X)
variable [HasColimit F]

/-- The canonical comparison on cohomology presheaves. -/
def objectwiseComparison
    [HasColimit (F ⋙ objectwiseCohomologyPresheafFunctor f i)] :
    colimit (F ⋙ objectwiseCohomologyPresheafFunctor f i) ⟶
      (objectwiseCohomologyPresheafFunctor f i).obj (colimit F) :=
  colimit.post F (objectwiseCohomologyPresheafFunctor f i)

@[reassoc (attr := simp)]
theorem objectwiseComparison_injection
    [HasColimit (F ⋙ objectwiseCohomologyPresheafFunctor f i)] (j : I) :
    colimit.ι (F ⋙ objectwiseCohomologyPresheafFunctor f i) j ≫
        objectwiseComparison f i F =
      (objectwiseCohomologyPresheafFunctor f i).map (colimit.ι F j) :=
  colimit.ι_post F (objectwiseCohomologyPresheafFunctor f i) j

variable [UnivLE.{max uY vY, z}]

/-- The comparison for the native ordinary right-derived pushforward. -/
def colimitComparison [HasColimit (F ⋙ higherDirectImageModuleFunctor f i)] :
    colimit (F ⋙ higherDirectImageModuleFunctor f i) ⟶
      higherDirectImageModule f (colimit F) i :=
  colimit.post F (higherDirectImageModuleFunctor f i)

@[reassoc (attr := simp)]
theorem colimitComparison_injection
    [HasColimit (F ⋙ higherDirectImageModuleFunctor f i)] (j : I) :
    colimit.ι (F ⋙ higherDirectImageModuleFunctor f i) j ≫
        colimitComparison f i F =
      (higherDirectImageModuleFunctor f i).map (colimit.ι F j) :=
  colimit.ι_post F (higherDirectImageModuleFunctor f i) j

end Comparison

section LocalCriterion

variable {P Q : PresheafOfModules.{z} Y.structureSheaf.obj} (a : P ⟶ Q)

/-- Isomorphism on a covering family implies local injectivity of the underlying
abelian-group presheaf morphism. -/
theorem isLocallyInjective_of_objectwiseCover
    (S : ∀ V : Y, Presieve V)
    (hS : ∀ V, Sieve.generate (S V) ∈ Y.siteTopology V)
    (h : ∀ (V U : Y) (g : U ⟶ V), S V g → IsIso (a.app (op U))) :
    CategoryTheory.Presheaf.IsLocallyInjective Y.siteTopology
      ((PresheafOfModules.toPresheaf _).map a) where
  equalizerSieve_mem {V} x y hxy := by
    apply Y.siteTopology.superset_covering (S := Sieve.generate (S V.unop)) ?_ (hS V.unop)
    rw [Sieve.generate_le_iff]
    intro U g hg
    haveI := h V.unop U g hg
    apply (ConcreteCategory.bijective_of_isIso (a.app (op U))).injective
    exact (PresheafOfModules.naturality_apply a g.op x).trans
      ((congrArg (fun t => Q.map g.op t) hxy).trans
        (PresheafOfModules.naturality_apply a g.op y).symm)

/-- Isomorphism on a covering family implies local surjectivity of the underlying
abelian-group presheaf morphism. -/
theorem isLocallySurjective_of_objectwiseCover
    (S : ∀ V : Y, Presieve V)
    (hS : ∀ V, Sieve.generate (S V) ∈ Y.siteTopology V)
    (h : ∀ (V U : Y) (g : U ⟶ V), S V g → IsIso (a.app (op U))) :
    CategoryTheory.Presheaf.IsLocallySurjective Y.siteTopology
      ((PresheafOfModules.toPresheaf _).map a) where
  imageSieve_mem {V} x := by
    apply Y.siteTopology.superset_covering (S := Sieve.generate (S V)) ?_ (hS V)
    rw [Sieve.generate_le_iff]
    intro U g hg
    haveI := h V U g hg
    exact (ConcreteCategory.bijective_of_isIso (a.app (op U))).surjective
      (Q.presheaf.map g.op x)

/-- Module sheafification inverts a map that is an isomorphism on covering
objects.  This uses compatibility with abelian-group sheafification. -/
theorem isIso_sheafification_map_of_objectwiseCover
    (S : ∀ V : Y, Presieve V)
    (hS : ∀ V, Sieve.generate (S V) ∈ Y.siteTopology V)
    (h : ∀ (V U : Y) (g : U ⟶ V), S V g → IsIso (a.app (op U)))
    [HasSheafify Y.siteTopology AddCommGrpCat.{z}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}] :
    IsIso ((PresheafOfModules.sheafification (𝟙 Y.structureSheaf.obj)).map a) := by
  haveI := isLocallyInjective_of_objectwiseCover a S hS h
  haveI := isLocallySurjective_of_objectwiseCover a S hS h
  have hAb := (Y.siteTopology.W_iff ((PresheafOfModules.toPresheaf _).map a)).mp
    (Y.siteTopology.W_of_isLocallyBijective ((PresheafOfModules.toPresheaf _).map a))
  haveI : IsIso ((SheafOfModules.toSheaf Y.structureSheaf).map
      ((PresheafOfModules.sheafification (𝟙 Y.structureSheaf.obj)).map a)) :=
    (NatIso.isIso_map_iff
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 Y.structureSheaf.obj)) a).mpr hAb
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf Y.structureSheaf)

end LocalCriterion

section Assembly

variable (f : Hom X Y) (i : ℕ)
variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
variable [HasInjectiveResolutions (ModuleCat.{z} X)]
variable [HasSheafify Y.siteTopology AddCommGrpCat.{z}]
variable [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable {I : Type t} [Category.{s} I] (F : I ⥤ ModuleCat.{z} X)
variable [HasColimit F]
variable [HasColimit (F ⋙ objectwiseCohomologyPresheafFunctor f i)]
variable [HasColimit (F ⋙ higherDirectImageModuleFunctor f i)]

/-- The diagram comparison induced by the fixed natural sheafification
comparison.  The associator makes the diagram sheafified term by term explicit. -/
def sheafifiedCohomologyDiagramIso :
    (F ⋙ objectwiseCohomologyPresheafFunctor f i) ⋙
        PresheafOfModules.sheafification (𝟙 Y.structureSheaf.obj) ≅
      F ⋙ higherDirectImageModuleFunctor f i :=
  Functor.associator F (objectwiseCohomologyPresheafFunctor f i)
      (PresheafOfModules.sheafification (𝟙 Y.structureSheaf.obj)) ≪≫
    Functor.isoWhiskerLeft F (Presheaf.iso f i)

set_option backward.isDefEq.respectTransparency false in
/-- The fixed natural sheafification comparison transports the presheaf
comparison to precisely the canonical ordinary comparison. -/
theorem colimitComparison_eq_transport :
    colimitComparison f i F =
      (HasColimit.isoOfNatIso (sheafifiedCohomologyDiagramIso f i F)).inv ≫
        colimit.post (F ⋙ objectwiseCohomologyPresheafFunctor f i)
          (PresheafOfModules.sheafification (𝟙 Y.structureSheaf.obj)) ≫
        (PresheafOfModules.sheafification (𝟙 Y.structureSheaf.obj)).map
          (objectwiseComparison f i F) ≫
        (Presheaf.iso f i).hom.app (colimit F) := by
  apply (cancel_epi
    (HasColimit.isoOfNatIso (sheafifiedCohomologyDiagramIso f i F)).hom).mp
  rw [Iso.hom_inv_id_assoc]
  apply colimit.hom_ext
  intro j
  rw [HasColimit.isoOfNatIso_ι_hom_assoc]
  change (Presheaf.iso f i).hom.app (F.obj j) ≫
      (colimit.ι (F ⋙ higherDirectImageModuleFunctor f i) j ≫
        colimitComparison f i F) = _
  rw [colimitComparison_injection f i F j, colimit.ι_post_assoc,
    ← Functor.map_comp_assoc, objectwiseComparison_injection f i F j]
  exact ((Presheaf.iso f i).hom.naturality (colimit.ι F j)).symm

/-- If every target object is covered by objects on which the objectwise
cohomology comparison is invertible, the native higher-direct-image comparison
is invertible.  The indexing category is arbitrary. -/
theorem isIso_colimitComparison_of_objectwiseCover
    (S : ∀ V : Y, Presieve V)
    (hS : ∀ V, Sieve.generate (S V) ∈ Y.siteTopology V)
    (h : ∀ (V U : Y) (g : U ⟶ V), S V g →
      IsIso ((objectwiseComparison f i F).app (op U))) :
    IsIso (colimitComparison f i F) := by
  have hlocal := isIso_sheafification_map_of_objectwiseCover
    (objectwiseComparison f i F) S hS h
  have hpost : IsIso (colimit.post (F ⋙ objectwiseCohomologyPresheafFunctor f i)
      (PresheafOfModules.sheafification (𝟙 Y.structureSheaf.obj))) := by
    infer_instance
  rw [colimitComparison_eq_transport]
  exact IsIso.comp_isIso'
    (HasColimit.isoOfNatIso (sheafifiedCohomologyDiagramIso f i F)).isIso_inv
    (IsIso.comp_isIso' hpost
      (IsIso.comp_isIso' hlocal ((Presheaf.iso f i).app (colimit F)).isIso_hom))

end Assembly

section NativeEvaluation

variable (f : Hom X Y)
variable [UnivLE.{max uX vX, z}]
variable [HasInjectiveResolutions (ModuleCat.{z} X)]
variable [HasSheafify X.siteTopology AddCommGrpCat.{z}]
variable [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]

/-- Evaluation of the cohomology presheaf is native module cohomology, restricted along the
actual structure-ring map. Exactness is needed only for module-presheaf evaluation, so no
forgetful functor is required to preserve injective objects. Both sides use the same native
module-sheaf injective resolution through `RightDerived.postcompIso`. -/
def objectwiseCohomologyEvaluationIso (p : ℕ) (U : Y) :
    objectwiseCohomologyPresheafFunctor f p ⋙
        PresheafOfModules.evaluation Y.structureSheaf.obj (op U) ≅
      SheafOfModules.cohomologyOverObjectFunctor X.structureSheaf (f.base.obj U) p ⋙
        _root_.ModuleCat.restrictScalars (f.structureSheafMap.hom.app (op U)).hom := by
  let E := PresheafOfModules.evaluation.{z} X.structureSheaf.obj (op (f.base.obj U))
  let T := _root_.ModuleCat.restrictScalars.{z}
    (f.structureSheafMap.hom.app (op U)).hom
  let D := (SheafOfModules.forget.{z} X.structureSheaf).rightDerived p
  exact Functor.associator D (PresheafOfModules.pushforward f.structureSheafMap.hom)
      (PresheafOfModules.evaluation Y.structureSheaf.obj (op U)) ≪≫
    Functor.isoWhiskerLeft D (Iso.refl (E ⋙ T)) ≪≫
    (Functor.associator D E T).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.RightDerived.postcompIso (SheafOfModules.forget X.structureSheaf) E p).symm T

variable {I : Type z} [SmallCategory I]
variable (F : I ⥤ ModuleCat.{z} X) [HasColimit F]

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation/right-derived identification carries the actual presheaf comparison to
the native cohomology comparison, followed by restriction of scalars. This equality fixes the
comparison by its values on the original colimit injections. -/
theorem objectwiseComparison_evaluation_transport (p : ℕ) (U : Y) :
    colimit.post (F ⋙ objectwiseCohomologyPresheafFunctor f p)
        (PresheafOfModules.evaluation Y.structureSheaf.obj (op U)) ≫
      (objectwiseComparison f p F).app (op U) ≫
        (objectwiseCohomologyEvaluationIso f p U).hom.app (colimit F) =
      (HasColimit.isoOfNatIso
        (Functor.isoWhiskerLeft F (objectwiseCohomologyEvaluationIso f p U))).hom ≫
      colimit.post (F ⋙ SheafOfModules.cohomologyOverObjectFunctor
        X.structureSheaf (f.base.obj U) p)
        (_root_.ModuleCat.restrictScalars (f.structureSheafMap.hom.app (op U)).hom) ≫
      (_root_.ModuleCat.restrictScalars (f.structureSheafMap.hom.app (op U)).hom).map
        (colimit.post F (SheafOfModules.cohomologyOverObjectFunctor
          X.structureSheaf (f.base.obj U) p)) := by
  apply colimit.hom_ext
  intro j
  simp only [colimit.ι_post_assoc, HasColimit.isoOfNatIso_ι_hom_assoc]
  change (PresheafOfModules.evaluation Y.structureSheaf.obj (op U)).map
      (colimit.ι (F ⋙ objectwiseCohomologyPresheafFunctor f p) j) ≫
    (PresheafOfModules.evaluation Y.structureSheaf.obj (op U)).map
      (objectwiseComparison f p F) ≫
    (objectwiseCohomologyEvaluationIso f p U).hom.app (colimit F) = _
  rw [← Functor.map_comp_assoc, objectwiseComparison_injection]
  change (objectwiseCohomologyPresheafFunctor f p ⋙
      PresheafOfModules.evaluation Y.structureSheaf.obj (op U)).map (colimit.ι F j) ≫
      (objectwiseCohomologyEvaluationIso f p U).hom.app (colimit F) = _
  rw [(objectwiseCohomologyEvaluationIso f p U).hom.naturality]
  let K := SheafOfModules.cohomologyOverObjectFunctor X.structureSheaf (f.base.obj U) p
  let T := _root_.ModuleCat.restrictScalars.{z}
    (f.structureSheafMap.hom.app (op U)).hom
  change (objectwiseCohomologyEvaluationIso f p U).hom.app (F.obj j) ≫
      T.map (K.map (colimit.ι F j)) =
    (objectwiseCohomologyEvaluationIso f p U).hom.app (F.obj j) ≫
      colimit.ι ((F ⋙ K) ⋙ T) j ≫ colimit.post (F ⋙ K) T ≫ T.map (colimit.post F K)
  rw [colimit.ι_post_assoc, ← T.map_comp, colimit.ι_post]

end NativeEvaluation

section FiniteCofinalCoverings

-- This specializes to the coefficient universe of the existing native cofinal Čech owner.
variable {X₀ : RingedSite.{uX, vX, max uX vX}}
variable {Y₀ : RingedSite.{uY, vY, max uX vX}} (f : Hom X₀ Y₀)
variable [HasInjectiveResolutions (ModuleCat.{max uX vX} X₀)]
variable [HasSheafify X₀.siteTopology AddCommGrpCat.{max uX vX}]
variable [X₀.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{max uX vX}]
variable [HasProducts.{s} AddCommGrpCat.{max uX vX}]
variable {B : Set X₀}
variable {Cov : ∀ V : X₀, Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{s} V)}
variable {I : Type (max uX vX)} [SmallCategory I] [IsFiltered I]

/-- A source controlled object supplies the local hypothesis of the ordinary direct-image
assembly theorem. The native cohomology comparison is supplied by the finite cofinal theory,
not assumed as an additional `IsIso` or preservation hypothesis. -/
theorem objectwiseComparison_app_isIso_of_finiteCoverings
    (hCov : CategoryTheory.Sheaf.Cech.FixedTarget.FiniteCoverings X₀.siteTopology B Cov)
    (hsmall : ∀ V ∈ B, Small.{s} (Over V))
    (F : I ⥤ ModuleCat.{max uX vX} X₀) [HasColimit F] (p : ℕ) (U : Y₀)
    (hU : f.base.obj U ∈ B) : IsIso ((objectwiseComparison f p F).app (op U)) := by
  let K := SheafOfModules.cohomologyOverObjectFunctor X₀.structureSheaf (f.base.obj U) p
  let T := _root_.ModuleCat.restrictScalars.{max uX vX}
    (f.structureSheafMap.hom.app (op U)).hom
  let e := objectwiseCohomologyEvaluationIso f p U
  have hnative : IsIso (colimit.post F K) :=
    SheafOfModules.FilteredColimit.cohomologyComparison_isIso
      X₀.structureSheaf hCov hsmall F hU p
  have hmap : IsIso (T.map (colimit.post F K)) :=
    (T.mapIso (@asIso _ _ _ _ (colimit.post F K) hnative)).isIso_hom
  have hpost : IsIso (colimit.post (F ⋙ K) T) := by
    letI : PreservesColimit (F ⋙ K) T :=
      _root_.ModuleCat.preservesColimit_restrictScalars
        (f.structureSheafMap.hom.app (op U)).hom (F ⋙ K)
    exact (preservesColimitIso T (F ⋙ K)).isIso_inv
  have hrhs : IsIso (
      (HasColimit.isoOfNatIso (Functor.isoWhiskerLeft F e)).hom ≫
        colimit.post (F ⋙ K) T ≫ T.map (colimit.post F K)) :=
    IsIso.comp_isIso' (HasColimit.isoOfNatIso (Functor.isoWhiskerLeft F e)).isIso_hom
      (IsIso.comp_isIso' hpost hmap)
  have hcomp : IsIso (
      colimit.post (F ⋙ objectwiseCohomologyPresheafFunctor f p)
        (PresheafOfModules.evaluation Y₀.structureSheaf.obj (op U)) ≫
      (objectwiseComparison f p F).app (op U) ≫ e.hom.app (colimit F)) := by
    rw [objectwiseComparison_evaluation_transport f F p U]
    exact hrhs
  have hmid := (isIso_comp_left_iff
    (colimit.post (F ⋙ objectwiseCohomologyPresheafFunctor f p)
      (PresheafOfModules.evaluation Y₀.structureSheaf.obj (op U)))
    ((objectwiseComparison f p F).app (op U) ≫ e.hom.app (colimit F))).mp hcomp
  exact (@isIso_comp_right_iff _ _ _ _ _
    ((objectwiseComparison f p F).app (op U)) (e.hom.app (colimit F))
    (e.app (colimit F)).isIso_hom).mp hmid

variable [UnivLE.{max uY vY, max uX vX}]
variable [HasSheafify Y₀.siteTopology AddCommGrpCat.{max uX vX}]
variable [Y₀.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{max uX vX}]

/-- Finite cofinal source covers imply the ordinary higher-direct-image filtered comparison
whenever the target is covered by objects whose images are controlled source objects. -/
theorem isIso_colimitComparison_of_finiteCoverings
    (hCov : CategoryTheory.Sheaf.Cech.FixedTarget.FiniteCoverings X₀.siteTopology B Cov)
    (hsmall : ∀ V ∈ B, Small.{s} (Over V))
    (F : I ⥤ ModuleCat.{max uX vX} X₀) [HasColimit F] (p : ℕ)
    (S : ∀ V : Y₀, Presieve V)
    (hS : ∀ V, Sieve.generate (S V) ∈ Y₀.siteTopology V)
    (hB : ∀ (V U : Y₀) (g : U ⟶ V), S V g → f.base.obj U ∈ B) :
    IsIso (colimitComparison f p F) := by
  apply isIso_colimitComparison_of_objectwiseCover f p F S hS
  intro V U g hg
  exact objectwiseComparison_app_isIso_of_finiteCoverings f hCov hsmall F p U (hB V U g hg)

end FiniteCofinalCoverings

end RingedSite.Hom.HigherDirectImage
