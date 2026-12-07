module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.RepresentedCell.Properties
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Sheafification of the represented-cell resolution

The tower, graded pieces and augmentation are images of the actual
represented-cell construction, not the pointwise-free replacement.
Coefficient and module universes are independent. No projectivity of the
sheafified represented generators is asserted.

`IsAdapted` is the bounded-above acyclic-complex condition in Stacks 07AC.
Proving it for lower shriek requires the continuous/cocontinuous site functor
and the inverse-image coefficient ring of 07AC; it does not follow merely
from the filtration. This file specifies that obligation without selecting
a resolution or a derived model from it.
-/

@[expose] public section
open CategoryTheory Limits
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe uC vC r w

namespace SheafOfModules.RepresentedCellResolution

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{r}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [UnivLE.{max vC r, w}] [Small.{w} C]

abbrev Complex (R : Sheaf J RingCat.{r}) := CochainComplex (SheafOfModules.{w} R) ℤ

/-- Canonical exact sheafification in the module universe. -/
abbrev sheafify : PresheafOfModules.{w} R.obj ⥤ SheafOfModules.{w} R :=
  PresheafOfModules.sheafification (𝟙 R.obj)

abbrev sheafifyComplex :
    CochainComplex (PresheafOfModules.{w} R.obj) ℤ ⥤ Complex R :=
  (sheafify (R := R)).mapHomologicalComplex (ComplexShape.up ℤ)

variable (K : Complex R)

/-- Retain every differential while forgetting the sheaf condition. -/
def underlying : CochainComplex (PresheafOfModules.{w} R.obj) ℤ :=
  ((SheafOfModules.forget R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- The actual sheafified represented-cell colimit. -/
def model : Complex R :=
  (sheafifyComplex (R := R)).obj
    (PresheafOfModules.RepresentedCell.replacement (underlying K))

/-- The reflective counit on the original complex. -/
def counit : (sheafifyComplex (R := R)).obj (underlying K) ⟶ K where
  f n := (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app (K.X n)
  comm' i j _ :=
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.naturality
      (K.d i j)).symm

/-- The specified presheaf augmentation followed by the reflective counit. -/
def augmentation : model K ⟶ K :=
  (sheafifyComplex (R := R)).map
    (PresheafOfModules.RepresentedCell.augmentation (underlying K)) ≫ counit K

theorem augmentation_quasiIso : QuasiIso (augmentation K) := by
  let L := sheafify (R := R)
  haveI : ∀ n, IsIso ((counit K).f n) := fun n ↦
    (show IsIso ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app
      (K.X n)) from inferInstance)
  haveI : IsIso (counit K) := HomologicalComplex.Hom.isIso_of_components _
  haveI : QuasiIso (PresheafOfModules.RepresentedCell.augmentation (underlying K)) :=
    PresheafOfModules.RepresentedCell.augmentation_quasiIso _
  haveI : L.PreservesHomology := by dsimp only [L, sheafify]; infer_instance
  haveI : L.Additive := Functor.additive_of_preserves_binary_products L
  haveI : QuasiIso ((L.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (PresheafOfModules.RepresentedCell.augmentation (underlying K))) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology
      (PresheafOfModules.RepresentedCell.augmentation (underlying K)) L
  change QuasiIso ((L.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (PresheafOfModules.RepresentedCell.augmentation (underlying K)) ≫ counit K)
  infer_instance

/-- Sheafification of the actual finite stage. -/
def stage (s : ℕ) : Complex R :=
  (sheafifyComplex (R := R)).obj
    (PresheafOfModules.RepresentedCell.stage (underlying K) s).complex

def transition (s : ℕ) : stage K s ⟶ stage K (s + 1) :=
  (sheafifyComplex (R := R)).map
    (PresheafOfModules.RepresentedCell.transition (underlying K) s)

def tower : ℕ ⥤ Complex R :=
  PresheafOfModules.RepresentedCell.diagram (underlying K) ⋙ sheafifyComplex

def stageι (s : ℕ) : stage K s ⟶ model K :=
  (sheafifyComplex (R := R)).map
    (PresheafOfModules.RepresentedCell.stageMap (underlying K) s)

def stageAugmentation (s : ℕ) : stage K s ⟶ K :=
  (sheafifyComplex (R := R)).map
    (PresheafOfModules.RepresentedCell.stage (underlying K) s).augmentation ≫ counit K

theorem transition_stageι (s : ℕ) :
    transition K s ≫ stageι K (s + 1) = stageι K s := by
  change (sheafifyComplex (R := R)).map _ ≫ (sheafifyComplex (R := R)).map _ = _
  rw [← Functor.map_comp, PresheafOfModules.RepresentedCell.transition_stageMap]
  rfl

theorem stageι_augmentation (s : ℕ) :
    stageι K s ≫ augmentation K = stageAugmentation K s := by
  dsimp only [stageι, augmentation, stageAugmentation]
  rw [← Category.assoc, ← Functor.map_comp,
    PresheafOfModules.RepresentedCell.stageMap_augmentation]

/-- The canonical colimit comparison for the sheafification left adjoint. -/
def modelColimitIso : model K ≅ colimit (tower K) := by
  let L := sheafify (R := R)
  letI : PreservesColimitsOfShape ℕ (L.mapHomologicalComplex (ComplexShape.up ℤ)) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun n ↦ by
      change PreservesColimitsOfShape ℕ
        (HomologicalComplex.eval (PresheafOfModules.{w} R.obj) (ComplexShape.up ℤ) n ⋙ L)
      exact comp_preservesColimitsOfShape _ _)
  exact preservesColimitIso (L.mapHomologicalComplex (ComplexShape.up ℤ))
    (PresheafOfModules.RepresentedCell.diagram (underlying K))

/-- The actual zero-differential graded piece. -/
def layer (s : ℕ) : Complex R :=
  (sheafifyComplex (R := R)).obj
    (PresheafOfModules.RepresentedCell.Filtration.transitionQuotient (underlying K) s)

def projection (s : ℕ) : stage K (s + 1) ⟶ layer K s :=
  (sheafifyComplex (R := R)).map
    (PresheafOfModules.RepresentedCell.Filtration.transitionQuotientProjection (underlying K) s)

/-- Actual filtration sequence in one degree. -/
def degreeSequence (s : ℕ) (n : ℤ) : ShortComplex (SheafOfModules.{w} R) :=
  (PresheafOfModules.RepresentedCell.Filtration.transitionDegreeSequence
    (underlying K) s n).map sheafify

/-- Sheafify the literal biproduct splitting; no chain-map splitting is asserted. -/
def degreeSplitting (s : ℕ) (n : ℤ) : (degreeSequence K s n).Splitting := by
  let L := sheafify (R := R)
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  exact (PresheafOfModules.RepresentedCell.Filtration.transitionDegreeSplitting
    (underlying K) s n).map L

theorem degreeSequence_shortExact (s : ℕ) (n : ℤ) :
    (degreeSequence K s n).ShortExact := (degreeSplitting K s n).shortExact

/-- A sheafified represented generator, not asserted projective. -/
def representedGenerator (U : C) : SheafOfModules.{w} R :=
  (sheafify (R := R)).obj (PresheafOfModules.freeRepresentableOfUnivLE R.obj U)

/-- The collection P of 07AC. This existential is only a Prop specification;
no object or isomorphism is selected from it. -/
def IsRepresentedSum (M : SheafOfModules.{w} R) : Prop :=
  ∃ (I : Type w) (U : I → C), Nonempty (M ≅ ∐ fun i ↦ representedGenerator (R := R) (U i))

def HasRepresentedTerms (A : Complex R) : Prop :=
  ∀ n, IsRepresentedSum (A.X n)

/-- The two arrows of the degree sequence are the displayed filtration maps. -/
theorem degreeSequence_f (s : ℕ) (n : ℤ) :
    (degreeSequence K s n).f = (transition K s).f n := rfl

theorem degreeSequence_g (s : ℕ) (n : ℤ) :
    (degreeSequence K s n).g = (projection K s).f n := rfl

/-- The canonical coproduct comparison identifies every layer term with a
sum of sheafified represented generators. No isomorphism is chosen. -/
def layerTermIso (s : ℕ) (n : ℤ) :
    (layer K s).X n ≅ ∐ fun a ↦
      (sheafify (R := R)).obj
        (PresheafOfModules.RepresentedCell.summand
          (PresheafOfModules.RepresentedCell.stage (underlying K) s).augmentation n a) :=
  PreservesCoproduct.iso (sheafify (R := R)) _

theorem layer_hasRepresentedTerms (s : ℕ) : HasRepresentedTerms (layer K s) := by
  intro n
  let φ := (PresheafOfModules.RepresentedCell.stage (underlying K) s).augmentation
  refine ⟨Shrink.{w} (PresheafOfModules.RepresentedCell.Label φ n),
    (fun a ↦ ((equivShrink.{w} (PresheafOfModules.RepresentedCell.Label φ n)).symm a).1),
    ⟨layerTermIso K s n⟩⟩

theorem layer_d (s : ℕ) (n : ℤ) : (layer K s).d n (n + 1) = 0 := by
  change (sheafify (R := R)).map
    ((PresheafOfModules.RepresentedCell.Filtration.transitionQuotient
      (underlying K) s).d n (n + 1)) = 0
  rw [PresheafOfModules.RepresentedCell.FiltrationStep.quotientComplex_d,
    Functor.map_zero]

/-- Precisely the bounded-above acyclicity test of 07AC. The unbounded
resolution above alone does not establish this property of a functor. -/
def IsAdapted {D : Type*} [Category D] [Abelian D]
    (F : SheafOfModules.{w} R ⥤ D) [F.Additive] : Prop :=
  ∀ A : Complex R, (∃ b : ℤ, ∀ n : ℤ, b < n → IsZero (A.X n)) →
    HasRepresentedTerms A → A.Acyclic →
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A).Acyclic

/-- Acyclicity of a specified complex after applying the functor. -/
def IsAcyclicFor {D : Type*} [Category D] [Abelian D]
    (F : SheafOfModules.{w} R ⥤ D) [F.Additive] (A : Complex R) : Prop :=
  ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A).Acyclic

theorem IsAdapted.acyclicFor {D : Type*} [Category D] [Abelian D]
    {F : SheafOfModules.{w} R ⥤ D} [F.Additive] (hF : IsAdapted F)
    (A : Complex R) (hb : ∃ b : ℤ, ∀ n : ℤ, b < n → IsZero (A.X n))
    (hterms : HasRepresentedTerms A) (hA : A.Acyclic) : IsAcyclicFor F A :=
  hF A hb hterms hA

end SheafOfModules.RepresentedCellResolution
