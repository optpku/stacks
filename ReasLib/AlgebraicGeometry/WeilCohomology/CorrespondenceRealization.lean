module

public import ReasLib.AlgebraicGeometry.WeilCohomology.MotivicRealization
public import ReasLib.AlgebraicGeometry.WeilCohomology.NormalizedTate

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Correspondence

noncomputable section

universe u v w x y z

namespace WeilCohomology.CorrespondenceRealization

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]

/-- The motivic morphism represented by a graded correspondence.  The source and
 target twists are retained in the object, so the correspondence itself is the
 underlying graded morphism; no representative or inverse is chosen. -/
def gradedCorrespondenceMorphism
    (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (m n : ℤ)
    (alpha : GradedCategory.ofScheme X m ⟶ GradedCategory.ofScheme Y n) :
    ChowMotive.tateTwist X m ⟶ ChowMotive.tateTwist Y n where
  f := alpha
  comm := by
    change (𝟙 (GradedCategory.ofScheme X m)) ≫ alpha ≫
      (𝟙 (GradedCategory.ofScheme Y n)) = alpha
    simp

theorem gradedCorrespondenceMorphism_f
    (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (m n : ℤ)
    (alpha : GradedCategory.ofScheme X m ⟶ GradedCategory.ofScheme Y n) :
    (gradedCorrespondenceMorphism X Y m n alpha).f = alpha := by
  rfl

/-- The motivic morphism represented by a rational correspondence.  The source is
placed in twist zero and the target in twist `r`, so the correspondence itself is
the underlying graded morphism; no representative or inverse is chosen. -/
def correspondenceMorphism
    (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (r : ℤ)
    (alpha : GradedCategory.ofScheme X 0 ⟶ GradedCategory.ofScheme Y r) :
    ChowMotive.h X ⟶ ChowMotive.tateTwist Y r where
  f := (alpha : GradedCategory.ofScheme X 0 ⟶ GradedCategory.ofScheme Y r)
  comm := by
    change (𝟙 (GradedCategory.ofScheme X 0)) ≫ alpha ≫
      (𝟙 (GradedCategory.ofScheme Y r)) = alpha
    simp

theorem correspondenceMorphism_f
    (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (r : ℤ)
    (alpha : GradedCategory.ofScheme X 0 ⟶ GradedCategory.ofScheme Y r) :
    (correspondenceMorphism X Y r alpha).f = alpha := by
  rfl

/-- The componentwise action of a graded correspondence under a realization. -/
def gradedAction
    (G : ChowMotive k (fun _ ↦ GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F))
    (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (m n i : ℤ)
    (alpha : GradedCategory.ofScheme X m ⟶ GradedCategory.ofScheme Y n) :
    (G.obj (ChowMotive.tateTwist X m)) i ⟶
      (G.obj (ChowMotive.tateTwist Y n)) i :=
  (G.map (gradedCorrespondenceMorphism X Y m n alpha)) i

theorem gradedAction_id
    (G : ChowMotive k (fun _ ↦ GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F))
    (X : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    (m i : ℤ) :
    gradedAction G X X m m i (𝟙 (GradedCategory.ofScheme X m)) = 𝟙 _ := by
  change (G.map (gradedCorrespondenceMorphism X X m m
    (𝟙 (GradedCategory.ofScheme X m)))) i = _
  rw [show gradedCorrespondenceMorphism X X m m
      (𝟙 (GradedCategory.ofScheme X m)) = 𝟙 _ by
    apply CategoryTheory.Idempotents.Karoubi.hom_ext
    rfl]
  simp

theorem gradedAction_comp
    (G : ChowMotive k (fun _ ↦ GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F))
    (X Y Z : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] [Smooth Z.hom] [Projective Z.hom]
    (m n p i : ℤ)
    (alpha : GradedCategory.ofScheme X m ⟶ GradedCategory.ofScheme Y n)
    (beta : GradedCategory.ofScheme Y n ⟶ GradedCategory.ofScheme Z p) :
    gradedAction G X Z m p i (alpha ≫ beta) =
      gradedAction G X Y m n i alpha ≫ gradedAction G Y Z n p i beta := by
  change (G.map (gradedCorrespondenceMorphism X Z m p (alpha ≫ beta))) i = _
  rw [show gradedCorrespondenceMorphism X Z m p (alpha ≫ beta) =
      gradedCorrespondenceMorphism X Y m n alpha ≫
        gradedCorrespondenceMorphism Y Z n p beta by
    apply CategoryTheory.Idempotents.Karoubi.hom_ext
    rfl]
  simp [gradedAction]

theorem gradedAction_add
    (G : ChowMotive k (fun _ ↦ GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F)) [G.Linear ℚ]
      [G.Additive]
    (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (m n i : ℤ)
    (alpha beta : GradedCategory.ofScheme X m ⟶ GradedCategory.ofScheme Y n) :
    gradedAction G X Y m n i (alpha + beta) =
      gradedAction G X Y m n i alpha + gradedAction G X Y m n i beta := by
  change (G.map (gradedCorrespondenceMorphism X Y m n (alpha + beta))) i = _
  rw [show gradedCorrespondenceMorphism X Y m n (alpha + beta) =
      gradedCorrespondenceMorphism X Y m n alpha +
        gradedCorrespondenceMorphism X Y m n beta by
    apply CategoryTheory.Idempotents.Karoubi.hom_ext
    rfl]
  rw [Functor.map_add]
  rfl

theorem gradedAction_smul
    (G : ChowMotive k (fun _ ↦ GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F)) [G.Linear ℚ]
      [G.Additive]
    (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (m n i : ℤ) (a : ℚ)
    (alpha : GradedCategory.ofScheme X m ⟶ GradedCategory.ofScheme Y n) :
    gradedAction G X Y m n i (a • alpha) =
      a • gradedAction G X Y m n i alpha := by
  change (G.map (gradedCorrespondenceMorphism X Y m n (a • alpha))) i = _
  rw [show gradedCorrespondenceMorphism X Y m n (a • alpha) =
      a • gradedCorrespondenceMorphism X Y m n alpha by
    apply CategoryTheory.Idempotents.Karoubi.hom_ext
    rfl]
  rw [Functor.map_smul]
  rfl

/-- The componentwise cohomological action of a correspondence.  It is obtained
by applying the realization functor to the canonical motivic morphism. -/
def twistedAction
    (G : ChowMotive k (fun _ ↦ GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F))
    (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (r i : ℤ)
    (alpha : GradedCategory.ofScheme X 0 ⟶ GradedCategory.ofScheme Y r) :
    (G.obj (ChowMotive.h X)) i ⟶
      (G.obj (ChowMotive.tateTwist Y r)) i :=
  (G.map (correspondenceMorphism X Y r alpha)) i

/-- The action with the Tate twist identified with the ordinary cohomological
degree shift supplied by a `TateNormalization`. -/
def action
    (G : ChowMotive k (fun _ ↦ GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F))
    (normalization : WeilCohomology.MotivicRealization.TateNormalization G)
    (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (r i : ℤ)
    (alpha : GradedCategory.ofScheme X 0 ⟶ GradedCategory.ofScheme Y r) :
    (G.obj (ChowMotive.h X)) i ⟶
      (G.obj (ChowMotive.h Y)) (i + 2 * r) :=
  gradedAction G X Y 0 r i alpha ≫
    (normalization.untwistIso Y r i).hom

theorem action_def
    (G : ChowMotive k (fun _ ↦ GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F))
    (normalization : WeilCohomology.MotivicRealization.TateNormalization G)
    (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (r i : ℤ)
    (alpha : GradedCategory.ofScheme X 0 ⟶ GradedCategory.ofScheme Y r) :
    action G normalization X Y r i alpha =
      gradedAction G X Y 0 r i alpha ≫
        (normalization.untwistIso Y r i).hom := by
  rfl

end WeilCohomology.CorrespondenceRealization
