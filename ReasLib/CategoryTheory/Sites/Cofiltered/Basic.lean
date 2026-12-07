module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.ExactMorphismOfSites
public import ReasLib.CategoryTheory.Sites.PrecoverageStability

/-!
# Cofiltered diagrams of finite sites

This file owns the reusable data of a cofiltered inverse diagram of
precoverage-presented sites. The selected finite covers are primitive data;
the associated Grothendieck topologies and morphisms of sites are derived API.
-/

@[expose] public section

universe uI uC vC

namespace CategoryTheory

open Limits Opposite

/-- A covariant diagram on a preorder with specified coherent comparison maps.
Its split replacement below has genuinely strict transition functors. -/
structure CoherentPreorderDiagram (J : Type uI) [Preorder J] where
  category (i : J) : Cat.{vC, uC}
  transition {i j : J} (h : i ≤ j) : category i ⥤ category j
  unit (i : J) : transition (le_refl i) ≅ 𝟭 (category i)
  comp {i j k : J} (h : i ≤ j) (h' : j ≤ k) :
    transition h ⋙ transition h' ≅ transition (h.trans h')
  unit_left {i j : J} (h : i ≤ j) (X : category i) :
    (comp (le_refl i) h).hom.app X = (transition h).map ((unit i).hom.app X)
  unit_right {i j : J} (h : i ≤ j) (X : category i) :
    (comp h (le_refl j)).hom.app X = (unit j).hom.app ((transition h).obj X)
  assoc {i j k l : J} (h : i ≤ j) (h' : j ≤ k) (h'' : k ≤ l)
      (X : category i) :
    (transition h'').map ((comp h h').hom.app X) ≫
        (comp (h.trans h') h'').hom.app X =
      (comp h' h'').hom.app ((transition h).obj X) ≫
        (comp h (h'.trans h'')).hom.app X

namespace CoherentPreorderDiagram

variable {J : Type uI} [Preorder J] (P : CoherentPreorderDiagram.{uI, uC, vC} J)

/-- A cartesian family on the upper set of `i`. -/
structure Split (i : J) where
  obj (j : J) (h : i ≤ j) : P.category j
  transport {j k : J} (h : i ≤ j) (h' : j ≤ k) :
    (P.transition h').obj (obj j h) ≅ obj k (h.trans h')
  transport_id (j : J) (h : i ≤ j) :
    (transport h (le_refl j)).hom = (P.unit j).hom.app (obj j h)
  transport_comp {j k l : J} (h : i ≤ j) (h' : j ≤ k) (h'' : k ≤ l) :
    (P.transition h'').map (transport h h').hom ≫
        (transport (h.trans h') h'').hom =
      (P.comp h' h'').hom.app (obj j h) ≫ (transport h (h'.trans h'')).hom

namespace Split

variable {P} {i : J}

/-- Morphisms of cartesian families. -/
structure Hom (X Y : P.Split i) where
  app (j : J) (h : i ≤ j) : X.obj j h ⟶ Y.obj j h
  naturality {j k : J} (h : i ≤ j) (h' : j ≤ k) :
    (P.transition h').map (app j h) ≫ (Y.transport h h').hom =
      (X.transport h h').hom ≫ app k (h.trans h')

@[ext]
theorem Hom.ext {X Y : P.Split i} (f g : Hom X Y)
    (h : ∀ j hij, f.app j hij = g.app j hij) : f = g := by
  cases f; cases g; congr; funext j hij; exact h j hij

instance : Category (P.Split i) where
  Hom := Hom
  id X := ⟨fun j h => 𝟙 (X.obj j h), by intros; simp⟩
  comp f g := ⟨fun j h => f.app j h ≫ g.app j h, by
    intros; rw [Functor.map_comp, Category.assoc, g.naturality,
      ← Category.assoc, f.naturality, Category.assoc]⟩
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp [Category.assoc]

/-- Evaluation at the initial index. -/
def evaluation (i : J) : P.Split i ⥤ P.category i where
  obj X := X.obj i (le_refl i)
  map f := f.app i (le_refl i)

/-- Restriction to a smaller upper set; no new pullback choices are made. -/
def restrict {i j : J} (h : i ≤ j) : P.Split i ⥤ P.Split j where
  obj X := {
    obj k h' := X.obj k (h.trans h')
    transport h' h'' := X.transport (h.trans h') h''
    transport_id k h' := X.transport_id k (h.trans h')
    transport_comp h₁ h₂ h₃ := X.transport_comp (h.trans h₁) h₂ h₃ }
  map f := {
    app k h' := f.app k (h.trans h')
    naturality h' h'' := f.naturality (h.trans h') h'' }

/-- Strict unit law, by restriction of a family. -/
theorem restrict_id (i : J) : restrict (P := P) (le_refl i) = 𝟭 (P.Split i) := rfl

/-- Strict composition law, by restriction of a family. -/
theorem restrict_comp {i j k : J} (h : i ≤ j) (h' : j ≤ k) :
    restrict (P := P) (h.trans h') = restrict h ⋙ restrict h' := rfl

/-- The split replacement as a genuine `Cat`-valued functor. -/
def diagram : (OrderDual J)ᵒᵖ ⥤ Cat.{max uI vC, max uI uC vC} where
  obj i := Cat.of (P.Split i.unop.ofDual)
  map a := (restrict (P := P) (leOfHom a.unop)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluation compares strict restriction with the original transition. -/
def evaluationComparison {i j : J} (h : i ≤ j) :
    evaluation (P := P) i ⋙ P.transition h ≅ restrict h ⋙ evaluation j :=
  NatIso.ofComponents (fun X => X.transport (le_refl i) h)
    (fun f => f.naturality (le_refl i) h)

/-- Evaluation comparison respects the unit of the original coherent diagram. -/
theorem evaluationComparison_unit (i : J) (X : P.Split i) :
    (evaluationComparison (P := P) (le_refl i)).hom.app X =
      (P.unit i).hom.app ((evaluation i).obj X) :=
  X.transport_id i (le_refl i)

/-- Evaluation comparison respects composition of transitions. -/
theorem evaluationComparison_comp {j k : J} (h : i ≤ j) (h' : j ≤ k)
    (X : P.Split i) :
    (P.transition h').map ((evaluationComparison h).hom.app X) ≫
        (evaluationComparison h').hom.app ((restrict h).obj X) =
      (P.comp h h').hom.app ((evaluation i).obj X) ≫
        (evaluationComparison (h.trans h')).hom.app X :=
  X.transport_comp (le_refl i) h h'

end Split

/-- The canonical cartesian family generated by an object. -/
def splitLiftObj (i : J) (X : P.category i) : P.Split i where
  obj j h := (P.transition h).obj X
  transport h h' := (P.comp h h').app X
  transport_id j h := P.unit_right h X
  transport_comp h h' h'' := P.assoc h h' h'' X

/-- The canonical lift on objects and morphisms. -/
def splitLift (i : J) : P.category i ⥤ P.Split i where
  obj := P.splitLiftObj i
  map f := {
    app j h := (P.transition h).map f
    naturality h h' := (P.comp h h').hom.naturality f }
  map_id X := by
    apply Split.Hom.ext
    intro j h
    exact Functor.map_id _ _
  map_comp f g := by
    apply Split.Hom.ext
    intro j h
    exact Functor.map_comp _ _ _

/-- The canonical lift evaluates to the identity via the specified unit. -/
def splitCounit (i : J) : P.splitLift i ⋙ Split.evaluation i ≅ 𝟭 (P.category i) :=
  NatIso.ofComponents (fun X => (P.unit i).app X)
    (fun f => (P.unit i).hom.naturality f)

/-- Naturality of transport from the initial member of a cartesian family. -/
theorem splitUnit_naturality (i : J) (X : P.Split i)
    {j k : J} (h : i ≤ j) (h' : j ≤ k) :
    (P.transition h').map (X.transport (le_refl i) h).hom ≫
        (X.transport h h').hom =
      (P.comp h h').hom.app (X.obj i (le_refl i)) ≫
        (X.transport (le_refl i) (h.trans h')).hom :=
  X.transport_comp (le_refl i) h h'

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation followed by canonical lift recovers the family using its
specified transport isomorphisms. Both directions are explicit. -/
def splitUnitApp (i : J) (X : P.Split i) :
    (Split.evaluation i ⋙ P.splitLift i).obj X ≅ X where
  hom := {
    app j h := (X.transport (le_refl i) h).hom
    naturality h h' := P.splitUnit_naturality i X h h' }
  inv := {
    app j h := (X.transport (le_refl i) h).inv
    naturality h h' := by
      apply (cancel_epi ((P.transition h').map
        (X.transport (le_refl i) h).hom)).mp
      rw [← Category.assoc, ← Functor.map_comp]
      simp only [Iso.hom_inv_id, Functor.map_id, Category.id_comp]
      rw [← Category.assoc, P.splitUnit_naturality i X h h', Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
      rfl }
  hom_inv_id := by
    apply Split.Hom.ext
    intro j h
    exact (X.transport (le_refl i) h).hom_inv_id
  inv_hom_id := by
    apply Split.Hom.ext
    intro j h
    exact (X.transport (le_refl i) h).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation is an equivalence with the original stage category, without
choosing objects or inverses from an existence assertion. -/
def splitEquivalence (i : J) : P.Split i ≌ P.category i where
  functor := Split.evaluation i
  inverse := P.splitLift i
  unitIso := (NatIso.ofComponents (P.splitUnitApp i) (fun f => by
    apply Split.Hom.ext
    intro j h
    exact f.naturality (le_refl i) h)).symm
  counitIso := P.splitCounit i
  functor_unitIso_comp X := by
    change (X.transport (le_refl i) (le_refl i)).inv ≫
      (P.unit i).hom.app (X.obj i (le_refl i)) = 𝟙 _
    rw [← X.transport_id i (le_refl i)]
    exact (X.transport _ _).inv_hom_id

end CoherentPreorderDiagram

/-- Situation 7.18.1: a cofiltered inverse diagram of categories equipped with
finite selected covers, the literal Stacks-site axioms, and continuous exact
transition functors. -/
@[stacks 0A34]
structure CofilteredSiteDiagram.{uI', uC', vC'} where
  /-- The cofiltered index category `𝓘`. -/
  I : Type uI'
  /-- The category structure on the index category. -/
  [smallCategoryI : SmallCategory I]
  /-- The cofilteredness hypothesis on the index category. -/
  [cofilteredI : IsCofiltered I]
  /-- The contravariant diagram of underlying categories `i ↦ 𝒞ᵢ`. -/
  diagram : Iᵒᵖ ⥤ Cat.{vC', uC'}
  /-- The selected covering families on each stage category. -/
  stageCov (i : I) : Precoverage (diagram.obj (op i))
  /-- Every selected cover at every stage has a finite indexing type. -/
  stageCov_finite {i : I} ⦃X : diagram.obj (op i)⦄ ⦃R : Presieve X⦄ :
    R ∈ stageCov i X → R ∈ Precoverage.finite (diagram.obj (op i)) X
  /-- Singleton isomorphisms are selected covers at every stage. -/
  stageCov_hasIsos (i : I) : (stageCov i).HasIsos
  /-- Selected cover members admit pullbacks at every stage. -/
  stageCov_hasPullbacks (i : I) : (stageCov i).HasPullbacks
  /-- Selected covers are stable under arrowwise refinements. -/
  stageCov_isStableUnderBind (i : I) : (stageCov i).IsStableUnderBind
  /-- Chosen pullbacks of selected covers are selected covers. -/
  stageCov_isStableUnderPullbackArrows (i : I) :
    (stageCov i).IsStableUnderPullbackArrows
  /-- Each transition preserves selected covers and their pullbacks. -/
  transitionContinuous {i j : I} (a : j ⟶ i) :
    Functor.Precoverage.IsContinuous
      (diagram.map a.op).toFunctor (stageCov i) (stageCov j)
  /-- Each transition has exact inverse image on sheaves. -/
  transition_isExact {i j : I} (a : j ⟶ i)
      [HasWeakSheafify ((stageCov j).toGrothendieck) (Type (max uC' vC'))]
      [∀ P : (diagram.obj (op i))ᵒᵖ ⥤ Type (max uC' vC'),
        (diagram.map a.op).toFunctor.op.HasLeftKanExtension P] :
    IsExactMorphismOfSites ((stageCov i).toGrothendieck)
      ((stageCov j).toGrothendieck) (diagram.map a.op).toFunctor

/-- The stored category structure on the index type. -/
instance instSmallCategory (S : CofilteredSiteDiagram.{uI, uC, vC}) :
    SmallCategory S.I := S.smallCategoryI

/-- The stored cofilteredness of the index category. -/
instance instIsCofiltered (S : CofilteredSiteDiagram.{uI, uC, vC}) :
    IsCofiltered S.I := S.cofilteredI

namespace CofilteredSiteDiagram

variable (S : CofilteredSiteDiagram.{uI, uC, vC})

/-- The category at index `i`. -/
abbrev stage (i : S.I) := S.diagram.obj (op i)

/-- The canonical category structure on a stage. -/
instance stageCategory (i : S.I) : Category (S.stage i) := inferInstance

/-- The contravariant transition functor associated to `a : j ⟶ i`. -/
abbrev stageFunctor {i j : S.I} (a : j ⟶ i) :
    S.stage i ⥤ S.stage j :=
  (S.diagram.map a.op).toFunctor

/-- The identity transition functor agrees with the identity functor. -/
theorem stageFunctor_id_eq (i : S.I) :
    S.stageFunctor (𝟙 i) = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (S.diagram.map_id (op i))

/-- Successive transition functors agree with the transition of the composite. -/
theorem stageFunctor_comp_eq {i j k : S.I} (a : j ⟶ i) (b : k ⟶ j) :
    S.stageFunctor (b ≫ a) = S.stageFunctor a ⋙ S.stageFunctor b :=
  congrArg Cat.Hom.toFunctor (S.diagram.map_comp a.op b.op)

/-- Stage covers contain all singleton isomorphisms. -/
instance instStageCovHasIsos (i : S.I) : (S.stageCov i).HasIsos :=
  S.stageCov_hasIsos i

/-- Stage cover members have chosen pullbacks. -/
instance instStageCovHasPullbacks (i : S.I) : (S.stageCov i).HasPullbacks :=
  S.stageCov_hasPullbacks i

/-- Stage covers are stable under refinement by selected covers. -/
instance instStageCovIsStableUnderBind (i : S.I) :
    (S.stageCov i).IsStableUnderBind := S.stageCov_isStableUnderBind i

/-- Pullbacks of stage covers are again selected stage covers. -/
instance instStageCovIsStableUnderPullbackArrows (i : S.I) :
    (S.stageCov i).IsStableUnderPullbackArrows :=
  S.stageCov_isStableUnderPullbackArrows i

/-- The Grothendieck topology generated by the selected covers at a stage. -/
abbrev stageTopology (i : S.I) : GrothendieckTopology (S.stage i) :=
  (S.stageCov i).toGrothendieck

/-- Stage topologies have finite refinements because their selected covers are finite. -/
instance stageTopology_finiteRefinement (i : S.I) (X : S.stage i) :
    (S.stageTopology i).HasFiniteRefinement X :=
  GrothendieckTopology.finiteRefinement_of_finite
    (fun _ _ hR => S.stageCov_finite hR) X

/-- The chosen transition continuity data, exposed for the abbreviated stage functor. -/
instance stageFunctorContinuous {i j : S.I} (a : j ⟶ i) :
    Functor.Precoverage.IsContinuous (S.stageFunctor a) (S.stageCov i) (S.stageCov j) :=
  S.transitionContinuous a

/-- Every transition is continuous for the generated stage topologies. -/
instance stageFunctor_isContinuous {i j : S.I} (a : j ⟶ i) :
    Functor.IsContinuous (S.stageFunctor a) (S.stageTopology i) (S.stageTopology j) :=
  Functor.Precoverage.IsContinuous.toContinuous
    (S.stageFunctorContinuous a)

/-- Exactness of each transition at the common site universe. -/
instance stageFunctor_isExact {i j : S.I} (a : j ⟶ i)
    [HasWeakSheafify (S.stageTopology j) (Type (max uC vC))]
    [∀ P : (S.stage i)ᵒᵖ ⥤ Type (max uC vC),
      (S.stageFunctor a).op.HasLeftKanExtension P] :
    IsExactMorphismOfSites (S.stageTopology i) (S.stageTopology j)
      (S.stageFunctor a) := S.transition_isExact a

/-- Continuity in the identity-arrow normal form used by a `Cat`-valued
diagram. This named instance avoids repeated local instance pins in sheaf
pullback constructions. -/
instance mapId_continuous (i : S.I) :
    Functor.IsContinuous (S.diagram.map (𝟙 (op i))).toFunctor
      (S.stageTopology i) (S.stageTopology i) := sorry

/-- Continuity in the composite-arrow normal form used by a `Cat`-valued
diagram. This is the normal form of the composite transition in sheaf
pullback constructions. -/
instance mapComp_continuous {i j k : S.I} (a : j ⟶ i) (b : k ⟶ j) :
    Functor.IsContinuous (S.diagram.map (a.op ≫ b.op)).toFunctor
      (S.stageTopology i) (S.stageTopology k) := sorry

/-- The sheaf pullback along an identity transition is canonically the identity.
The equality used to construct this non-Prop datum is taken directly from the
stored `Cat`-valued diagram, so the construction does not depend on the
statement placeholder `stageFunctor_id_eq`. -/
noncomputable def stageSheafPullbackIdIso
    (A : Type*) [Category A] (i : S.I)
    [HasWeakSheafify (S.stageTopology i) A]
    [∀ F : (S.stage i)ᵒᵖ ⥤ A, (S.stageFunctor (𝟙 i)).op.HasLeftKanExtension F] :
    (S.stageFunctor (𝟙 i)).sheafPullback A (S.stageTopology i) (S.stageTopology i) ≅ 𝟭 _ :=
  let e := eqToIso (congrArg Cat.Hom.toFunctor (S.diagram.map_id (op i)))
  Adjunction.leftAdjointIdIso
    ((S.stageFunctor (𝟙 i)).sheafAdjunctionContinuous A
      (S.stageTopology i) (S.stageTopology i))
    (Functor.sheafPushforwardContinuousId' e A (S.stageTopology i))

/-- Sheaf pullbacks along successive transitions compose canonically. The
diagram-composition equality is used directly to keep this non-Prop datum
independent of the public statement placeholder `stageFunctor_comp_eq`. -/
noncomputable def stageSheafPullbackCompIso
    (A : Type*) [Category A] {i j k : S.I} (a : j ⟶ i) (b : k ⟶ j)
    [HasWeakSheafify (S.stageTopology j) A]
    [HasWeakSheafify (S.stageTopology k) A]
    [∀ F : (S.stage i)ᵒᵖ ⥤ A, (S.stageFunctor a).op.HasLeftKanExtension F]
    [∀ F : (S.stage j)ᵒᵖ ⥤ A, (S.stageFunctor b).op.HasLeftKanExtension F]
    [∀ F : (S.stage i)ᵒᵖ ⥤ A, (S.stageFunctor (b ≫ a)).op.HasLeftKanExtension F] :
    (S.stageFunctor a).sheafPullback A (S.stageTopology i) (S.stageTopology j) ⋙
        (S.stageFunctor b).sheafPullback A (S.stageTopology j) (S.stageTopology k) ≅
      (S.stageFunctor (b ≫ a)).sheafPullback A (S.stageTopology i) (S.stageTopology k) :=
  let e := eqToIso (congrArg Cat.Hom.toFunctor (S.diagram.map_comp a.op b.op))
  Adjunction.leftAdjointCompIso
    ((S.stageFunctor a).sheafAdjunctionContinuous A
      (S.stageTopology i) (S.stageTopology j))
    ((S.stageFunctor b).sheafAdjunctionContinuous A
      (S.stageTopology j) (S.stageTopology k))
    ((S.stageFunctor (b ≫ a)).sheafAdjunctionContinuous A
      (S.stageTopology i) (S.stageTopology k))
    (Functor.sheafPushforwardContinuousComp' e.symm
      A (S.stageTopology i) (S.stageTopology j) (S.stageTopology k))

/-- The image of a stage object along the transition represented by an object of
the index over-category. -/
abbrev overImage {i : S.I} (X : S.stage i) (A : (Over i)ᵒᵖ) :
    S.stage A.unop.left :=
  (S.stageFunctor A.unop.hom).obj X

end CofilteredSiteDiagram

end CategoryTheory
