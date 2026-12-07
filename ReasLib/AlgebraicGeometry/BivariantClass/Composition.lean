module

public import ReasLib.AlgebraicGeometry.BivariantClass.ComponentRestriction
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Reindex
public import Mathlib.Algebra.DirectSum.Ring
import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Operations

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

/-- The grading identity used by composition of cap operations. -/
theorem compDegree (k p q : ℤ) : (k - q) - p = k - (p + q) := by ring

/-- The comparison map into the pullback used to compose two cap operations commutes. -/
theorem compLift_comm
    {S : Scheme.{u}} {X Y Z X' Z' : Over S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : X' ⟶ X) (fg' : X' ⟶ Z') (h : Z' ⟶ Z)
    (square : IsPullback i.left fg'.left (f ≫ g).left h.left) :
    fg'.left ≫ h.left = (i ≫ f).left ≫ g.left := by
  simpa [Category.assoc] using square.w.symm

/-- The underlying comparison map from a square for `f ≫ g` to the pullback of `g`. -/
def compLiftLeft
    {S : Scheme.{u}} {X Y Z X' Z' : Over S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : X' ⟶ X) (fg' : X' ⟶ Z') (h : Z' ⟶ Z)
    (square : IsPullback i.left fg'.left (f ≫ g).left h.left) :
    X'.left ⟶ (ComponentRestriction.baseChange g h).left :=
  pullback.lift fg'.left (i ≫ f).left (compLift_comm f g i fg' h square)

/-- The comparison map for composition respects the maps to the base scheme. -/
theorem compLift_over
    {S : Scheme.{u}} {X Y Z X' Z' : Over S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : X' ⟶ X) (fg' : X' ⟶ Z') (h : Z' ⟶ Z)
    (square : IsPullback i.left fg'.left (f ≫ g).left h.left) :
    compLiftLeft f g i fg' h square ≫ (ComponentRestriction.baseChange g h).hom =
      X'.hom := by
  change
    pullback.lift fg'.left (i ≫ f).left (compLift_comm f g i fg' h square) ≫
        (pullback.snd h.left g.left ≫ Y.hom) = X'.hom
  rw [← Category.assoc, pullback.lift_snd]
  calc
    (i ≫ f).left ≫ Y.hom = i.left ≫ (f.left ≫ Y.hom) := by
      simp only [Over.comp_left, Category.assoc]
    _ = i.left ≫ X.hom := by rw [Over.w f]
    _ = X'.hom := Over.w i

/-- The comparison from a square for `f ≫ g` to the canonical pullback of `g`. -/
def compLift
    {S : Scheme.{u}} {X Y Z X' Z' : Over S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : X' ⟶ X) (fg' : X' ⟶ Z') (h : Z' ⟶ Z)
    (square : IsPullback i.left fg'.left (f ≫ g).left h.left) :
    X' ⟶ ComponentRestriction.baseChange g h :=
  Over.homMk (compLiftLeft f g i fg' h square) (compLift_over f g i fg' h square)

/-- The source projection from a locally finite-type base change is locally of finite type. -/
theorem locallyOfFiniteTypeBaseChangeToSource
    {S : Scheme.{u}} {Y Z Z' : Over S} (g : Y ⟶ Z) (h : Z' ⟶ Z)
    [LocallyOfFiniteType h.left] :
    LocallyOfFiniteType (ComponentRestriction.baseChangeToSource g h).left :=
  MorphismProperty.pullback_snd h.left g.left inferInstance

/-- The comparison square used by the first cap operation in a composite is cartesian. -/
theorem compLift_isPullback
    {S : Scheme.{u}} {X Y Z X' Z' : Over S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : X' ⟶ X) (fg' : X' ⟶ Z') (h : Z' ⟶ Z)
    (square : IsPullback i.left fg'.left (f ≫ g).left h.left) :
    IsPullback i.left (compLift f g i fg' h square).left f.left
      (ComponentRestriction.baseChangeToSource g h).left := by
  have compLift_source :
      (compLift f g i fg' h square).left ≫
          (ComponentRestriction.baseChangeToSource g h).left = (i ≫ f).left := by
    change compLiftLeft f g i fg' h square ≫ pullback.snd h.left g.left =
      (i ≫ f).left
    exact pullback.lift_snd _ _ _
  have compLift_target :
      (compLift f g i fg' h square).left ≫
          (ComponentRestriction.baseChangeToTarget g h).left = fg'.left := by
    change compLiftLeft f g i fg' h square ≫ pullback.fst h.left g.left = fg'.left
    exact pullback.lift_fst _ _ _
  have w : i.left ≫ f.left =
      compLiftLeft f g i fg' h square ≫ pullback.snd h.left g.left := by
    change i.left ≫ f.left =
      compLiftLeft f g i fg' h square ≫ pullback.snd h.left g.left
    symm
    change
      pullback.lift fg'.left (i ≫ f).left (compLift_comm f g i fg' h square) ≫
          pullback.snd h.left g.left = (i ≫ f).left
    exact pullback.lift_snd _ _ _
  refine { w := w, isLimit' := ⟨PullbackCone.IsLimit.mk _
    -- Cancel the canonical base-change square using the lift in the input square.
    (fun s ↦ square.lift s.fst
      (s.snd ≫ (ComponentRestriction.baseChangeToTarget g h).left) (by
      calc
        s.fst ≫ (f ≫ g).left = (s.fst ≫ f.left) ≫ g.left := by
          simp only [Over.comp_left, Category.assoc]
        _ = (s.snd ≫ (ComponentRestriction.baseChangeToSource g h).left) ≫ g.left := by
          rw [s.condition]
        _ = (s.snd ≫ (ComponentRestriction.baseChangeToTarget g h).left) ≫ h.left := by
          simpa only [Category.assoc] using
            congrArg (fun e ↦ s.snd ≫ e)
              (ComponentRestriction.baseChange_isPullback g h).w))
    (by intro s; exact square.lift_fst _ _ _)
    (by
      intro s
      apply (ComponentRestriction.baseChange_isPullback g h).hom_ext
      · calc
          (square.lift s.fst
              (s.snd ≫ (ComponentRestriction.baseChangeToTarget g h).left) _ ≫
              (compLift f g i fg' h square).left) ≫
              (ComponentRestriction.baseChangeToSource g h).left =
              s.fst ≫ f.left := by
                rw [Category.assoc, compLift_source]
                simpa only [Over.comp_left, Category.assoc] using
                  congrArg (fun e ↦ e ≫ f.left)
                    (square.lift_fst s.fst
                      (s.snd ≫ (ComponentRestriction.baseChangeToTarget g h).left) (by
                        calc
                          s.fst ≫ (f ≫ g).left = (s.fst ≫ f.left) ≫ g.left := by
                            simp only [Over.comp_left, Category.assoc]
                          _ = (s.snd ≫ (ComponentRestriction.baseChangeToSource g h).left) ≫
                              g.left := by rw [s.condition]
                          _ = (s.snd ≫ (ComponentRestriction.baseChangeToTarget g h).left) ≫
                              h.left := by
                            simpa only [Category.assoc] using
                              congrArg (fun e ↦ s.snd ≫ e)
                                (ComponentRestriction.baseChange_isPullback g h).w))
          _ = s.snd ≫ (ComponentRestriction.baseChangeToSource g h).left :=
            s.condition
      · calc
          (square.lift s.fst
              (s.snd ≫ (ComponentRestriction.baseChangeToTarget g h).left) _ ≫
              (compLift f g i fg' h square).left) ≫
              (ComponentRestriction.baseChangeToTarget g h).left =
              square.lift s.fst
                (s.snd ≫ (ComponentRestriction.baseChangeToTarget g h).left) _ ≫
                fg'.left := by
                rw [Category.assoc, compLift_target]
          _ = s.snd ≫ (ComponentRestriction.baseChangeToTarget g h).left :=
            square.lift_snd _ _ _)
    (by
      intro s m hm₁ hm₂
      apply square.hom_ext
      · simpa only [IsPullback.lift_fst] using hm₁
      · have hm := congrArg
          (fun e ↦ e ≫ (ComponentRestriction.baseChangeToTarget g h).left) hm₂
        have hm' : m ≫ fg'.left =
            s.snd ≫ (ComponentRestriction.baseChangeToTarget g h).left := by
          calc
            m ≫ fg'.left =
                (m ≫ (compLift f g i fg' h square).left) ≫
                  (ComponentRestriction.baseChangeToTarget g h).left := by
              rw [Category.assoc, compLift_target]
            _ = s.snd ≫ (ComponentRestriction.baseChangeToTarget g h).left := hm
        exact hm'.trans
          (square.lift_snd s.fst
            (s.snd ≫ (ComponentRestriction.baseChangeToTarget g h).left) _).symm)⟩ }
/-- The cap family obtained by first applying a class for `g` and then one for `f`. -/
def compCap
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) {p q : ℤ}
    (c : BivariantClass delta f p) (d : BivariantClass delta g q) :
    CapFamily delta (f ≫ g) (p + q) :=
  fun {X' Z'} _ _ i fg' h _ square k ↦
    -- Local instance justification (proof-local temporary data): both cap maps require this finite-type proof for the base-change object.
    letI := ComponentRestriction.locallyOfFiniteTypeBaseChange g h
    -- Local instance justification (proof-local temporary data): the first cap map requires this finite-type proof for the base-change projection.
    letI := locallyOfFiniteTypeBaseChangeToSource g h
    (RelativeChow.castDegree delta (compDegree k p q)).comp
      ((c.cap i (compLift f g i fg' h square)
        (ComponentRestriction.baseChangeToSource g h)
        (compLift_isPullback f g i fg' h square) (k - q)).comp
      (d.cap (ComponentRestriction.baseChangeToSource g h)
        (ComponentRestriction.baseChangeToTarget g h) h
        (ComponentRestriction.baseChange_isPullback g h) k))

/-- Composed cap families preserve proper pushforward. -/
theorem compCap_map_proper
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) {p q : ℤ}
    (c : BivariantClass delta f p) (d : BivariantClass delta g q) :
    CompatibleWithProperPushforward delta (compCap delta f g c d) := by
  intro X' Y' X'' Y'' _ _ _ _ i f' g' _ outer j f'' h inner _ _ k alpha
  letI : LocallyOfFiniteType (ComponentRestriction.baseChange g g').hom :=
    ComponentRestriction.locallyOfFiniteTypeBaseChange g g'
  letI : LocallyOfFiniteType (ComponentRestriction.baseChange g (h ≫ g')).hom :=
    ComponentRestriction.locallyOfFiniteTypeBaseChange g (h ≫ g')
  let basePB := ComponentRestriction.baseChange_isPullback g g'
  let basePB' := ComponentRestriction.baseChange_isPullback g (h ≫ g')
  let mleft : (ComponentRestriction.baseChange g (h ≫ g')).left ⟶
      (ComponentRestriction.baseChange g g').left :=
    basePB.lift
      (ComponentRestriction.baseChangeToSource g (h ≫ g')).left
      ((ComponentRestriction.baseChangeToTarget g (h ≫ g')).left ≫ h.left)
      (by
        simpa only [Over.comp_left, Category.assoc] using basePB'.w)
  let m : ComponentRestriction.baseChange g (h ≫ g') ⟶
      ComponentRestriction.baseChange g g' :=
    Over.homMk mleft (by
      have hm_snd : mleft ≫ (ComponentRestriction.baseChangeToSource g g').left =
          (ComponentRestriction.baseChangeToSource g (h ≫ g')).left := by
        exact basePB.lift_fst _ _ _
      simpa [ComponentRestriction.baseChange] using
        congrArg (fun t => t ≫ Y.hom) hm_snd)
  have hm_pull : IsPullback m.left
      (ComponentRestriction.baseChangeToTarget g (h ≫ g')).left
      (ComponentRestriction.baseChangeToTarget g g').left h.left := by
    change IsPullback mleft
      (ComponentRestriction.baseChangeToTarget g (h ≫ g')).left
      (ComponentRestriction.baseChangeToTarget g g').left h.left
    simpa [mleft] using (IsPullback.of_right' basePB' basePB)
  letI : IsProper m.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hm_pull.flip inferInstance
  have hcompSq :
      IsPullback (j ≫ i).left f''.left (f ≫ g).left (h ≫ g').left :=
    inner.paste_horiz outer
  have hL_source :
      (compLift f g i f' g' outer).left ≫
          (ComponentRestriction.baseChangeToSource g g').left = (i ≫ f).left := by
    change compLiftLeft f g i f' g' outer ≫ pullback.snd g'.left g.left = (i ≫ f).left
    exact pullback.lift_snd _ _ _
  have hL_target :
      (compLift f g i f' g' outer).left ≫
          (ComponentRestriction.baseChangeToTarget g g').left = f'.left := by
    change compLiftLeft f g i f' g' outer ≫ pullback.fst g'.left g.left = f'.left
    exact pullback.lift_fst _ _ _
  have hL'_source :
      (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫
          (ComponentRestriction.baseChangeToSource g (h ≫ g')).left = (j ≫ i ≫ f).left := by
    change compLiftLeft f g (j ≫ i) f'' (h ≫ g') hcompSq ≫
      pullback.snd (h ≫ g').left g.left = (j ≫ i ≫ f).left
    exact pullback.lift_snd _ _ _
  have hL'_target :
      (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫
          (ComponentRestriction.baseChangeToTarget g (h ≫ g')).left = f''.left := by
    change compLiftLeft f g (j ≫ i) f'' (h ≫ g') hcompSq ≫
      pullback.fst (h ≫ g').left g.left = f''.left
    exact pullback.lift_fst _ _ _
  have hm_source :
      m.left ≫ (ComponentRestriction.baseChangeToSource g g').left =
        (ComponentRestriction.baseChangeToSource g (h ≫ g')).left := by
    exact basePB.lift_fst _ _ _
  have hm_target :
      m.left ≫ (ComponentRestriction.baseChangeToTarget g g').left =
        (ComponentRestriction.baseChangeToTarget g (h ≫ g')).left ≫ h.left := by
    exact basePB.lift_snd _ _ _
  have hm_source_over :
      m ≫ ComponentRestriction.baseChangeToSource g g' =
        ComponentRestriction.baseChangeToSource g (h ≫ g') := by
    apply Over.OverMorphism.ext
    exact hm_source
  have hcomm :
      j.left ≫ (compLift f g i f' g' outer).left =
        (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫ m.left := by
    apply basePB.hom_ext
    · calc
        j.left ≫ (compLift f g i f' g' outer).left ≫
            (ComponentRestriction.baseChangeToSource g g').left =
            j.left ≫ (i ≫ f).left := by
              simpa only [Category.assoc] using
                congrArg (fun t => j.left ≫ t) hL_source
        _ = (j ≫ i).left ≫ f.left := by simp [Over.comp_left, Category.assoc]
        _ = (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫
            (ComponentRestriction.baseChangeToSource g (h ≫ g')).left := by
              simpa only [Category.assoc, Over.comp_left] using hL'_source.symm
        _ = (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫ m.left ≫
            (ComponentRestriction.baseChangeToSource g g').left := by
              simpa only [Category.assoc] using
                congrArg (fun t =>
                  (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫ t) hm_source.symm
    · calc
        j.left ≫ (compLift f g i f' g' outer).left ≫
            (ComponentRestriction.baseChangeToTarget g g').left =
            j.left ≫ f'.left := by
              simpa only [Category.assoc] using
                congrArg (fun t => j.left ≫ t) hL_target
        _ = f''.left ≫ h.left := by
              simpa only [Over.comp_left] using inner.w
        _ = (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫
            ((ComponentRestriction.baseChangeToTarget g (h ≫ g')).left ≫ h.left) := by
              simpa only [Category.assoc] using
                (congrArg (fun t => t ≫ h.left) hL'_target).symm
        _ = (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫ m.left ≫
            (ComponentRestriction.baseChangeToTarget g g').left := by
              simpa only [Category.assoc] using
                congrArg (fun t =>
                  (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫ t) hm_target.symm
  have hOuterC :
      IsPullback i.left (compLift f g i f' g' outer).left f.left
        (ComponentRestriction.baseChangeToSource g g').left :=
    compLift_isPullback f g i f' g' outer
  have hCompC :
      IsPullback (j ≫ i).left
        (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left f.left
        (ComponentRestriction.baseChangeToSource g (h ≫ g')).left :=
    compLift_isPullback f g (j ≫ i) f'' (h ≫ g') hcompSq
  have hInnerC :
      IsPullback j.left
        (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left
        (compLift f g i f' g' outer).left m.left := by
    apply (IsPullback.paste_horiz_iff hOuterC hcomm).mp
    simpa only [hm_source, Over.comp_left] using hCompC
  simp only [compCap]
  have hd := d.map_proper
    (i := ComponentRestriction.baseChangeToSource g g')
    (f' := ComponentRestriction.baseChangeToTarget g g')
    (g := g') basePB
    (j := m) (f'' := ComponentRestriction.baseChangeToTarget g (h ≫ g'))
    (h := h) hm_pull k alpha
  simp only [AddMonoidHom.comp_apply]
  rw [hd]
  have hc := c.map_proper
    (i := i) (f' := compLift f g i f' g' outer)
    (g := ComponentRestriction.baseChangeToSource g g') hOuterC
    (j := j)
    (f'' := compLift f g (j ≫ i) f'' (h ≫ g') hcompSq)
    (h := m) hInnerC (k - q)
    ((d.cap (m ≫ ComponentRestriction.baseChangeToSource g g')
      (ComponentRestriction.baseChangeToTarget g (h ≫ g')) (h ≫ g')
      (hm_pull.paste_horiz basePB) k alpha))
  rw [hc]
  have cast_map {a b : ℤ} (e : a = b)
      (x : RelativeChow delta X'' a) :
      ChowGroup.map delta X'' X' j b
          ((RelativeChow.castDegree (X := X'') delta e) x) =
        (RelativeChow.castDegree (X := X') delta e)
          (ChowGroup.map delta X'' X' j a x) := by
    cases e
    rfl
  simp only [hm_source_over]
  simpa only [RelativeChow.castDegree_apply] using
    (cast_map (e := compDegree k p q)
      ((c.cap (j ≫ i)
        (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq)
        (ComponentRestriction.baseChangeToSource g (h ≫ g'))
        (compLift_isPullback f g (j ≫ i) f'' (h ≫ g') hcompSq)
        (k - q))
        ((d.cap (ComponentRestriction.baseChangeToSource g (h ≫ g'))
          (ComponentRestriction.baseChangeToTarget g (h ≫ g')) (h ≫ g')
          basePB' k alpha)))).symm



/-- Composed cap families preserve flat pullback. -/
theorem compCap_pullback_flat
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) {p q : ℤ}
    (c : BivariantClass delta f p) (d : BivariantClass delta g q) :
    CompatibleWithFlatPullback delta (compCap delta f g c d) := by
  intro X' Y' X'' Y'' _ _ _ _ i f' g' _ outer j f'' h inner r _ _ _ _ k alpha
  letI : LocallyOfFiniteType (ComponentRestriction.baseChange g g').hom :=
    ComponentRestriction.locallyOfFiniteTypeBaseChange g g'
  letI : LocallyOfFiniteType (ComponentRestriction.baseChange g (h ≫ g')).hom :=
    ComponentRestriction.locallyOfFiniteTypeBaseChange g (h ≫ g')
  let basePB := ComponentRestriction.baseChange_isPullback g g'
  let basePB' := ComponentRestriction.baseChange_isPullback g (h ≫ g')
  let mleft : (ComponentRestriction.baseChange g (h ≫ g')).left ⟶
      (ComponentRestriction.baseChange g g').left :=
    basePB.lift
      (ComponentRestriction.baseChangeToSource g (h ≫ g')).left
      ((ComponentRestriction.baseChangeToTarget g (h ≫ g')).left ≫ h.left)
      (by
        simpa only [Over.comp_left, Category.assoc] using basePB'.w)
  let m : ComponentRestriction.baseChange g (h ≫ g') ⟶
      ComponentRestriction.baseChange g g' :=
    Over.homMk mleft (by
      have hm_snd : mleft ≫ (ComponentRestriction.baseChangeToSource g g').left =
          (ComponentRestriction.baseChangeToSource g (h ≫ g')).left := by
        exact basePB.lift_fst _ _ _
      simpa [ComponentRestriction.baseChange] using
        congrArg (fun t => t ≫ Y.hom) hm_snd)
  have hm_pull : IsPullback m.left
      (ComponentRestriction.baseChangeToTarget g (h ≫ g')).left
      (ComponentRestriction.baseChangeToTarget g g').left h.left := by
    change IsPullback mleft
      (ComponentRestriction.baseChangeToTarget g (h ≫ g')).left
      (ComponentRestriction.baseChangeToTarget g g').left h.left
    simpa [mleft] using (IsPullback.of_right' basePB' basePB)
  letI : Flat m.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hm_pull.flip inferInstance
  letI : Scheme.Hom.RelativeDimension m.left r :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := fun (_ _ : Scheme.{u}) t ↦ Scheme.Hom.RelativeDimension t r)
      hm_pull.flip inferInstance
  have hcompSq :
      IsPullback (j ≫ i).left f''.left (f ≫ g).left (h ≫ g').left :=
    inner.paste_horiz outer
  have hL_source :
      (compLift f g i f' g' outer).left ≫
          (ComponentRestriction.baseChangeToSource g g').left = (i ≫ f).left := by
    change compLiftLeft f g i f' g' outer ≫ pullback.snd g'.left g.left = (i ≫ f).left
    exact pullback.lift_snd _ _ _
  have hL_target :
      (compLift f g i f' g' outer).left ≫
          (ComponentRestriction.baseChangeToTarget g g').left = f'.left := by
    change compLiftLeft f g i f' g' outer ≫ pullback.fst g'.left g.left = f'.left
    exact pullback.lift_fst _ _ _
  have hL'_source :
      (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫
          (ComponentRestriction.baseChangeToSource g (h ≫ g')).left = (j ≫ i ≫ f).left := by
    change compLiftLeft f g (j ≫ i) f'' (h ≫ g') hcompSq ≫
      pullback.snd (h ≫ g').left g.left = (j ≫ i ≫ f).left
    exact pullback.lift_snd _ _ _
  have hL'_target :
      (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫
          (ComponentRestriction.baseChangeToTarget g (h ≫ g')).left = f''.left := by
    change compLiftLeft f g (j ≫ i) f'' (h ≫ g') hcompSq ≫
      pullback.fst (h ≫ g').left g.left = f''.left
    exact pullback.lift_fst _ _ _
  have hm_source :
      m.left ≫ (ComponentRestriction.baseChangeToSource g g').left =
        (ComponentRestriction.baseChangeToSource g (h ≫ g')).left := by
    exact basePB.lift_fst _ _ _
  have hm_target :
      m.left ≫ (ComponentRestriction.baseChangeToTarget g g').left =
        (ComponentRestriction.baseChangeToTarget g (h ≫ g')).left ≫ h.left := by
    exact basePB.lift_snd _ _ _
  have hm_source_over :
      m ≫ ComponentRestriction.baseChangeToSource g g' =
        ComponentRestriction.baseChangeToSource g (h ≫ g') := by
    apply Over.OverMorphism.ext
    exact hm_source
  have hcomm :
      j.left ≫ (compLift f g i f' g' outer).left =
        (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫ m.left := by
    apply basePB.hom_ext
    · calc
        j.left ≫ (compLift f g i f' g' outer).left ≫
            (ComponentRestriction.baseChangeToSource g g').left =
            j.left ≫ (i ≫ f).left := by
              simpa only [Category.assoc] using
                congrArg (fun t => j.left ≫ t) hL_source
        _ = (j ≫ i).left ≫ f.left := by simp [Over.comp_left, Category.assoc]
        _ = (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫
            (ComponentRestriction.baseChangeToSource g (h ≫ g')).left := by
              simpa only [Category.assoc, Over.comp_left] using hL'_source.symm
        _ = (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫ m.left ≫
            (ComponentRestriction.baseChangeToSource g g').left := by
              simpa only [Category.assoc] using
                congrArg (fun t =>
                  (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫ t) hm_source.symm
    · calc
        j.left ≫ (compLift f g i f' g' outer).left ≫
            (ComponentRestriction.baseChangeToTarget g g').left =
            j.left ≫ f'.left := by
              simpa only [Category.assoc] using
                congrArg (fun t => j.left ≫ t) hL_target
        _ = f''.left ≫ h.left := by
              simpa only [Over.comp_left] using inner.w
        _ = (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫
            ((ComponentRestriction.baseChangeToTarget g (h ≫ g')).left ≫ h.left) := by
              simpa only [Category.assoc] using
                (congrArg (fun t => t ≫ h.left) hL'_target).symm
        _ = (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫ m.left ≫
            (ComponentRestriction.baseChangeToTarget g g').left := by
              simpa only [Category.assoc] using
                congrArg (fun t =>
                  (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left ≫ t) hm_target.symm
  have hOuterC :
      IsPullback i.left (compLift f g i f' g' outer).left f.left
        (ComponentRestriction.baseChangeToSource g g').left :=
    compLift_isPullback f g i f' g' outer
  have hCompC :
      IsPullback (j ≫ i).left
        (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left f.left
        (ComponentRestriction.baseChangeToSource g (h ≫ g')).left :=
    compLift_isPullback f g (j ≫ i) f'' (h ≫ g') hcompSq
  have hInnerC :
      IsPullback j.left
        (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq).left
        (compLift f g i f' g' outer).left m.left := by
    apply (IsPullback.paste_horiz_iff hOuterC hcomm).mp
    simpa only [hm_source, Over.comp_left] using hCompC
  have hd := d.pullback_flat
    (i := ComponentRestriction.baseChangeToSource g g')
    (f' := ComponentRestriction.baseChangeToTarget g g')
    (g := g') basePB
    (j := m) (f'' := ComponentRestriction.baseChangeToTarget g (h ≫ g'))
    (h := h) hm_pull r k alpha
  simp only [hm_source_over] at hd
  have hc := c.pullback_flat
    (i := i) (f' := compLift f g i f' g' outer)
    (g := ComponentRestriction.baseChangeToSource g g') hOuterC
    (j := j)
    (f'' := compLift f g (j ≫ i) f'' (h ≫ g') hcompSq)
    (h := m) hInnerC r (k - q)
    (d.cap (ComponentRestriction.baseChangeToSource g g')
      (ComponentRestriction.baseChangeToTarget g g') g' basePB k alpha)
  simp only [hm_source_over] at hc
  have cast_heq {T : Over S} [LocallyOfFiniteType T.hom]
      {a b : ℤ} (e : a = b) (x : RelativeChow delta T a) :
      HEq (RelativeChow.castDegree delta e x) x := by
    cases e
    rfl
  have cap_heq {a b : ℤ} (e : a = b)
      {x : RelativeChow delta (ComponentRestriction.baseChange g (h ≫ g')) a}
      {y : RelativeChow delta (ComponentRestriction.baseChange g (h ≫ g')) b}
      (hxy : HEq x y) :
      HEq (c.cap (j ≫ i) (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq)
          (ComponentRestriction.baseChangeToSource g (h ≫ g')) hCompC a x)
        (c.cap (j ≫ i) (compLift f g (j ≫ i) f'' (h ≫ g') hcompSq)
          (ComponentRestriction.baseChangeToSource g (h ≫ g')) hCompC b y) := by
    cases e
    cases eq_of_heq hxy
    rfl
  have flat_cast {a b : ℤ} (e : a = b) (x : RelativeChow delta X' a) :
      HEq (ChowGroup.flatPullback delta X'' X' j r a x)
        (ChowGroup.flatPullback delta X'' X' j r b
          (RelativeChow.castDegree delta e x)) := by
    cases e
    rfl
  simp only [compCap, AddMonoidHom.comp_apply]
  refine (cast_heq _ _).trans ?_
  refine (cap_heq (by omega : k + (r : ℤ) - q = (k - q) + r) hd).trans ?_
  refine hc.trans ?_
  exact flat_cast (compDegree k p q) _


/-- Composed cap families preserve effective-Cartier Gysin pullback. -/
theorem compCap_gysin_cartier
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) {p q : ℤ}
    (c : BivariantClass delta f p) (d : BivariantClass delta g q) :
    CompatibleWithCartierGysin delta (compCap delta f g c d) := sorry

/-- Homogeneous composition of bivariant classes on composable morphisms. -/
def comp
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) {p q : ℤ}
    (c : BivariantClass delta f p) (d : BivariantClass delta g q) :
    BivariantClass delta (f ≫ g) (p + q) where
  cap := compCap delta f g c d
  map_proper := compCap_map_proper delta f g c d
  pullback_flat := compCap_pullback_flat delta f g c d
  gysin_cartier := compCap_gysin_cartier delta f g c d

/-- Homogeneous composition acts by the explicitly composed cap family. -/
theorem comp_cap
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) {p q : ℤ}
    (c : BivariantClass delta f p) (d : BivariantClass delta g q)
    {X' Z' : Over S} [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Z'.hom]
    (i : X' ⟶ X) (fg' : X' ⟶ Z') (h : Z' ⟶ Z) [LocallyOfFiniteType h.left]
    (square : IsPullback i.left fg'.left (f ≫ g).left h.left) (k : ℤ) :
    (comp delta f g c d).cap i fg' h square k =
      compCap delta f g c d i fg' h square k := rfl

/-- Homogeneous bivariant composition is associative. `HEq` accounts for transport
along `Category.assoc` and `Int.add_assoc` (Stacks Project, Tag 0B76). -/
theorem comp_assoc
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {W X Y Z : Over S} [LocallyOfFiniteType W.hom] [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) {p q r : ℤ}
    (c : BivariantClass delta f p) (d : BivariantClass delta g q)
    (e : BivariantClass delta h r) :
    HEq (comp delta (f ≫ g) h (comp delta f g c d) e)
      (comp delta f (g ≫ h) c (comp delta g h d e)) := sorry

/-- Homogeneous composition preserves pointwise addition in its first variable. -/
theorem add_comp
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) {p q : ℤ}
    (c c' : BivariantClass delta f p) (d : BivariantClass delta g q) :
    comp delta f g (pointwiseAdd delta f p c c') d =
      pointwiseAdd delta (f ≫ g) (p + q) (comp delta f g c d) (comp delta f g c' d) := by
  apply BivariantClass.ext delta
  funext X' Z' hX hZ i fg' h hg square k
  simp only [comp, pointwiseAdd, compCap, pointwiseAdd_cap]
  ext alpha
  simp [add_assoc]

/-- Homogeneous composition preserves pointwise addition in its second variable. -/
theorem comp_add
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) {p q : ℤ}
    (c : BivariantClass delta f p) (d d' : BivariantClass delta g q) :
    comp delta f g c (pointwiseAdd delta g q d d') =
      pointwiseAdd delta (f ≫ g) (p + q) (comp delta f g c d) (comp delta f g c d') := by
  apply BivariantClass.ext delta
  funext X' Z' hX hZ i fg' h hg square k
  simp only [comp, pointwiseAdd, compCap, pointwiseAdd_cap]
  ext alpha
  simp [add_assoc]

/-- Homogeneous composition of pointwise-zero classes is pointwise zero. -/
theorem zero_comp
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) (p q : ℤ) :
    comp delta f g (pointwiseZero delta f p) (pointwiseZero delta g q) =
      pointwiseZero delta (f ≫ g) (p + q) := by
  apply BivariantClass.ext delta
  funext X' Z' hX hZ i fg' h hg square k
  simp [comp, compCap, pointwiseZero_cap]

/-- The nonnegative graded bivariant classes on a morphism. -/
abbrev Nonnegative
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) : Type (u + 1) :=
  DirectSum ℕ (fun p ↦ BivariantClass delta f (p : ℤ))

/-- The nonnegative carrier is the direct sum of its homogeneous degrees. -/
theorem nonnegative_def
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) :
    Nonnegative delta f =
      DirectSum ℕ (fun p ↦ BivariantClass delta f (p : ℤ)) := rfl

namespace Nonnegative

/-- Homogeneous bivariant composition as a biadditive map in fixed degrees. -/
def homogeneousComp
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) (p q : ℕ) :=
  ({ toFun := fun c ↦
      { toFun := fun d ↦ comp delta f g c d
        map_zero' := by
          change comp delta f g c (pointwiseZero delta g (q : ℤ)) =
            pointwiseZero delta (f ≫ g) ((p + q : ℕ) : ℤ)
          apply BivariantClass.ext delta
          funext X' Z' hX hZ i fg' h hg square k
          ext alpha
          simp [comp, compCap, pointwiseZero_cap]
        map_add' := by
          intro d d'
          exact comp_add delta f g c d d' }
     map_zero' := by
       apply DFunLike.ext _ _
       intro d
       change comp delta f g (pointwiseZero delta f (p : ℤ)) d =
         pointwiseZero delta (f ≫ g) ((p + q : ℕ) : ℤ)
       apply BivariantClass.ext delta
       funext X' Z' hX hZ i fg' h hg square k
       ext alpha
       simp [comp, compCap, pointwiseZero_cap]
     map_add' := by
       intro c c'
       apply DFunLike.ext _ _
       intro d
       exact add_comp delta f g c c' d } :
    BivariantClass delta f (p : ℤ) →+
      BivariantClass delta g (q : ℤ) →+
        BivariantClass delta (f ≫ g) (p + q : ℕ))

/-- Finite convolution of nonnegative graded bivariant classes as a biadditive map. -/
def compHom
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonnegative delta f →+ Nonnegative delta g →+ Nonnegative delta (f ≫ g) :=
  DirectSum.toAddMonoid fun p ↦
    AddMonoidHom.flip <| DirectSum.toAddMonoid fun q ↦
      AddMonoidHom.flip <|
        (DirectSum.of (fun n : ℕ ↦ BivariantClass delta (f ≫ g) (n : ℤ)) (p + q)).compHom.comp
          (homogeneousComp delta f g p q)

/-- Finite antidiagonal convolution of nonnegative graded bivariant classes. -/
def comp
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : Nonnegative delta f) (d : Nonnegative delta g) : Nonnegative delta (f ≫ g) :=
  compHom delta f g c d

/-- Transport a bivariant class along equality of its grading index. -/
def castGrading
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {f : X ⟶ Y} {p q : ℤ} (e : p = q) :=
  ({ toFun := fun c ↦ e ▸ c
     map_zero' := by cases e; rfl
     map_add' := by cases e; simp } : BivariantClass delta f p →+ BivariantClass delta f q)

/-- A pair in the `n`th antidiagonal has total integer degree `n`. -/
theorem antidiagonalDegree (n : ℕ) (ij : Finset.antidiagonal n) :
    (ij.1.1 : ℤ) + (ij.1.2 : ℤ) = (n : ℤ) := by
  exact_mod_cast (Finset.mem_antidiagonal.mp ij.2)

/-- The explicit finite antidiagonal coefficient of nonnegative composition. -/
def coefficient
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : Nonnegative delta f) (d : Nonnegative delta g) (n : ℕ) :
    BivariantClass delta (f ≫ g) (n : ℤ) :=
  ∑ ij : Finset.antidiagonal n,
    castGrading delta (antidiagonalDegree n ij)
      (BivariantClass.comp delta f g (c ij.1.1) (d ij.1.2))

/-- Degree `n` of nonnegative composition is its finite antidiagonal convolution. -/
theorem comp_apply
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : Nonnegative delta f) (d : Nonnegative delta g) (n : ℕ) :
    comp delta f g c d n = coefficient delta f g c d n := by
  classical
  have comp_zero_left (d : Nonnegative delta g) :
      comp delta f g (0 : Nonnegative delta f) d = 0 := by
    change (compHom delta f g (0 : Nonnegative delta f)) d = 0
    exact DFunLike.congr_fun ((compHom delta f g).map_zero) d
  have comp_zero_right (c : Nonnegative delta f) :
      comp delta f g c (0 : Nonnegative delta g) = 0 := by
    change (compHom delta f g c) (0 : Nonnegative delta g) = 0
    exact ((compHom delta f g) c).map_zero
  have comp_add_left (c c' : Nonnegative delta f) (d : Nonnegative delta g) :
      comp delta f g (c + c') d =
        comp delta f g c d + comp delta f g c' d := by
    change (compHom delta f g (c + c')) d = _
    exact DFunLike.congr_fun ((compHom delta f g).map_add c c') d
  have comp_add_right (c : Nonnegative delta f) (d d' : Nonnegative delta g) :
      comp delta f g c (d + d') =
        comp delta f g c d + comp delta f g c d' := by
    change (compHom delta f g c) (d + d') = _
    exact ((compHom delta f g) c).map_add d d'
  have hcomp_zero_left (p q : ℕ) (dq : BivariantClass delta g (q : ℤ)) :
      BivariantClass.comp delta f g (pointwiseZero delta f (p : ℤ)) dq =
        pointwiseZero delta (f ≫ g) ((p : ℤ) + (q : ℤ)) := by
    exact congrArg (fun F => F dq) ((homogeneousComp delta f g p q).map_zero)
  have hcomp_zero_right (p q : ℕ) (cp : BivariantClass delta f (p : ℤ)) :
      BivariantClass.comp delta f g cp (pointwiseZero delta g (q : ℤ)) =
        pointwiseZero delta (f ≫ g) ((p : ℤ) + (q : ℤ)) := by
    exact (homogeneousComp delta f g p q cp).map_zero
  have hcomp_zero_left_int {p q : ℤ} (cp : BivariantClass delta g q) :
      BivariantClass.comp delta f g (pointwiseZero delta f p) cp =
        pointwiseZero delta (f ≫ g) (p + q) := by
    apply BivariantClass.ext delta
    funext X' Z' hX hZ i fg' h hg square k
    ext alpha
    simp [BivariantClass.comp, compCap, pointwiseZero_cap]
  have hcomp_zero_right_int {p q : ℤ} (cp : BivariantClass delta f p) :
      BivariantClass.comp delta f g cp (pointwiseZero delta g q) =
        pointwiseZero delta (f ≫ g) (p + q) := by
    apply BivariantClass.ext delta
    funext X' Z' hX hZ i fg' h hg square k
    ext alpha
    simp [BivariantClass.comp, compCap, pointwiseZero_cap]
  have hcomp_add_left (p q : ℕ)
      (cp cp' : BivariantClass delta f (p : ℤ))
      (dq : BivariantClass delta g (q : ℤ)) :
      BivariantClass.comp delta f g (pointwiseAdd delta f (p : ℤ) cp cp') dq =
        pointwiseAdd delta (f ≫ g) ((p : ℤ) + (q : ℤ))
          (BivariantClass.comp delta f g cp dq) (BivariantClass.comp delta f g cp' dq) := by
    exact add_comp delta f g cp cp' dq
  have hcomp_add_right (p q : ℕ)
      (cp : BivariantClass delta f (p : ℤ))
      (dq dq' : BivariantClass delta g (q : ℤ)) :
      BivariantClass.comp delta f g cp (pointwiseAdd delta g (q : ℤ) dq dq') =
        pointwiseAdd delta (f ≫ g) ((p : ℤ) + (q : ℤ))
          (BivariantClass.comp delta f g cp dq) (BivariantClass.comp delta f g cp dq') := by
    exact comp_add delta f g cp dq dq'
  have comp_of_of (p q : ℕ) (cp : BivariantClass delta f (p : ℤ))
      (dq : BivariantClass delta g (q : ℤ)) :
      comp delta f g
          (DirectSum.of (fun p : ℕ ↦ BivariantClass delta f (p : ℤ)) p cp)
          (DirectSum.of (fun q : ℕ ↦ BivariantClass delta g (q : ℤ)) q dq) =
        DirectSum.of (fun n : ℕ ↦ BivariantClass delta (f ≫ g) (n : ℤ)) (p + q)
          (BivariantClass.comp delta f g cp dq) := by
    simp only [comp, compHom, DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply,
      AddMonoidHom.comp_apply]
    rfl
  have coefficient_zero_left (d : Nonnegative delta g) :
      coefficient delta f g (0 : Nonnegative delta f) d n = 0 := by
    unfold coefficient
    apply Finset.sum_eq_zero
    intro ij hij
    let p : ℕ := ij.1.1
    let q : ℕ := ij.1.2
    change (castGrading delta _ (BivariantClass.comp delta f g
      (pointwiseZero delta f (p : ℤ)) (d ij.1.2))) = 0
    rw [hcomp_zero_left p q (d ij.1.2)]
    exact (castGrading delta (antidiagonalDegree n ij)).map_zero
  have coefficient_zero_right (c : Nonnegative delta f) :
      coefficient delta f g c (0 : Nonnegative delta g) n = 0 := by
    unfold coefficient
    apply Finset.sum_eq_zero
    intro ij hij
    let p : ℕ := ij.1.1
    let q : ℕ := ij.1.2
    change (castGrading delta _ (BivariantClass.comp delta f g
      (c ij.1.1) (pointwiseZero delta g (q : ℤ)))) = 0
    rw [hcomp_zero_right p q (c ij.1.1)]
    exact (castGrading delta (antidiagonalDegree n ij)).map_zero
  have coefficient_add_left (c c' : Nonnegative delta f) (d : Nonnegative delta g) :
      coefficient delta f g (c + c') d n =
        coefficient delta f g c d n + coefficient delta f g c' d n := by
    unfold coefficient
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij hij
    let p : ℕ := ij.1.1
    let q : ℕ := ij.1.2
    change (castGrading delta _ (BivariantClass.comp delta f g
      (pointwiseAdd delta f (p : ℤ) (c ij.1.1) (c' ij.1.1)) (d ij.1.2))) =
      (castGrading delta _ (BivariantClass.comp delta f g (c ij.1.1) (d ij.1.2))) +
      (castGrading delta _ (BivariantClass.comp delta f g (c' ij.1.1) (d ij.1.2)))
    rw [hcomp_add_left p q (c ij.1.1) (c' ij.1.1) (d ij.1.2)]
    exact (castGrading delta (antidiagonalDegree n ij)).map_add _ _
  have coefficient_add_right (c : Nonnegative delta f) (d d' : Nonnegative delta g) :
      coefficient delta f g c (d + d') n =
        coefficient delta f g c d n + coefficient delta f g c d' n := by
    unfold coefficient
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij hij
    let p : ℕ := ij.1.1
    let q : ℕ := ij.1.2
    change (castGrading delta _ (BivariantClass.comp delta f g
      (c ij.1.1) (pointwiseAdd delta g (q : ℤ) (d ij.1.2) (d' ij.1.2)))) =
      (castGrading delta _ (BivariantClass.comp delta f g (c ij.1.1) (d ij.1.2))) +
      (castGrading delta _ (BivariantClass.comp delta f g (c ij.1.1) (d' ij.1.2)))
    rw [hcomp_add_right p q (c ij.1.1) (d ij.1.2) (d' ij.1.2)]
    exact (castGrading delta (antidiagonalDegree n ij)).map_add _ _
  induction c using DirectSum.induction_on with
  | zero =>
      rw [comp_zero_left, coefficient_zero_left]
      rfl
  | of p cp =>
      induction d using DirectSum.induction_on with
      | zero =>
          rw [comp_zero_right, coefficient_zero_right]
          rfl
      | of q dq =>
          rw [comp_of_of]
          simp only [coefficient]
          by_cases hpq : p + q = n
          · subst n
            let x0 : Finset.antidiagonal (p + q) :=
              ⟨(p, q), Finset.mem_antidiagonal.mpr rfl⟩
            rw [Fintype.sum_eq_single x0]
            · rw [DirectSum.of_eq_same]
              simp [x0, castGrading]
              change BivariantClass.comp delta f g cp dq = _
              rfl
            · intro x hx
              by_cases hp : p = x.1.1
              · by_cases hq : q = x.1.2
                · exfalso
                  apply hx
                  apply Subtype.ext
                  simp [x0, hp, hq]
                · simp only [DirectSum.of_apply]
                  simp [hp, hq]
                  change (castGrading delta _ (BivariantClass.comp delta f g _
                    (pointwiseZero delta g (x.1.2 : ℤ)))) = 0
                  rw [hcomp_zero_right_int]
                  exact (castGrading delta (antidiagonalDegree (p + q) x)).map_zero
              · simp only [DirectSum.of_apply]
                simp [hp]
                change (castGrading delta _ (BivariantClass.comp delta f g
                  (pointwiseZero delta f (x.1.1 : ℤ)) _)) = 0
                rw [hcomp_zero_left_int]
                exact (castGrading delta (antidiagonalDegree (p + q) x)).map_zero
          · rw [DirectSum.of_eq_of_ne (β := fun n : ℕ ↦ BivariantClass delta (f ≫ g) (n : ℤ))
                (p + q) n _ (Ne.symm hpq)]
            symm
            apply Fintype.sum_eq_zero
            intro x
            by_cases hp : p = x.1.1
            · by_cases hq : q = x.1.2
              · exfalso
                have : p + q = n := by
                  calc
                    p + q = x.1.1 + x.1.2 := by rw [hp, hq]
                    _ = n := Finset.mem_antidiagonal.mp x.2
                exact hpq this
              · simp only [DirectSum.of_apply]
                simp [hp, hq]
                change (castGrading delta _ (BivariantClass.comp delta f g _
                  (pointwiseZero delta g (x.1.2 : ℤ)))) = 0
                rw [hcomp_zero_right_int]
                exact (castGrading delta (antidiagonalDegree n x)).map_zero
            · simp only [DirectSum.of_apply]
              simp [hp]
              change (castGrading delta _ (BivariantClass.comp delta f g
                (pointwiseZero delta f (x.1.1 : ℤ)) _)) = 0
              rw [hcomp_zero_left_int]
              exact (castGrading delta (antidiagonalDegree n x)).map_zero
      | add d d' ih ih' =>
          rw [comp_add_right]
          change (comp delta f g (DirectSum.of _ p cp) d n) +
            (comp delta f g (DirectSum.of _ p cp) d' n) = _
          rw [coefficient_add_right, ih, ih']
  | add c c' ih ih' =>
      rw [comp_add_left]
      change (comp delta f g c d n) + (comp delta f g c' d n) = _
      rw [coefficient_add_left, ih, ih']

/-- Transport nonnegative graded bivariant classes along equality of morphisms. -/
def castHom
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {f f' : X ⟶ Y} (e : f = f') : Nonnegative delta f →+ Nonnegative delta f' :=
  DirectSum.map fun p ↦
    ({ toFun := fun c ↦ e ▸ c
       map_zero' := by cases e; simp
       map_add' := by cases e; simp } :
      BivariantClass delta f (p : ℤ) →+ BivariantClass delta f' (p : ℤ))

end Nonnegative

end AlgebraicGeometry.BivariantClass
