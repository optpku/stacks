module

public import ReasLib.AlgebraicGeometry.BivariantClass.Additive
public import ReasLib.AlgebraicGeometry.ChowGroup.Clopen
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u v w

namespace AlgebraicGeometry.BivariantClass.ComponentRestriction

/-- The underlying scheme of an open object is its canonical open subscheme. -/
theorem over_left {S : Scheme.{u}} (X : Over S) (U : X.left.Opens) :
    (over X U).left = U := rfl

/-- An open subscheme of an `S`-scheme is locally of finite type over `S`. -/
theorem locallyOfFiniteTypeOver
    {S : Scheme.{u}} (X : Over S) [LocallyOfFiniteType X.hom] (U : X.left.Opens) :
    LocallyOfFiniteType (over X U).hom := by
  change LocallyOfFiniteType (U.ι ≫ X.hom)
  haveI : LocallyOfFiniteType U.ι := locallyOfFiniteType_of_isOpenImmersion U.ι
  exact locallyOfFiniteType_comp U.ι X.hom

/-- The underlying scheme morphism of the open inclusion is the canonical inclusion. -/
theorem ι_left {S : Scheme.{u}} (X : Over S) (U : X.left.Opens) :
    (ι X U).left = U.ι := rfl

/-- The inclusion of an open subscheme is locally of finite type. -/
theorem locallyOfFiniteTypeι
    {S : Scheme.{u}} (X : Over S) (U : X.left.Opens) :
    LocallyOfFiniteType (ι X U).left := by
  change LocallyOfFiniteType U.ι
  exact locallyOfFiniteType_of_isOpenImmersion U.ι

/-- Restriction of a morphism to compatible opens commutes with the structure maps. -/
theorem hom_over
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (U : X.left.Opens) (V : Y.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V) :
    f.left.resLE V U h ≫ (over Y V).hom = (over X U).hom := by
  change f.left.resLE V U h ≫ (V.ι ≫ Y.hom) = U.ι ≫ X.hom
  rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, Over.w f]

/-- The restriction of a morphism of `S`-schemes to compatible open subschemes. -/
def hom
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (U : X.left.Opens) (V : Y.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V) :
    over X U ⟶ over Y V :=
  Over.homMk (f.left.resLE V U h) (hom_over f U V h)

/-- The underlying scheme morphism of an open restriction is the canonical restriction. -/
theorem hom_left
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (U : X.left.Opens) (V : Y.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V) :
    (hom f U V h).left = f.left.resLE V U h := rfl

/-- The pullback of an `S`-morphism, regarded as an `S`-scheme through its source. -/
abbrev baseChange
    {S : Scheme.{u}} {X Y Y' : Over S} (f : X ⟶ Y) (g : Y' ⟶ Y) : Over S :=
  Over.mk (pullback.snd g.left f.left ≫ X.hom)

/-- The pullback of locally finite-type `S`-schemes is locally of finite type over `S`. -/
theorem locallyOfFiniteTypeBaseChange
    {S : Scheme.{u}} {X Y Y' : Over S}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y'.hom]
    (f : X ⟶ Y) (g : Y' ⟶ Y) : LocallyOfFiniteType (baseChange f g).hom := by
  haveI : LocallyOfFiniteType (g.left ≫ Y.hom) := by
    rw [Over.w g]
    infer_instance
  haveI : LocallyOfFiniteType g.left := locallyOfFiniteType_of_comp g.left Y.hom
  change LocallyOfFiniteType (pullback.snd g.left f.left ≫ X.hom)
  infer_instance

/-- The source projection from the canonical base change. -/
def baseChangeToSource
    {S : Scheme.{u}} {X Y Y' : Over S} (f : X ⟶ Y) (g : Y' ⟶ Y) :
    baseChange f g ⟶ X :=
  Over.homMk (pullback.snd g.left f.left)

/-- The target projection of a canonical base change commutes with structure maps. -/
theorem baseChangeToTarget_over
    {S : Scheme.{u}} {X Y Y' : Over S} (f : X ⟶ Y) (g : Y' ⟶ Y) :
    pullback.fst g.left f.left ≫ Y'.hom = (baseChange f g).hom := by
  change pullback.fst g.left f.left ≫ Y'.hom = pullback.snd g.left f.left ≫ X.hom
  rw [← Over.w g, ← Category.assoc, pullback.condition, Category.assoc, Over.w f]

/-- The target projection from the canonical base change. -/
def baseChangeToTarget
    {S : Scheme.{u}} {X Y Y' : Over S} (f : X ⟶ Y) (g : Y' ⟶ Y) :
    baseChange f g ⟶ Y' :=
  Over.homMk (pullback.fst g.left f.left) (baseChangeToTarget_over f g)

/-- The canonical base-change square is cartesian. -/
theorem baseChange_isPullback
    {S : Scheme.{u}} {X Y Y' : Over S} (f : X ⟶ Y) (g : Y' ⟶ Y) :
    IsPullback (baseChangeToSource f g).left (baseChangeToTarget f g).left
      f.left g.left := by
  change IsPullback (pullback.snd g.left f.left) (pullback.fst g.left f.left)
    f.left g.left
  exact (IsPullback.of_hasPullback g.left f.left).flip

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from a component test square to the ambient pullback commutes. -/
theorem componentLift_comm
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (U : X.left.Opens) (V : Y.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V)
    {X' Y' : Over S} (i : X' ⟶ over X U) (f' : X' ⟶ Y')
    (g : Y' ⟶ over Y V)
    (square : IsPullback i.left f'.left (hom f U V h).left g.left) :
    f'.left ≫ (g ≫ ι Y V).left = (i.left ≫ U.ι) ≫ f.left := by
  change f'.left ≫ (g.left ≫ V.ι) = (i.left ≫ U.ι) ≫ f.left
  have w : i.left ≫ f.left.resLE V U h = f'.left ≫ g.left := square.w
  calc
    _ = (i.left ≫ f.left.resLE V U h) ≫ V.ι := by rw [← Category.assoc, w]
    _ = (i.left ≫ U.ι) ≫ f.left := by
      simpa only [Category.assoc] using
        congrArg (fun t : U.toScheme ⟶ Y.left ↦ i.left ≫ t)
          (Scheme.Hom.resLE_comp_ι f.left h)

/-- The underlying comparison map from a component square to the ambient pullback. -/
def componentLiftLeft
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (U : X.left.Opens) (V : Y.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V)
    {X' Y' : Over S} (i : X' ⟶ over X U) (f' : X' ⟶ Y')
    (g : Y' ⟶ over Y V)
    (square : IsPullback i.left f'.left (hom f U V h).left g.left) :
    X'.left ⟶ (baseChange f (g ≫ ι Y V)).left :=
  pullback.lift f'.left (i.left ≫ U.ι) (componentLift_comm f U V h i f' g square)

/-- The component comparison respects the maps to the base scheme. -/
theorem componentLift_over
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (U : X.left.Opens) (V : Y.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V)
    {X' Y' : Over S} (i : X' ⟶ over X U) (f' : X' ⟶ Y')
    (g : Y' ⟶ over Y V)
    (square : IsPullback i.left f'.left (hom f U V h).left g.left) :
    componentLiftLeft f U V h i f' g square ≫
      (baseChange f (g ≫ ι Y V)).hom = X'.hom := by
  change pullback.lift _ _ _ ≫ (pullback.snd _ _ ≫ X.hom) = X'.hom
  rw [← Category.assoc, pullback.lift_snd, Category.assoc]
  exact Over.w i

/-- The comparison from a component test square to the ambient pullback. -/
def componentLift
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (U : X.left.Opens) (V : Y.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V)
    {X' Y' : Over S} (i : X' ⟶ over X U) (f' : X' ⟶ Y')
    (g : Y' ⟶ over Y V)
    (square : IsPullback i.left f'.left (hom f U V h).left g.left) :
    X' ⟶ baseChange f (g ≫ ι Y V) :=
  Over.homMk (componentLiftLeft f U V h i f' g square)
    (componentLift_over f U V h i f' g square)

set_option backward.isDefEq.respectTransparency false in
/-- The component comparison is the base change of the source open immersion. -/
theorem isOpenImmersionComponentLift
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (U : X.left.Opens) (V : Y.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V)
    {X' Y' : Over S} (i : X' ⟶ over X U) (f' : X' ⟶ Y')
    (g : Y' ⟶ over Y V)
    (square : IsPullback i.left f'.left (hom f U V h).left g.left) :
    IsOpenImmersion (componentLift f U V h i f' g square).left := by
  have outer : IsPullback i.left f'.left (U.ι ≫ f.left) (g.left ≫ V.ι) := by
    have pb := IsPullback.of_isLimit
      (PullbackCone.isLimitOfCompMono (hom f U V h).left g.left V.ι
        square.cone square.isLimit)
    simpa only [hom_left, Scheme.Hom.resLE_comp_ι, PullbackCone.mk_fst,
      PullbackCone.mk_snd, IsPullback.cone_fst, IsPullback.cone_snd] using pb
  have hs : (componentLift f U V h i f' g square).left ≫
      (baseChangeToSource f (g ≫ ι Y V)).left = i.left ≫ U.ι := by
    exact pullback.lift_snd _ _ _
  have ht : (componentLift f U V h i f' g square).left ≫
      (baseChangeToTarget f (g ≫ ι Y V)).left = f'.left := by
    exact pullback.lift_fst _ _ _
  have inner : IsPullback i.left (componentLift f U V h i f' g square).left
      U.ι (baseChangeToSource f (g ≫ ι Y V)).left := by
    apply IsPullback.of_bot _ hs.symm (baseChange_isPullback f (g ≫ ι Y V))
    simpa only [ht, Over.comp_left, ι_left] using outer
  exact MorphismProperty.of_isPullback inner (inferInstanceAs (IsOpenImmersion U.ι))

/-- The component comparison is flat. -/
theorem flatComponentLift
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (U : X.left.Opens) (V : Y.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V)
    {X' Y' : Over S} (i : X' ⟶ over X U) (f' : X' ⟶ Y')
    (g : Y' ⟶ over Y V)
    (square : IsPullback i.left f'.left (hom f U V h).left g.left) :
    Flat (componentLift f U V h i f' g square).left := by
  haveI := isOpenImmersionComponentLift f U V h i f' g square
  infer_instance

/-- The component comparison has relative dimension zero. -/
theorem relativeDimensionComponentLift
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (U : X.left.Opens) (V : Y.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V)
    {X' Y' : Over S} (i : X' ⟶ over X U) (f' : X' ⟶ Y')
    (g : Y' ⟶ over Y V)
    (square : IsPullback i.left f'.left (hom f U V h).left g.left) :
    Scheme.Hom.RelativeDimension (componentLift f U V h i f' g square).left 0 := by
  haveI := isOpenImmersionComponentLift f U V h i f' g square
  exact Scheme.Hom.relativeDimension_zero_of_isOpenImmersion _

/-- Pullback along a relative-dimension-zero component preserves the grading. -/
theorem componentDegree (k p : ℤ) : k - p + (0 : ℤ) = k - p := add_zero _

/-- Restriction of a cap family to a compatible open component. -/
noncomputable def restrictCap
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (U : X.left.Opens) (V : Y.left.Opens)
    (h : U ≤ f.left ⁻¹ᵁ V) (c : BivariantClass delta f p) :
    @CapFamily S inferInstance delta inferInstance (over X U) (over Y V)
      (locallyOfFiniteTypeOver X U) (locallyOfFiniteTypeOver Y V) (hom f U V h) p :=
  fun {X' Y' : Over S}
      [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
      (i : X' ⟶ over X U) (f' : X' ⟶ Y') (g : Y' ⟶ over Y V)
      [LocallyOfFiniteType g.left]
      (square : IsPullback i.left f'.left (hom f U V h).left g.left) (k : ℤ) ↦
    -- Local instance justification (proof-local temporary data): the ambient cap map requires this finite-type proof for the open inclusion.
    letI : LocallyOfFiniteType (ι Y V).left := locallyOfFiniteTypeι Y V
    -- Local instance justification (proof-local temporary data): the ambient cap map requires this finite-type proof for the base-change object.
    letI : LocallyOfFiniteType (baseChange f (g ≫ ι Y V)).hom :=
      locallyOfFiniteTypeBaseChange f (g ≫ ι Y V)
    -- Local instance justification (proof-local temporary data): `flatPullback` requires this flatness proof for the component comparison.
    letI : Flat
        (componentLift (f := f) (U := U) (V := V) (h := h)
          (X' := X') (Y' := Y') (i := i) (f' := f') (g := g) (square := square)).left :=
      flatComponentLift (f := f) (U := U) (V := V) (h := h)
        (X' := X') (Y' := Y') (i := i) (f' := f') (g := g) (square := square)
    -- Local instance justification (proof-local temporary data): `flatPullback` requires this relative-dimension proof for the component comparison.
    letI : Scheme.Hom.RelativeDimension
        (componentLift (f := f) (U := U) (V := V) (h := h)
          (X' := X') (Y' := Y') (i := i) (f' := f') (g := g) (square := square)).left 0 :=
      relativeDimensionComponentLift (f := f) (U := U) (V := V) (h := h)
        (X' := X') (Y' := Y') (i := i) (f' := f') (g := g) (square := square)
    (AddEquiv.toAddMonoidHom
      (@AddEquiv.cast ℤ
        (fun n : ℤ ↦ RelativeChow (S := S) (delta := delta) (X := X') (k := n))
        inferInstance
        (k - p + 0) (k - p) (componentDegree (k := k) (p := p)))).comp
      ((ChowGroup.flatPullback (S := S) (δ := delta) (X := X')
        (Y := baseChange f (g ≫ ι Y V))
        (f := componentLift (f := f) (U := U) (V := V) (h := h)
          (X' := X') (Y' := Y') (i := i) (f' := f') (g := g) (square := square))
        (r := 0) (k := k - p)).comp
        (c.cap (i := baseChangeToSource f (g ≫ ι Y V))
          (f' := baseChangeToTarget f (g ≫ ι Y V)) (g := g ≫ ι Y V)
          (baseChange_isPullback f (g ≫ ι Y V)) k))

private theorem flatPullback_map_zero
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {A B A' B' : Over S}
    [LocallyOfFiniteType A.hom] [LocallyOfFiniteType B.hom]
    [LocallyOfFiniteType A'.hom] [LocallyOfFiniteType B'.hom]
    (t : A' ⟶ A) (q : A' ⟶ B') (s : A ⟶ B) (l : B' ⟶ B)
    (square : IsPullback t.left q.left s.left l.left)
    [IsProper s.left] [IsProper q.left] [Flat l.left] [Flat t.left]
    [Scheme.Hom.RelativeDimension l.left 0] [Scheme.Hom.RelativeDimension t.left 0]
    (k : ℤ) (alpha : RelativeChow delta A k) :
    (AddEquiv.cast (M := fun n : ℤ ↦ RelativeChow delta B' n) (add_zero k))
        (ChowGroup.flatPullback delta B' B l 0 k (ChowGroup.map delta A B s k alpha)) =
      ChowGroup.map delta A' B' q k
        ((AddEquiv.cast (M := fun n : ℤ ↦ RelativeChow delta A' n) (add_zero k))
          (ChowGroup.flatPullback delta A' A t 0 k alpha)) := by
  letI : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  letI : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  letI : IsLocallyNoetherian A'.left := LocallyOfFiniteType.isLocallyNoetherian A'.hom
  letI : IsLocallyNoetherian B'.left := LocallyOfFiniteType.isLocallyNoetherian B'.hom
  have bc :
      ChowGroup.flatPullback delta B' B l 0 k (ChowGroup.map delta A B s k alpha) =
        ChowGroup.map delta A' B' q (k + 0)
          (ChowGroup.flatPullback delta A' A t 0 k alpha) := by
    refine Quotient.inductionOn alpha ?_
    intro beta
    change chowClass _ (k + 0)
        (CycleGroup.flatPullback delta B' B l 0 k
          (CycleGroup.mapHom s.left _ _ k beta)) =
      chowClass _ (k + 0)
        (CycleGroup.mapHom q.left _ _ (k + 0)
          (CycleGroup.flatPullback delta A' A t 0 k beta))
    exact congrArg (chowClass _ (k + 0))
      (CycleGroup.flatPullback_map_of_isPullback delta A B A' B' t q s l square 0 k beta)
  have cast_map {a b : ℤ} (e : a = b) (x : RelativeChow delta A' a) :
      (AddEquiv.cast (M := fun n : ℤ ↦ RelativeChow delta B' n) e)
          (ChowGroup.map delta A' B' q a x) =
        ChowGroup.map delta A' B' q b
          ((AddEquiv.cast (M := fun n : ℤ ↦ RelativeChow delta A' n) e) x) := by
    cases e
    rfl
  rw [bc, cast_map]

/-- Component restriction preserves proper pushforward. -/
theorem restrictCap_map_proper
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (U : X.left.Opens) (V : Y.left.Opens)
    (h : U ≤ f.left ⁻¹ᵁ V) (c : BivariantClass delta f p) :
    CompatibleWithProperPushforward delta (restrictCap delta f p U V h c) := by
  intro X' Y' X'' Y'' _ _ _ _ i f' g _ outer j f'' t inner _ _ k alpha
  letI : LocallyOfFiniteType (ι Y V).left := locallyOfFiniteTypeι Y V
  letI : LocallyOfFiniteType (baseChange f (g ≫ ι Y V)).hom :=
    locallyOfFiniteTypeBaseChange f (g ≫ ι Y V)
  letI : LocallyOfFiniteType (baseChange f ((t ≫ g) ≫ ι Y V)).hom :=
    locallyOfFiniteTypeBaseChange f ((t ≫ g) ≫ ι Y V)
  let ambient := baseChange_isPullback f (g ≫ ι Y V)
  let ambient' := baseChange_isPullback f ((t ≫ g) ≫ ι Y V)
  let mleft := ambient.lift
    (baseChangeToSource f ((t ≫ g) ≫ ι Y V)).left
    ((baseChangeToTarget f ((t ≫ g) ≫ ι Y V)).left ≫ t.left)
    (by simpa only [Over.comp_left, Category.assoc] using ambient'.w)
  let m : baseChange f ((t ≫ g) ≫ ι Y V) ⟶ baseChange f (g ≫ ι Y V) :=
    Over.homMk mleft (by
      have hs : mleft ≫ (baseChangeToSource f (g ≫ ι Y V)).left =
          (baseChangeToSource f ((t ≫ g) ≫ ι Y V)).left := ambient.lift_fst _ _ _
      simpa [baseChange] using congrArg (fun z ↦ z ≫ X.hom) hs)
  have m_pull : IsPullback m.left
      (baseChangeToTarget f ((t ≫ g) ≫ ι Y V)).left
      (baseChangeToTarget f (g ≫ ι Y V)).left t.left := by
    have ambient'_assoc : IsPullback
        (baseChangeToSource f ((t ≫ g) ≫ ι Y V)).left
        (baseChangeToTarget f ((t ≫ g) ≫ ι Y V)).left
        f.left (t.left ≫ (g ≫ ι Y V).left) := by
      simpa only [Over.comp_left, Category.assoc] using ambient'
    simpa [m, mleft] using (IsPullback.of_right' ambient'_assoc ambient)
  letI : IsProper m.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback m_pull.flip inferInstance
  have m_source : m ≫ baseChangeToSource f (g ≫ ι Y V) =
      baseChangeToSource f ((t ≫ g) ≫ ι Y V) := by
    apply Over.OverMorphism.ext
    exact ambient.lift_fst _ _ _
  let outer' := inner.paste_horiz outer
  let l := componentLift f U V h i f' g outer
  let l' := componentLift f U V h (j ≫ i) f'' (t ≫ g) outer'
  letI : Flat l.left := flatComponentLift f U V h i f' g outer
  letI : Flat l'.left := flatComponentLift f U V h (j ≫ i) f'' (t ≫ g) outer'
  letI : Scheme.Hom.RelativeDimension l.left 0 :=
    relativeDimensionComponentLift f U V h i f' g outer
  letI : Scheme.Hom.RelativeDimension l'.left 0 :=
    relativeDimensionComponentLift f U V h (j ≫ i) f'' (t ≫ g) outer'
  have l_source : l.left ≫ (baseChangeToSource f (g ≫ ι Y V)).left =
      i.left ≫ U.ι := pullback.lift_snd _ _ _
  have l_target : l.left ≫ (baseChangeToTarget f (g ≫ ι Y V)).left =
      f'.left := pullback.lift_fst _ _ _
  have l'_source : l'.left ≫ (baseChangeToSource f ((t ≫ g) ≫ ι Y V)).left =
      (j ≫ i).left ≫ U.ι := pullback.lift_snd _ _ _
  have l'_target : l'.left ≫ (baseChangeToTarget f ((t ≫ g) ≫ ι Y V)).left =
      f''.left := pullback.lift_fst _ _ _
  have m_target : m.left ≫ (baseChangeToTarget f (g ≫ ι Y V)).left =
      (baseChangeToTarget f ((t ≫ g) ≫ ι Y V)).left ≫ t.left :=
    ambient.lift_snd _ _ _
  have comm : j.left ≫ l.left = l'.left ≫ m.left := by
    apply ambient.hom_ext
    · have ms : m.left ≫ (baseChangeToSource f (g ≫ ι Y V)).left =
          (baseChangeToSource f ((t ≫ g) ≫ ι Y V)).left :=
        congrArg (fun z ↦ z.left) m_source
      simpa only [Category.assoc, l_source, ms, Over.comp_left] using l'_source.symm
    · calc
        (j.left ≫ l.left) ≫ (baseChangeToTarget f (g ≫ ι Y V)).left =
            j.left ≫ f'.left := by rw [Category.assoc, l_target]
        _ = f''.left ≫ t.left := inner.w
        _ = (l'.left ≫ m.left) ≫ (baseChangeToTarget f (g ≫ ι Y V)).left := by
          rw [Category.assoc, m_target, ← Category.assoc, l'_target]
  have comparison : IsPullback j.left l'.left l.left m.left := by
    apply IsPullback.of_bot _ comm m_pull
    simpa only [l_target, l'_target] using inner
  have cap_proper := c.map_proper
    (baseChangeToSource f (g ≫ ι Y V)) (baseChangeToTarget f (g ≫ ι Y V))
    (g ≫ ι Y V) ambient m
    (baseChangeToTarget f ((t ≫ g) ≫ ι Y V)) t m_pull k alpha
  simp only [m_source] at cap_proper
  dsimp only [restrictCap, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe]
  rw [cap_proper]
  exact flatPullback_map_zero delta l' j m l comparison.flip (k - p) _

/-- Component restriction preserves flat pullback. -/
theorem restrictCap_pullback_flat
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (U : X.left.Opens) (V : Y.left.Opens)
    (h : U ≤ f.left ⁻¹ᵁ V) (c : BivariantClass delta f p) :
    CompatibleWithFlatPullback delta (restrictCap delta f p U V h c) := by
  intro X' Y' X'' Y'' _ _ _ _ i f' g _ outer j f'' t inner r _ _ _ _ k alpha
  letI : LocallyOfFiniteType (ι Y V).left := locallyOfFiniteTypeι Y V
  letI : LocallyOfFiniteType (baseChange f (g ≫ ι Y V)).hom :=
    locallyOfFiniteTypeBaseChange f (g ≫ ι Y V)
  letI : LocallyOfFiniteType (baseChange f ((t ≫ g) ≫ ι Y V)).hom :=
    locallyOfFiniteTypeBaseChange f ((t ≫ g) ≫ ι Y V)
  let ambient := baseChange_isPullback f (g ≫ ι Y V)
  let ambient' := baseChange_isPullback f ((t ≫ g) ≫ ι Y V)
  let mleft := ambient.lift
    (baseChangeToSource f ((t ≫ g) ≫ ι Y V)).left
    ((baseChangeToTarget f ((t ≫ g) ≫ ι Y V)).left ≫ t.left)
    (by simpa only [Over.comp_left, Category.assoc] using ambient'.w)
  let m : baseChange f ((t ≫ g) ≫ ι Y V) ⟶ baseChange f (g ≫ ι Y V) :=
    Over.homMk mleft (by
      have hs : mleft ≫ (baseChangeToSource f (g ≫ ι Y V)).left =
          (baseChangeToSource f ((t ≫ g) ≫ ι Y V)).left := ambient.lift_fst _ _ _
      simpa [baseChange] using congrArg (fun z ↦ z ≫ X.hom) hs)
  have m_pull : IsPullback m.left
      (baseChangeToTarget f ((t ≫ g) ≫ ι Y V)).left
      (baseChangeToTarget f (g ≫ ι Y V)).left t.left := by
    have ambient'_assoc : IsPullback
        (baseChangeToSource f ((t ≫ g) ≫ ι Y V)).left
        (baseChangeToTarget f ((t ≫ g) ≫ ι Y V)).left
        f.left (t.left ≫ (g ≫ ι Y V).left) := by
      simpa only [Over.comp_left, Category.assoc] using ambient'
    simpa [m, mleft] using (IsPullback.of_right' ambient'_assoc ambient)
  letI : Flat m.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback m_pull.flip inferInstance
  letI : Scheme.Hom.RelativeDimension m.left r :=
    (Scheme.Hom.instRelativeDimensionIsStableUnderBaseChange r).of_isPullback
      m_pull.flip inferInstance
  have m_source : m ≫ baseChangeToSource f (g ≫ ι Y V) =
      baseChangeToSource f ((t ≫ g) ≫ ι Y V) := by
    apply Over.OverMorphism.ext
    exact ambient.lift_fst _ _ _
  let outer' := inner.paste_horiz outer
  let l := componentLift f U V h i f' g outer
  let l' := componentLift f U V h (j ≫ i) f'' (t ≫ g) outer'
  letI : Flat l.left := flatComponentLift f U V h i f' g outer
  letI : Flat l'.left := flatComponentLift f U V h (j ≫ i) f'' (t ≫ g) outer'
  letI : Scheme.Hom.RelativeDimension l.left 0 :=
    relativeDimensionComponentLift f U V h i f' g outer
  letI : Scheme.Hom.RelativeDimension l'.left 0 :=
    relativeDimensionComponentLift f U V h (j ≫ i) f'' (t ≫ g) outer'
  have l_source : l.left ≫ (baseChangeToSource f (g ≫ ι Y V)).left =
      i.left ≫ U.ι := pullback.lift_snd _ _ _
  have l_target : l.left ≫ (baseChangeToTarget f (g ≫ ι Y V)).left =
      f'.left := pullback.lift_fst _ _ _
  have l'_source : l'.left ≫ (baseChangeToSource f ((t ≫ g) ≫ ι Y V)).left =
      (j ≫ i).left ≫ U.ι := pullback.lift_snd _ _ _
  have l'_target : l'.left ≫ (baseChangeToTarget f ((t ≫ g) ≫ ι Y V)).left =
      f''.left := pullback.lift_fst _ _ _
  have m_target : m.left ≫ (baseChangeToTarget f (g ≫ ι Y V)).left =
      (baseChangeToTarget f ((t ≫ g) ≫ ι Y V)).left ≫ t.left :=
    ambient.lift_snd _ _ _
  have comm : j.left ≫ l.left = l'.left ≫ m.left := by
    apply ambient.hom_ext
    · have ms : m.left ≫ (baseChangeToSource f (g ≫ ι Y V)).left =
          (baseChangeToSource f ((t ≫ g) ≫ ι Y V)).left :=
        congrArg (fun z ↦ z.left) m_source
      simpa only [Category.assoc, l_source, ms, Over.comp_left] using l'_source.symm
    · calc
        (j.left ≫ l.left) ≫ (baseChangeToTarget f (g ≫ ι Y V)).left =
            j.left ≫ f'.left := by rw [Category.assoc, l_target]
        _ = f''.left ≫ t.left := inner.w
        _ = (l'.left ≫ m.left) ≫ (baseChangeToTarget f (g ≫ ι Y V)).left := by
          rw [Category.assoc, m_target, ← Category.assoc, l'_target]
  have comparison : IsPullback j.left l'.left l.left m.left := by
    apply IsPullback.of_bot _ comm m_pull
    simpa only [l_target, l'_target] using inner
  have cap_flat := c.pullback_flat
    (baseChangeToSource f (g ≫ ι Y V)) (baseChangeToTarget f (g ≫ ι Y V))
    (g ≫ ι Y V) ambient m
    (baseChangeToTarget f ((t ≫ g) ≫ ι Y V)) t m_pull r k alpha
  simp only [m_source] at cap_flat
  have interchange := BivariantClass.flatPullbackCap_pullbackFlat delta l 0
    (𝟙 X') l (𝟙 (baseChange f (g ≫ ι Y V)))
    (by simpa only [Over.id_left] using IsPullback.id_horiz l.left)
    j l' m comparison r (k - p)
    (c.cap (baseChangeToSource f (g ≫ ι Y V))
      (baseChangeToTarget f (g ≫ ι Y V)) (g ≫ ι Y V) ambient k alpha)
  have cast_heq {M : ℤ → Type u} [∀ n, AddCommGroup (M n)]
      {a b : ℤ} (e : a = b) (x : M a) : HEq (AddEquiv.cast e x) x := by
    cases e
    rfl
  have pull_heq {a b : ℤ} (e : a = b)
      (x : RelativeChow delta (baseChange f ((t ≫ g) ≫ ι Y V)) a)
      (y : RelativeChow delta (baseChange f ((t ≫ g) ≫ ι Y V)) b)
      (hxy : HEq x y) :
      HEq (ChowGroup.flatPullback delta X'' _ l' 0 a x)
        (ChowGroup.flatPullback delta X'' _ l' 0 b y) := by
    cases e
    cases hxy
    rfl
  have shifted := pull_heq (a := k + (r : ℤ) - p) (b := k - p + (r : ℤ))
    (by omega) _ _ cap_flat
  dsimp only [BivariantClass.flatPullbackCap, AddMonoidHom.comp_apply,
    AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe] at interchange
  have clean_interchange :
      HEq
        (ChowGroup.flatPullback delta X'' _ l' 0 (k - p + (r : ℤ))
          (ChowGroup.flatPullback delta _ _ m r (k - p)
            (c.cap (baseChangeToSource f (g ≫ ι Y V))
              (baseChangeToTarget f (g ≫ ι Y V)) (g ≫ ι Y V) ambient k alpha)))
        (ChowGroup.flatPullback delta X'' X' j r (k - p)
          ((AddEquiv.cast (M := fun n : ℤ ↦ RelativeChow delta X' n)
              (componentDegree k p))
            (ChowGroup.flatPullback delta X' _ l 0 (k - p)
              (c.cap (baseChangeToSource f (g ≫ ι Y V))
                (baseChangeToTarget f (g ≫ ι Y V)) (g ≫ ι Y V) ambient k alpha)))) := by
    refine ((cast_heq (M := fun n : ℤ ↦ RelativeChow delta X'' n) _ _).symm.trans
      interchange).trans ?_
    have transport {a b : ℤ} (e : a = b)
        (x : RelativeChow delta X' a) (y : RelativeChow delta X' b)
        (hxy : HEq x y) :
        HEq (ChowGroup.flatPullback delta X'' X' j r a x)
          (ChowGroup.flatPullback delta X'' X' j r b y) := by
      cases e
      cases hxy
      rfl
    apply transport (by simp)
    exact (cast_heq (M := fun n : ℤ ↦ RelativeChow delta X' n) _ _).trans
      (cast_heq (M := fun n : ℤ ↦ RelativeChow delta X' n) _ _).symm
  dsimp only [restrictCap, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe]
  exact (cast_heq (M := fun n : ℤ ↦ RelativeChow delta X'' n) _ _).trans
    (shifted.trans clean_interchange)

/-- Component restriction preserves effective-Cartier Gysin pullback. -/
theorem restrictCap_gysin_cartier
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (U : X.left.Opens) (V : Y.left.Opens)
    (h : U ≤ f.left ⁻¹ᵁ V) (c : BivariantClass delta f p) :
    CompatibleWithCartierGysin delta (restrictCap delta f p U V h c) := sorry

/-- Restriction of a bivariant class to one compatible open component. -/
noncomputable def restrict
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (U : X.left.Opens) (V : Y.left.Opens)
    (h : U ≤ f.left ⁻¹ᵁ V) :
    BivariantClass delta f p → BivariantClass delta (hom f U V h) p :=
  fun c ↦
    { cap := restrictCap delta f p U V h c
      map_proper := restrictCap_map_proper delta f p U V h c
      pullback_flat := restrictCap_pullback_flat delta f p U V h c
      gysin_cartier := restrictCap_gysin_cartier delta f p U V h c }

private theorem cap_ext
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {f : X ⟶ Y} {p : ℤ} {c d : BivariantClass delta f p}
    (h : (c.cap : CapFamily delta f p) = (d.cap : CapFamily delta f p)) : c = d := by
  cases c
  cases d
  simpa only [BivariantClass.mk.injEq] using h

/-- Restriction to one component sends the pointwise-zero class to zero. -/
theorem restrict_zero
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (U : X.left.Opens) (V : Y.left.Opens)
    (h : U ≤ f.left ⁻¹ᵁ V) :
    restrict delta f p U V h (pointwiseZero delta f p) =
      pointwiseZero delta (hom f U V h) p := by
  apply cap_ext delta
  funext X' Y' _ _ i f' g _ square k
  dsimp only [restrict, restrictCap, pointwiseZero]
  rw [AddMonoidHom.comp_zero, AddMonoidHom.comp_zero]

/-- Restriction to one component preserves pointwise addition. -/
theorem restrict_add
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) (U : X.left.Opens) (V : Y.left.Opens)
    (h : U ≤ f.left ⁻¹ᵁ V) (c d : BivariantClass delta f p) :
    restrict delta f p U V h (pointwiseAdd delta f p c d) =
      pointwiseAdd delta (hom f U V h) p
        (restrict delta f p U V h c) (restrict delta f p U V h d) := by
  apply cap_ext delta
  funext X' Y' _ _ i f' g _ square k
  dsimp only [restrict, restrictCap, pointwiseAdd]
  rw [AddMonoidHom.comp_add, AddMonoidHom.comp_add]

/-- The additive homomorphism from a bivariant-class group to its open components. -/
noncomputable def components
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) {I : Type v} {J : Type w}
    (U : I → X.left.Opens) (V : J → Y.left.Opens) (a : I → J)
    (h : ∀ i, U i ≤ f.left ⁻¹ᵁ V (a i)) :
    BivariantClass delta f p →+
      (∀ i, BivariantClass delta (hom f (U i) (V (a i)) (h i)) p) :=
  { toFun := fun c i ↦ restrict delta f p (U i) (V (a i)) (h i) c
    map_zero' := funext fun i ↦ restrict_zero delta f p (U i) (V (a i)) (h i)
    map_add' := fun c d ↦ funext fun i ↦ restrict_add delta f p (U i) (V (a i)) (h i) c d }

/-- Evaluation of the component map is restriction to the selected component. -/
theorem components_apply
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) {I : Type v} {J : Type w}
    (U : I → X.left.Opens) (V : J → Y.left.Opens) (a : I → J)
    (h : ∀ i, U i ≤ f.left ⁻¹ᵁ V (a i))
    (c : BivariantClass delta f p) (i : I) :
    components delta f p U V a h c i =
      restrict delta f p (U i) (V (a i)) (h i) c := rfl

/-- Pulling back an open cover along a scheme morphism gives an open cover. -/
theorem preimage_cover {A B : Scheme.{u}} (t : A ⟶ B) {I : Type v}
    (U : I → B.Opens) (hc : iSup U = ⊤) :
    (⨆ i, t ⁻¹ᵁ U i) = ⊤ := by
  apply le_antisymm le_top
  intro x _
  have hx : t x ∈ iSup U := by rw [hc]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩

/-- Inverse images preserve pairwise disjointness of open pieces. -/
theorem preimage_disjoint {A B : Scheme.{u}} (t : A ⟶ B) {I : Type v}
    (U : I → B.Opens)
    (hd : Pairwise fun i j ↦ Disjoint (U i : Set B) (U j : Set B)) :
    Pairwise fun i j ↦ Disjoint ((t ⁻¹ᵁ U i : A.Opens) : Set A)
      ((t ⁻¹ᵁ U j : A.Opens) : Set A) := by
  intro i j hij
  exact (hd hij).preimage t

/-- The compatible opens in a test square restrict its horizontal morphism. -/
theorem testOpen_le
    {S : Scheme.{u}} {X Y X' Y' : Over S} (f : X ⟶ Y)
    (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
    (square : IsPullback i.left f'.left f.left g.left)
    (U : X.left.Opens) (V : Y.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V) :
    i.left ⁻¹ᵁ U ≤ f'.left ⁻¹ᵁ (g.left ⁻¹ᵁ V) := by
  intro x hx
  have hxV : f.left (i.left x) ∈ V := h hx
  have hw := congrArg (fun t : X'.left ⟶ Y.left ↦ t x) square.w
  change f.left (i.left x) = g.left (f'.left x) at hw
  change g.left (f'.left x) ∈ V
  exact hw ▸ hxV

/-- A cartesian test square remains cartesian on compatible source and target opens.
Only the source open is prescribed; it need not be the full inverse image of `V`. -/
theorem testOpen_isPullback
    {S : Scheme.{u}} {X Y X' Y' : Over S} (f : X ⟶ Y)
    (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ Y)
    (square : IsPullback i.left f'.left f.left g.left)
    (U : X.left.Opens) (V : Y.left.Opens) (h : U ≤ f.left ⁻¹ᵁ V) :
    IsPullback (hom i (i.left ⁻¹ᵁ U) U le_rfl).left
      (hom f' (i.left ⁻¹ᵁ U) (g.left ⁻¹ᵁ V)
        (testOpen_le f i f' g square U V h)).left
      (hom f U V h).left (hom g (g.left ⁻¹ᵁ V) V le_rfl).left := by
  exact Scheme.Hom.isPullback_resLE square le_rfl h
    (inf_eq_left.mpr (testOpen_le f i f' g square U V h)).symm

/-- The grading on the actual open subscheme is exactly the grading used by clopen descent. -/
theorem open_dimensionFunction
    {S : Scheme.{u}} (delta : S → ℤ) (X : Over S)
    [LocallyOfFiniteType X.hom] (U : X.left.Opens) :
    @Scheme.Hom.relativeDimensionFunction (over X U).left S (over X U).hom
      (locallyOfFiniteTypeOver X U) delta =
    (U.ι ≫ X.hom).relativeDimensionFunction delta := rfl

/-- Assemble the cap maps of bivariant classes on compatible disjoint clopen components. -/
noncomputable def assembleCap
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) {I : Type v} {J : Type w}
    (U : I → X.left.Opens) (V : J → Y.left.Opens) (a : I → J)
    (hU_cover : iSup U = ⊤) (hV_cover : iSup V = ⊤)
    (hU_disjoint : Pairwise (fun i j ↦ Disjoint (U i : Set X.left) (U j : Set X.left)))
    (hV_disjoint : Pairwise (fun i j ↦ Disjoint (V i : Set Y.left) (V j : Set Y.left)))
    (hU_clopen : ∀ i, IsClopen (U i : Set X.left))
    (hV_clopen : ∀ j, IsClopen (V j : Set Y.left))
    (h : ∀ i, U i ≤ f.left ⁻¹ᵁ V (a i))
    (c : ∀ i, BivariantClass delta (hom f (U i) (V (a i)) (h i)) p) :
    CapFamily delta f p :=
  fun {X' Y'} _ _ ιX f' g _ square k ↦
    let sourceOpen : I → X'.left.Opens := fun q ↦ ιX.left ⁻¹ᵁ U q
    let targetOpen : I → Y'.left.Opens := fun q ↦ g.left ⁻¹ᵁ V (a q)
    let componentCap : ∀ q, RelativeChow delta Y' k →+
        ChowGroup.Clopen.homology delta X' (sourceOpen q) (k - p) := fun q ↦
      letI : LocallyOfFiniteType (over X' (sourceOpen q)).hom :=
        locallyOfFiniteTypeOver X' (sourceOpen q)
      letI : LocallyOfFiniteType (over Y' (targetOpen q)).hom :=
        locallyOfFiniteTypeOver Y' (targetOpen q)
      letI : LocallyOfFiniteType (hom g (targetOpen q) (V (a q)) le_rfl).left := by
        change LocallyOfFiniteType (g.left.resLE (V (a q)) (targetOpen q) le_rfl)
        infer_instance
      -- Both sides use the structure map of the actual open subscheme
      -- (see `open_dimensionFunction`), so no representative or cycle transport is needed.
      ((c q).cap (hom ιX (sourceOpen q) (U q) le_rfl)
        (hom f' (sourceOpen q) (targetOpen q)
          (testOpen_le f ιX f' g square (U q) (V (a q)) (h q)))
        (hom g (targetOpen q) (V (a q)) le_rfl)
        (testOpen_isPullback f ιX f' g square (U q) (V (a q)) (h q)) k).comp
          (ChowGroup.Clopen.restrict delta Y' (targetOpen q) k)
    (ChowGroup.Clopen.assemble delta X' sourceOpen
      (fun q ↦ (hU_clopen q).isClosed.preimage ιX.left.continuous)
      (preimage_disjoint ιX.left U hU_disjoint)
      (preimage_cover ιX.left U hU_cover) (k - p)).comp
        { toFun := fun alpha q ↦ componentCap q alpha
          map_zero' := funext fun q ↦ map_zero (componentCap q)
          map_add' := fun alpha beta ↦ funext fun q ↦ map_add (componentCap q) alpha beta }

/-- Assemble compatible componentwise bivariant classes into a global bivariant class. -/
noncomputable def assemble
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) {I : Type v} {J : Type w}
    (U : I → X.left.Opens) (V : J → Y.left.Opens) (a : I → J)
    (hU_cover : iSup U = ⊤) (hV_cover : iSup V = ⊤)
    (hU_disjoint : Pairwise (fun i j ↦ Disjoint (U i : Set X.left) (U j : Set X.left)))
    (hV_disjoint : Pairwise (fun i j ↦ Disjoint (V i : Set Y.left) (V j : Set Y.left)))
    (hU_clopen : ∀ i, IsClopen (U i : Set X.left))
    (hV_clopen : ∀ j, IsClopen (V j : Set Y.left))
    (h : ∀ i, U i ≤ f.left ⁻¹ᵁ V (a i)) :
    (∀ i, BivariantClass delta (hom f (U i) (V (a i)) (h i)) p) →+
      BivariantClass delta f p :=
  { toFun := fun c ↦
      { cap := assembleCap delta f p U V a hU_cover hV_cover hU_disjoint
          hV_disjoint hU_clopen hV_clopen h c
        map_proper := sorry
        pullback_flat := sorry
        gysin_cartier := sorry }
    map_zero' := by
      apply cap_ext delta
      funext X' Y' _ _ i f' g _ square k
      change assembleCap delta f p U V a hU_cover hV_cover hU_disjoint
        hV_disjoint hU_clopen hV_clopen h
        (fun q ↦ pointwiseZero delta (hom f (U q) (V (a q)) (h q)) p)
        i f' g square k = 0
      apply AddMonoidHom.ext
      intro alpha
      dsimp only [assembleCap, pointwiseZero, AddMonoidHom.comp_apply,
        AddMonoidHom.zero_apply]
      exact map_zero _
    map_add' := by
      intro c d
      apply cap_ext delta
      funext X' Y' _ _ i f' g _ square k
      change assembleCap delta f p U V a hU_cover hV_cover hU_disjoint
          hV_disjoint hU_clopen hV_clopen h
          (fun q ↦ pointwiseAdd delta (hom f (U q) (V (a q)) (h q)) p (c q) (d q))
          i f' g square k =
        assembleCap delta f p U V a hU_cover hV_cover hU_disjoint
          hV_disjoint hU_clopen hV_clopen h c i f' g square k +
        assembleCap delta f p U V a hU_cover hV_cover hU_disjoint
          hV_disjoint hU_clopen hV_clopen h d i f' g square k
      apply AddMonoidHom.ext
      intro alpha
      dsimp only [assembleCap, pointwiseAdd, AddMonoidHom.comp_apply,
        AddMonoidHom.add_apply]
      exact map_add _ _ _ }

/-- Compatible disjoint clopen decompositions identify a bivariant class with its
component restrictions. -/
theorem components_bijective
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (p : ℤ) {I : Type v} {J : Type w}
    (U : I → X.left.Opens) (V : J → Y.left.Opens) (a : I → J)
    (hU_cover : iSup U = ⊤) (hV_cover : iSup V = ⊤)
    (hU_disjoint : Pairwise (fun i j ↦ Disjoint (U i : Set X.left) (U j : Set X.left)))
    (hV_disjoint : Pairwise (fun i j ↦ Disjoint (V i : Set Y.left) (V j : Set Y.left)))
    (hU_clopen : ∀ i, IsClopen (U i : Set X.left))
    (hV_clopen : ∀ j, IsClopen (V j : Set Y.left))
    (h : ∀ i, U i ≤ f.left ⁻¹ᵁ V (a i)) :
    Function.Bijective (components delta f p U V a h) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- Compatible restrictions of composable morphisms compose to the restriction of
their composite. -/
theorem hom_comp
    {S : Scheme.{u}} {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : X.left.Opens) (V : Y.left.Opens) (W : Z.left.Opens)
    (hf : U ≤ f.left ⁻¹ᵁ V) (hg : V ≤ g.left ⁻¹ᵁ W)
    (hfg : U ≤ (f ≫ g).left ⁻¹ᵁ W) :
    hom f U V hf ≫ hom g V W hg = hom (f ≫ g) U W hfg := by
  apply Over.OverMorphism.ext
  change f.left.resLE V U hf ≫ g.left.resLE W V hg =
    (f.left ≫ g.left).resLE W U hfg
  exact Scheme.Hom.resLE_comp_resLE f.left hf g.left hg

end AlgebraicGeometry.BivariantClass.ComponentRestriction
