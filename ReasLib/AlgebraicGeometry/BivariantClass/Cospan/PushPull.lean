module

public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import ReasLib.AlgebraicGeometry.BivariantClass.Cospan.ProperPushforward


open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Cospan

/-- The equality used to map the left pullback of a cospan into its right pullback along a
morphism over the common middle object. -/
private theorem ofOverMorphismLift_comm
    {S : Scheme.{u}} {C E X C' Z' : Over S}
    (p : C ⟶ X) (π : E ⟶ X) (j : C ⟶ E) (hj : j ≫ π = p)
    (g : Z' ⟶ X) (iC : C' ⟶ C) (qC : C' ⟶ Z')
    (squareC : IsPullback iC.left qC.left p.left g.left) :
    (iC.left ≫ j.left) ≫ π.left = qC.left ≫ g.left := by
  have h : j.left ≫ π.left = p.left := congrArg (fun f : C ⟶ X ↦ f.left) hj
  rw [Category.assoc, h]
  exact squareC.w

/-- The comparison into the right pullback respects the maps to the base scheme. -/
private theorem ofOverMorphismMap_over
    {S : Scheme.{u}} {C E X C' Z' E' : Over S}
    (p : C ⟶ X) (π : E ⟶ X) (j : C ⟶ E) (hj : j ≫ π = p)
    (g : Z' ⟶ X) (iC : C' ⟶ C) (qC : C' ⟶ Z')
    (squareC : IsPullback iC.left qC.left p.left g.left)
    (iE : E' ⟶ E) (qE : E' ⟶ Z')
    (squareE : IsPullback iE.left qE.left π.left g.left) :
    squareE.lift (iC.left ≫ j.left) qC.left
        (ofOverMorphismLift_comm p π j hj g iC qC squareC) ≫ E'.hom = C'.hom := by
  rw [← qE.w, ← Category.assoc, squareE.lift_snd, qC.w]

/-- The canonical map between the two displayed pullbacks induced by a morphism over their
common middle object. -/
private def ofOverMorphismMap
    {S : Scheme.{u}} {C E X C' Z' E' : Over S}
    (p : C ⟶ X) (π : E ⟶ X) (j : C ⟶ E) (hj : j ≫ π = p)
    (g : Z' ⟶ X) (iC : C' ⟶ C) (qC : C' ⟶ Z')
    (squareC : IsPullback iC.left qC.left p.left g.left)
    (iE : E' ⟶ E) (qE : E' ⟶ Z')
    (squareE : IsPullback iE.left qE.left π.left g.left) : C' ⟶ E' :=
  Over.homMk
    (squareE.lift (iC.left ≫ j.left) qC.left
      (ofOverMorphismLift_comm p π j hj g iC qC squareC))
    (ofOverMorphismMap_over p π j hj g iC qC squareC iE qE squareE)

/-- The canonical comparison map forms the cartesian square required to evaluate a
bivariant class along the over-morphism. -/
private theorem ofOverMorphismMap_isPullback
    {S : Scheme.{u}} {C E X C' Z' E' : Over S}
    (p : C ⟶ X) (π : E ⟶ X) (j : C ⟶ E) (hj : j ≫ π = p)
    (g : Z' ⟶ X) (iC : C' ⟶ C) (qC : C' ⟶ Z')
    (squareC : IsPullback iC.left qC.left p.left g.left)
    (iE : E' ⟶ E) (qE : E' ⟶ Z')
    (squareE : IsPullback iE.left qE.left π.left g.left) :
    IsPullback iC.left
      (ofOverMorphismMap p π j hj g iC qC squareC iE qE squareE).left
      j.left iE.left := by
  have h : j.left ≫ π.left = p.left := congrArg (fun f : C ⟶ X ↦ f.left) hj
  have w : iC.left ≫ j.left =
      (ofOverMorphismMap p π j hj g iC qC squareC iE qE squareE).left ≫ iE.left :=
    (squareE.lift_fst _ _ _).symm
  apply IsPullback.of_bot _ w squareE
  simpa only [ofOverMorphismMap, Over.homMk_left, IsPullback.lift_snd, h] using squareC

/-- A further base change gives a cartesian square of the comparison maps. -/
private theorem ofOverMorphismMap_innerSquare
    {S : Scheme.{u}} {C E X C' Z' E' C'' Z'' E'' : Over S}
    (p : C ⟶ X) (π : E ⟶ X) (j : C ⟶ E) (hj : j ≫ π = p)
    (g : Z' ⟶ X) (iC : C' ⟶ C) (qC : C' ⟶ Z')
    (squareC : IsPullback iC.left qC.left p.left g.left)
    (iE : E' ⟶ E) (qE : E' ⟶ Z')
    (squareE : IsPullback iE.left qE.left π.left g.left)
    (h : Z'' ⟶ Z') (jC : C'' ⟶ C') (qC' : C'' ⟶ Z'')
    (innerC : IsPullback jC.left qC'.left qC.left h.left)
    (jE : E'' ⟶ E') (qE' : E'' ⟶ Z'')
    (innerE : IsPullback jE.left qE'.left qE.left h.left) :
    IsPullback jC.left
      (ofOverMorphismMap p π j hj (h ≫ g) (jC ≫ iC) qC'
        (innerC.paste_horiz squareC) (jE ≫ iE) qE' (innerE.paste_horiz squareE)).left
      (ofOverMorphismMap p π j hj g iC qC squareC iE qE squareE).left jE.left := by
  have w : jC.left ≫ (ofOverMorphismMap p π j hj g iC qC squareC iE qE squareE).left =
      (ofOverMorphismMap p π j hj (h ≫ g) (jC ≫ iC) qC'
        (innerC.paste_horiz squareC) (jE ≫ iE) qE'
        (innerE.paste_horiz squareE)).left ≫ jE.left := by
    apply squareE.hom_ext
    · simp [ofOverMorphismMap, Category.assoc]
    · simp only [ofOverMorphismMap, Over.homMk_left, Category.assoc,
        IsPullback.lift_snd]
      rw [innerE.w, ← Category.assoc, IsPullback.lift_snd]
      exact innerC.w
  apply IsPullback.of_bot _ w innerE
  simpa only [ofOverMorphismMap, Over.homMk_left, IsPullback.lift_snd] using innerC

/-- The cospan cap family obtained from a bivariant class along a morphism over the middle
object. -/
public def ofOverMorphismCap
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] (p : C ⟶ X) (π : E ⟶ X)
    (j : C ⟶ E) (hj : j ≫ π = p) (q : ℤ) (c : BivariantClass δ j q) :
    CapFamily δ p π q :=
  fun {_ _ _} _ _ _ g _ iC qC squareC iE _ qE squareE k ↦
    c.cap iC (ofOverMorphismMap p π j hj g iC qC squareC iE qE squareE) iE
      (ofOverMorphismMap_isPullback p π j hj g iC qC squareC iE qE squareE) k

/-- The over-morphism cap family is compatible with proper pushforward. -/
public theorem ofOverMorphismCap_mapProper
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] (p : C ⟶ X) (π : E ⟶ X)
    (j : C ⟶ E) (hj : j ≫ π = p) (q : ℤ) (c : BivariantClass δ j q) :
    CompatibleWithProperPushforward δ (ofOverMorphismCap δ p π j hj q c) := by
  intro Z' C' E' Z'' C'' E'' _ _ _ _ _ _ g _ iC qC squareC iE _ qE squareE
    h jC qC' innerC jE qE' innerE _ _ _ k alpha
  exact c.map_proper iC
    (ofOverMorphismMap p π j hj g iC qC squareC iE qE squareE) iE
    (ofOverMorphismMap_isPullback p π j hj g iC qC squareC iE qE squareE) jC
    (ofOverMorphismMap p π j hj (h ≫ g) (jC ≫ iC) qC'
      (innerC.paste_horiz squareC) (jE ≫ iE) qE' (innerE.paste_horiz squareE)) jE
    (ofOverMorphismMap_innerSquare p π j hj g iC qC squareC iE qE squareE
      h jC qC' innerC jE qE' innerE) k alpha

/-- The over-morphism cap family is compatible with flat pullback. -/
public theorem ofOverMorphismCap_pullbackFlat
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] (p : C ⟶ X) (π : E ⟶ X)
    (j : C ⟶ E) (hj : j ≫ π = p) (q : ℤ) (c : BivariantClass δ j q) :
    CompatibleWithFlatPullback δ (ofOverMorphismCap δ p π j hj q c) := by
  intro Z' C' E' Z'' C'' E'' _ _ _ _ _ _ g _ iC qC squareC iE _ qE squareE
    h jC qC' innerC jE qE' innerE d _ _ _ _ _ _ k alpha
  exact c.pullback_flat iC
    (ofOverMorphismMap p π j hj g iC qC squareC iE qE squareE) iE
    (ofOverMorphismMap_isPullback p π j hj g iC qC squareC iE qE squareE) jC
    (ofOverMorphismMap p π j hj (h ≫ g) (jC ≫ iC) qC'
      (innerC.paste_horiz squareC) (jE ≫ iE) qE' (innerE.paste_horiz squareE)) jE
    (ofOverMorphismMap_innerSquare p π j hj g iC qC squareC iE qE squareE
      h jC qC' innerC jE qE' innerE) d k alpha

/-- The over-morphism cap family is compatible with effective-Cartier Gysin pullback. -/
public theorem ofOverMorphismCap_gysinCartier
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] (p : C ⟶ X) (π : E ⟶ X)
    (j : C ⟶ E) (hj : j ≫ π = p) (q : ℤ) (c : BivariantClass δ j q) :
    CompatibleWithCartierGysin δ (ofOverMorphismCap δ p π j hj q c) := sorry

/-- Regard a bivariant class along `j : C ⟶ E` as a cospan class on `C ⟶ X ⟵ E`
when `j` is a morphism over `X`. -/
@[expose]
public def ofOverMorphism
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] (p : C ⟶ X) (π : E ⟶ X)
    (j : C ⟶ E) (hj : j ≫ π = p) (q : ℤ) (c : BivariantClass δ j q) :
    Cospan δ p π q where
  cap := ofOverMorphismCap δ p π j hj q c
  map_proper := ofOverMorphismCap_mapProper δ p π j hj q c
  pullback_flat := ofOverMorphismCap_pullbackFlat δ p π j hj q c
  gysin_cartier := ofOverMorphismCap_gysinCartier δ p π j hj q c

/-- Evaluation of `ofOverMorphism` is evaluation of the original class on the canonical
comparison of displayed pullbacks. -/
public theorem ofOverMorphism_cap
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X Z' C' E' : Over S}
    [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Z'.hom]
    [LocallyOfFiniteType C'.hom] [LocallyOfFiniteType E'.hom]
    (p : C ⟶ X) (π : E ⟶ X) (j : C ⟶ E) (hj : j ≫ π = p)
    (q : ℤ) (c : BivariantClass δ j q) (g : Z' ⟶ X)
    [LocallyOfFiniteType g.left] (iC : C' ⟶ C) (qC : C' ⟶ Z')
    (squareC : IsPullback iC.left qC.left p.left g.left)
    (iE : E' ⟶ E) [LocallyOfFiniteType iE.left] (qE : E' ⟶ Z')
    (squareE : IsPullback iE.left qE.left π.left g.left) (k : ℤ) :
    (ofOverMorphism δ p π j hj q c).cap g iC qC squareC iE qE squareE k =
      ofOverMorphismCap δ p π j hj q c g iC qC squareC iE qE squareE k := by
  rfl

/-- Integer scaling of the cap family of a cospan bivariant class. -/
@[expose]
public def scaleCap
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] {p : C ⟶ X} {π : E ⟶ X} {q : ℤ}
    (n : ℤ) (c : Cospan δ p π q) : CapFamily δ p π q :=
  fun {_ _ _} _ _ _ g _ iC qC squareC iE _ qE squareE k ↦
    n • c.cap g iC qC squareC iE qE squareE k

/-- Integer scaling preserves proper-pushforward compatibility. -/
public theorem scaleCap_mapProper
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] {p : C ⟶ X} {π : E ⟶ X} {q : ℤ}
    (n : ℤ) (c : Cospan δ p π q) :
    CompatibleWithProperPushforward δ (scaleCap δ n c) := by
  intro Z' C' E' Z'' C'' E'' _ _ _ _ _ _ g _ iC qC squareC iE _ qE squareE
    h jC qC' innerC jE qE' innerE _ _ _ k alpha
  simpa only [scaleCap, AddMonoidHom.smul_apply, map_zsmul] using
    c.map_proper g iC qC squareC iE qE squareE h jC qC' innerC jE qE' innerE k (n • alpha)

/-- Integer scaling preserves flat-pullback compatibility. -/
public theorem scaleCap_pullbackFlat
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] {p : C ⟶ X} {π : E ⟶ X} {q : ℤ}
    (n : ℤ) (c : Cospan δ p π q) :
    CompatibleWithFlatPullback δ (scaleCap δ n c) := by
  intro Z' C' E' Z'' C'' E'' _ _ _ _ _ _ g _ iC qC squareC iE _ qE squareE
    h jC qC' innerC jE qE' innerE d _ _ _ _ _ _ k alpha
  simpa only [scaleCap, AddMonoidHom.smul_apply, map_zsmul] using
    c.pullback_flat g iC qC squareC iE qE squareE h jC qC' innerC jE qE' innerE d k (n • alpha)

/-- Integer scaling preserves effective-Cartier Gysin compatibility. -/
public theorem scaleCap_gysinCartier
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] {p : C ⟶ X} {π : E ⟶ X} {q : ℤ}
    (n : ℤ) (c : Cospan δ p π q) :
    CompatibleWithCartierGysin δ (scaleCap δ n c) := by
  intro Z' C' E' _ _ _ g _ iC qC squareC iE _ qE squareE ℒZ _ sZ
  dsimp only
  intro _ _ qC' innerC qE' innerE k alpha
  simpa only [scaleCap, AddMonoidHom.smul_apply, map_zsmul] using
    c.gysin_cartier g iC qC squareC iE qE squareE ℒZ sZ
      qC' innerC qE' innerE k (n • alpha)

/-- Integer scaling of a cospan bivariant class. -/
@[expose]
public def scale
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] {p : C ⟶ X} {π : E ⟶ X} {q : ℤ}
    (n : ℤ) (c : Cospan δ p π q) : Cospan δ p π q where
  cap := scaleCap δ n c
  map_proper := scaleCap_mapProper δ n c
  pullback_flat := scaleCap_pullbackFlat δ n c
  gysin_cartier := scaleCap_gysinCartier δ n c

/-- Evaluation of a scaled cospan class is pointwise integer scaling. -/
public theorem scale_cap
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X Z' C' E' : Over S}
    [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Z'.hom]
    [LocallyOfFiniteType C'.hom] [LocallyOfFiniteType E'.hom]
    {p : C ⟶ X} {π : E ⟶ X} {q : ℤ} (n : ℤ) (c : Cospan δ p π q)
    (g : Z' ⟶ X) [LocallyOfFiniteType g.left]
    (iC : C' ⟶ C) (qC : C' ⟶ Z')
    (squareC : IsPullback iC.left qC.left p.left g.left)
    (iE : E' ⟶ E) [LocallyOfFiniteType iE.left] (qE : E' ⟶ Z')
    (squareE : IsPullback iE.left qE.left π.left g.left) (k : ℤ) :
    (scale δ n c).cap g iC qC squareC iE qE squareE k =
      n • c.cap g iC qC squareC iE qE squareE k := by
  rfl

/-- The cap family obtained by applying a degree-`r` class on the right, pushing forward
along the proper right leg, and pulling back along the flat relative-dimension-`r` left leg. -/
@[expose]
public noncomputable def pushPullCap
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] (p : C ⟶ X) (π : E ⟶ X) (r : ℕ)
    [Flat p.left] [Scheme.Hom.RelativeDimension p.left r] [IsProper π.left]
    (c : BivariantClass δ (𝟙 E) (r : ℤ)) : CapFamily δ p π 0 :=
  fun {_ C' E'} _ _ _ _ _ _ qC squareC iE _ qE squareE k ↦
    (RelativeChow.castDegree δ ((sub_add_cancel k (r : ℤ)).trans (sub_zero k).symm)).comp
      ((@ChowGroup.flatPullback S _ δ _ C' _ _ _ qC r
          (MorphismProperty.IsStableUnderBaseChange.of_isPullback squareC inferInstance)
          ((Scheme.Hom.instRelativeDimensionIsStableUnderBaseChange r).of_isPullback
            squareC inferInstance) (k - (r : ℤ))).comp
        ((@ChowGroup.map S _ δ _ E' _ _ _ qE
            (MorphismProperty.IsStableUnderBaseChange.of_isPullback squareE inferInstance)
            (k - (r : ℤ))).comp
          (c.cap iE (𝟙 E') iE IsPullback.of_id_snd k)))

/-- Chow flat pullback composes, with the grading equality retained as `HEq`. -/
private theorem pushPull_flat_comp_heq
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom]
    (f : X ⟶ Y) (g : Y ⟶ Z) (r s : ℕ) [Flat f.left] [Flat g.left]
    [Scheme.Hom.RelativeDimension f.left r] [Scheme.Hom.RelativeDimension g.left s]
    (k : ℤ) (a : RelativeChow δ Z k) :
    HEq (ChowGroup.flatPullback δ X Y f r (k + (s : ℤ))
      (ChowGroup.flatPullback δ Y Z g s k a))
      (ChowGroup.flatPullback δ X Z (f ≫ g) (r + s) k a) := by
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  refine Quotient.inductionOn' a ?_
  intro a
  have cycles := DFunLike.congr_fun (CycleGroup.flatPullback_comp δ X Y Z f g r s k) a
  have transport {m n : ℤ} (e : m = n)
      (b : CycleGroup X.left (X.hom.relativeDimensionFunction δ) m) :
      HEq (CycleGroup.reindex (X.hom.relativeDimensionFunction δ) e b) b := by
    cases e
    rfl
  have cyclesHEq := (transport (CycleGroup.flatPullback_comp_degree k r s) _).symm.trans
    (heq_of_eq cycles)
  have quotientHEq {m n : ℤ} (e : m = n)
      {b : CycleGroup X.left (X.hom.relativeDimensionFunction δ) m}
      {b' : CycleGroup X.left (X.hom.relativeDimensionFunction δ) n}
      (h : HEq b b') : HEq
        (chowClass (X.hom.relativeDimensionFunction δ) m b)
        (chowClass (X.hom.relativeDimensionFunction δ) n b') := by
    cases e
    cases h
    rfl
  exact quotientHEq (CycleGroup.flatPullback_comp_degree k r s) cyclesHEq

/-- Cycle-level proper–flat base change descends to the relative Chow groups. -/
private theorem pushPull_flat_map
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y X' Y' : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (square : IsPullback g'.left f'.left f.left g.left) (r : ℕ)
    [IsProper f.left] [IsProper f'.left] [Flat g.left] [Flat g'.left]
    [Scheme.Hom.RelativeDimension g.left r] [Scheme.Hom.RelativeDimension g'.left r]
    (k : ℤ) (a : RelativeChow δ X k) :
    ChowGroup.flatPullback δ Y' Y g r k (ChowGroup.map δ X Y f k a) =
      ChowGroup.map δ X' Y' f' (k + (r : ℤ))
        (ChowGroup.flatPullback δ X' X g' r k a) := by
  letI : IsLocallyNoetherian Y'.left := LocallyOfFiniteType.isLocallyNoetherian Y'.hom
  refine Quotient.inductionOn' a ?_
  intro a
  change chowClass _ _ (CycleGroup.flatPullback δ Y' Y g r _
      (CycleGroup.mapHom f.left _ _ _ a)) =
    chowClass _ _ (CycleGroup.mapHom f'.left _ _ _
      (CycleGroup.flatPullback δ X' X g' r _ a))
  exact congrArg (chowClass (Y'.hom.relativeDimensionFunction δ) _)
    (CycleGroup.flatPullback_map_of_isPullback δ X Y X' Y' g' f' f g square r k a)


/-- The push-pull cap family is compatible with proper pushforward. -/
public theorem pushPullCap_mapProper
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] (p : C ⟶ X) (π : E ⟶ X) (r : ℕ)
    [Flat p.left] [Scheme.Hom.RelativeDimension p.left r] [IsProper π.left]
    (c : BivariantClass δ (𝟙 E) (r : ℤ)) :
    CompatibleWithProperPushforward δ (pushPullCap δ p π r c) := by
  intro Z' C' E' Z'' C'' E'' _ _ _ _ _ _ g _ iC qC squareC iE _ qE squareE
    h jC qC' innerC jE qE' innerE _ _ _ k alpha
  letI : Flat qC.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback squareC inferInstance
  letI : Scheme.Hom.RelativeDimension qC.left r :=
    (Scheme.Hom.instRelativeDimensionIsStableUnderBaseChange r).of_isPullback
      squareC inferInstance
  letI : Flat qC'.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (innerC.paste_horiz squareC) inferInstance
  letI : Scheme.Hom.RelativeDimension qC'.left r :=
    (Scheme.Hom.instRelativeDimensionIsStableUnderBaseChange r).of_isPullback
      (innerC.paste_horiz squareC) inferInstance
  letI : IsProper qE.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback squareE inferInstance
  letI : IsProper qE'.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (innerE.paste_horiz squareE) inferInstance
  have comm : jE ≫ qE = qE' ≫ h := by
    apply Over.OverMorphism.ext
    exact innerE.w
  have caps := c.map_proper iE (𝟙 E') iE IsPullback.of_id_snd
    jE (𝟙 E'') jE IsPullback.of_id_snd k alpha
  have maps (a : RelativeChow δ E'' (k - (r : ℤ))) :
      ChowGroup.map δ E' Z' qE (k - (r : ℤ))
          (ChowGroup.map δ E'' E' jE (k - (r : ℤ)) a) =
        ChowGroup.map δ Z'' Z' h (k - (r : ℤ))
          (ChowGroup.map δ E'' Z'' qE' (k - (r : ℤ)) a) := by
    change ((ChowGroup.map δ E' Z' qE (k - (r : ℤ))).comp
        (ChowGroup.map δ E'' E' jE (k - (r : ℤ)))) a =
      ((ChowGroup.map δ Z'' Z' h (k - (r : ℤ))).comp
        (ChowGroup.map δ E'' Z'' qE' (k - (r : ℤ)))) a
    rw [ChowGroup.map_comp, ChowGroup.map_comp]
    simp only [comm]
  have baseChange (a : RelativeChow δ Z'' (k - (r : ℤ))) :
      ChowGroup.flatPullback δ C' Z' qC r (k - (r : ℤ))
          (ChowGroup.map δ Z'' Z' h (k - (r : ℤ)) a) =
        ChowGroup.map δ C'' C' jC (k - (r : ℤ) + (r : ℤ))
          (ChowGroup.flatPullback δ C'' Z'' qC' r (k - (r : ℤ)) a) := by
    exact pushPull_flat_map δ qC' jC h qC innerC.flip r (k - (r : ℤ)) a
  have result :
      ChowGroup.flatPullback δ C' Z' qC r (k - (r : ℤ))
          (ChowGroup.map δ E' Z' qE (k - (r : ℤ))
            (c.cap iE (𝟙 E') iE IsPullback.of_id_snd k
              (ChowGroup.map δ E'' E' jE k alpha))) =
        ChowGroup.map δ C'' C' jC (k - (r : ℤ) + (r : ℤ))
          (ChowGroup.flatPullback δ C'' Z'' qC' r (k - (r : ℤ))
            (ChowGroup.map δ E'' Z'' qE' (k - (r : ℤ))
              (c.cap (jE ≫ iE) (𝟙 E'') (jE ≫ iE) IsPullback.of_id_snd k alpha))) := by
    rw [caps, maps, baseChange]
  have transport {m n : ℤ} (e : m = n)
      (a : RelativeChow δ C' m) (b : RelativeChow δ C'' m)
      (hab : a = ChowGroup.map δ C'' C' jC m b) :
      RelativeChow.castDegree δ e a =
        ChowGroup.map δ C'' C' jC n (RelativeChow.castDegree δ e b) := by
    cases e
    exact hab
  exact transport ((sub_add_cancel k (r : ℤ)).trans (sub_zero k).symm) _ _ result

/-- The push-pull cap family is compatible with flat pullback. -/
public theorem pushPullCap_pullbackFlat
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] (p : C ⟶ X) (π : E ⟶ X) (r : ℕ)
    [Flat p.left] [Scheme.Hom.RelativeDimension p.left r] [IsProper π.left]
    (c : BivariantClass δ (𝟙 E) (r : ℤ)) :
    CompatibleWithFlatPullback δ (pushPullCap δ p π r c) := by
  intro Z' C' E' Z'' C'' E'' _ _ _ _ _ _ g _ iC qC squareC iE _ qE squareE
    h jC qC' innerC jE qE' innerE d _ _ _ _ _ _ k alpha
  letI : Flat qC.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback squareC inferInstance
  letI : Scheme.Hom.RelativeDimension qC.left r :=
    (Scheme.Hom.instRelativeDimensionIsStableUnderBaseChange r).of_isPullback
      squareC inferInstance
  letI : Flat qC'.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (innerC.paste_horiz squareC) inferInstance
  letI : Scheme.Hom.RelativeDimension qC'.left r :=
    (Scheme.Hom.instRelativeDimensionIsStableUnderBaseChange r).of_isPullback
      (innerC.paste_horiz squareC) inferInstance
  letI : IsProper qE.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback squareE inferInstance
  letI : IsProper qE'.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (innerE.paste_horiz squareE) inferInstance
  have caps := c.pullback_flat iE (𝟙 E') iE IsPullback.of_id_snd
    jE (𝟙 E'') jE IsPullback.of_id_snd d k alpha
  have capTransport {m n : ℤ} (e : m = n)
      {a : RelativeChow δ E'' m} {b : RelativeChow δ E'' n} (he : HEq a b) :
      HEq (ChowGroup.flatPullback δ C'' Z'' qC' r m
        (ChowGroup.map δ E'' Z'' qE' m a))
        (ChowGroup.flatPullback δ C'' Z'' qC' r n
          (ChowGroup.map δ E'' Z'' qE' n b)) := by
    cases e
    cases he
    rfl
  have baseChange := pushPull_flat_map δ jE qE' qE h innerE d
    (k - (r : ℤ)) (c.cap iE (𝟙 E') iE IsPullback.of_id_snd k alpha)
  have comm : qC' ≫ h = jC ≫ qC := by
    apply Over.OverMorphism.ext
    exact innerC.w.symm
  have flatComm (a : RelativeChow δ Z' (k - (r : ℤ))) :
      HEq (ChowGroup.flatPullback δ C'' Z'' qC' r (k - (r : ℤ) + (d : ℤ))
        (ChowGroup.flatPullback δ Z'' Z' h d (k - (r : ℤ)) a))
        (ChowGroup.flatPullback δ C'' C' jC d (k - (r : ℤ) + (r : ℤ))
          (ChowGroup.flatPullback δ C' Z' qC r (k - (r : ℤ)) a)) := by
    have first := pushPull_flat_comp_heq δ qC' h r d (k - (r : ℤ)) a
    have second := pushPull_flat_comp_heq δ jC qC d r (k - (r : ℤ)) a
    have middle : HEq
        (ChowGroup.flatPullback δ C'' Z' (qC' ≫ h) (r + d) (k - (r : ℤ)) a)
        (ChowGroup.flatPullback δ C'' Z' (jC ≫ qC) (d + r) (k - (r : ℤ)) a) := by
      have transport {f₁ f₂ : C'' ⟶ Z'} {r₁ r₂ : ℕ}
          [Flat f₁.left] [Flat f₂.left]
          [Scheme.Hom.RelativeDimension f₁.left r₁]
          [Scheme.Hom.RelativeDimension f₂.left r₂]
          (hf : f₁ = f₂) (hr : r₁ = r₂) :
          HEq (ChowGroup.flatPullback δ C'' Z' f₁ r₁ (k - (r : ℤ)) a)
            (ChowGroup.flatPullback δ C'' Z' f₂ r₂ (k - (r : ℤ)) a) := by
        cases hf
        cases hr
        rfl
      exact transport comm (Nat.add_comm r d)
    exact first.trans (middle.trans second.symm)
  have raw := (capTransport (by omega) caps).trans
    ((heq_of_eq (congrArg (ChowGroup.flatPullback δ C'' Z'' qC' r
      (k - (r : ℤ) + (d : ℤ))) baseChange.symm)).trans (flatComm _))
  have castHEq {m n : ℤ} (e : m = n) (a : RelativeChow δ C'' m) :
      HEq (RelativeChow.castDegree δ e a) a := by
    cases e
    rfl
  have flatCastHEq {m n : ℤ} (e : m = n) (a : RelativeChow δ C' m) :
      HEq (ChowGroup.flatPullback δ C'' C' jC d n (RelativeChow.castDegree δ e a))
        (ChowGroup.flatPullback δ C'' C' jC d m a) := by
    cases e
    rfl
  exact (castHEq ((sub_add_cancel (k + (d : ℤ)) (r : ℤ)).trans
    (sub_zero (k + (d : ℤ))).symm) _).trans
      (raw.trans (flatCastHEq
        ((sub_add_cancel k (r : ℤ)).trans (sub_zero k).symm) _).symm)

/-- The push-pull cap family is compatible with effective-Cartier Gysin pullback. -/
public theorem pushPullCap_gysinCartier
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] (p : C ⟶ X) (π : E ⟶ X) (r : ℕ)
    [Flat p.left] [Scheme.Hom.RelativeDimension p.left r] [IsProper π.left]
    (c : BivariantClass δ (𝟙 E) (r : ℤ)) :
    CompatibleWithCartierGysin δ (pushPullCap δ p π r c) := sorry

/-- The degree-zero cospan class `p^* ∘ π_* ∘ c` for a degree-`r` class `c`, a proper
right leg `π`, and a flat relative-dimension-`r` left leg `p`. -/
@[expose]
public noncomputable def pushPull
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] (p : C ⟶ X) (π : E ⟶ X) (r : ℕ)
    [Flat p.left] [Scheme.Hom.RelativeDimension p.left r] [IsProper π.left]
    (c : BivariantClass δ (𝟙 E) (r : ℤ)) : Cospan δ p π 0 where
  cap := pushPullCap δ p π r c
  map_proper := pushPullCap_mapProper δ p π r c
  pullback_flat := pushPullCap_pullbackFlat δ p π r c
  gysin_cartier := pushPullCap_gysinCartier δ p π r c

/-- Evaluation of `pushPull` is its explicit Chern-cap, proper-pushforward, flat-pullback
cap family. -/
public theorem pushPull_cap
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {C E X : Over S} [LocallyOfFiniteType C.hom] [LocallyOfFiniteType E.hom]
    [LocallyOfFiniteType X.hom] (p : C ⟶ X) (π : E ⟶ X) (r : ℕ)
    [Flat p.left] [Scheme.Hom.RelativeDimension p.left r] [IsProper π.left]
    (c : BivariantClass δ (𝟙 E) (r : ℤ)) :
    ((pushPull δ p π r c).cap : CapFamily δ p π 0) =
      (pushPullCap δ p π r c : CapFamily δ p π 0) := by
  rfl

end AlgebraicGeometry.BivariantClass.Cospan
