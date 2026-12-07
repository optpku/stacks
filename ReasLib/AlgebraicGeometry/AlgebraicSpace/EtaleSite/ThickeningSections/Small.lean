module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Small relative sections on scheme tests

The closed fibre is the closed subscheme cut out by the intersection of the
kernels of all its scheme-valued points. This fixes the scheme itself without
selecting a representability witness. `fiberToClosed_isIso` concerns the
specified comparison to that subscheme; only its unique inverse is used.
The construction requires a closed immersion, hence applies to every thickening.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ThickeningSections.Small

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Monicity follows directly from the defining representable closed-immersion
property; it does not use the general immersion monomorphism instance. -/
theorem closedImmersion_mono (i : X ⟶ Y) [IsClosedImmersion i] : Mono i := by
  have hP : MorphismProperty.over (@AlgebraicGeometry.IsClosedImmersion) ≤
      MorphismProperty.monomorphisms (Over S) := by
    intro A B f hf
    letI : AlgebraicGeometry.IsClosedImmersion f.left := hf
    exact Over.mono_of_mono_left f
  haveI : Mono (C := (Over S)ᵒᵖ ⥤ Type u)
      (i : X.functorOfPoints ⟶ Y.functorOfPoints) :=
    MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
      (MorphismProperty.relative_monotone hP _ (IsClosedImmersion.presheaf (f := i)))
  exact ⟨fun {Z} a b h ↦
    (cancel_mono (C := (Over S)ᵒᵖ ⥤ Type u)
      (i : X.functorOfPoints ⟶ Y.functorOfPoints)).mp h⟩

/-- Scheme tests over an algebraic space; arrows retain their scheme maps. -/
abbrev Test (Y : AlgebraicSpace S) := CostructuredArrow yoneda Y.functorOfPoints

/-- Regard a scheme test as an algebraic space over `Y`. -/
def testToOver (Y : AlgebraicSpace S) : Test Y ⥤ Over Y where
  obj T := Over.mk (Y := ofOver T.left) T.hom
  map f := Over.homMk (yoneda.map f.left) f.w

/-- The actual algebraic-space fibre product on a scheme test. -/
abbrev fiber (i : X ⟶ Y) (T : Test Y) : AlgebraicSpace S :=
  ((Over.pullback i).obj ((testToOver Y).obj T)).left

/-- The first projection on a scheme-valued point of the fibre. -/
abbrev pointMap (i : X ⟶ Y) (T : Test Y) {W : Over S}
    (z : (fiber i T).functorOfPoints.obj (op W)) : W ⟶ T.left :=
  (pullback.fst ((testToOver Y).obj T).hom i).app (op W) z

/-- All kernels of scheme maps arising from actual points of the fibre.
The set lives in the small type of quasi-coherent ideals on the test scheme. -/
def fiberIdeal (i : X ⟶ Y) (T : Test Y) : T.left.left.IdealSheafData :=
  sInf {I | ∃ (W : Over S) (z : (fiber i T).functorOfPoints.obj (op W)),
    I = (pointMap i T z).left.ker}

/-- The fixed closed fibre scheme over the original base. -/
def closedFiber (i : X ⟶ Y) (T : Test Y) : Over S :=
  Over.mk ((fiberIdeal i T).subschemeι ≫ T.left.hom)

/-- Its closed immersion into the test scheme. -/
def closedFiberι (i : X ⟶ Y) (T : Test Y) : closedFiber i T ⟶ T.left :=
  Over.homMk (fiberIdeal i T).subschemeι rfl

/-- Each actual fibre point factors through the explicitly defined closed subscheme. -/
def liftPoint (i : X ⟶ Y) (T : Test Y) {W : Over S}
    (z : (fiber i T).functorOfPoints.obj (op W)) : W ⟶ closedFiber i T :=
  Over.homMk
    ((pointMap i T z).left.toImage ≫ Scheme.IdealSheafData.inclusion
      (I := fiberIdeal i T) (J := (pointMap i T z).left.ker)
      (sInf_le ⟨W, z, rfl⟩)) (by
        change ((pointMap i T z).left.toImage ≫ _) ≫
          ((fiberIdeal i T).subschemeι ≫ T.left.hom) = W.hom
        simp only [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι_assoc,
          Scheme.Hom.toImage_imageι_assoc]
        exact (pointMap i T z).w)

@[simp]
theorem liftPoint_ι (i : X ⟶ Y) (T : Test Y) {W : Over S}
    (z : (fiber i T).functorOfPoints.obj (op W)) :
    liftPoint i T z ≫ closedFiberι i T = pointMap i T z := by
  apply Over.OverMorphism.ext
  simp [liftPoint, closedFiberι, Category.assoc]

/-- The canonical comparison from the fibre presheaf to its closed subscheme. -/
def fiberToClosed (i : X ⟶ Y) (T : Test Y) :
    (fiber i T).functorOfPoints ⟶ yoneda.obj (closedFiber i T) where
  app W := TypeCat.ofHom (liftPoint i T)
  naturality {W W'} f := by
    ext z
    letI : Mono (closedFiberι i T) := by
      dsimp [closedFiberι]
      infer_instance
    apply (cancel_mono (closedFiberι i T)).mp
    change liftPoint i T ((fiber i T).functorOfPoints.map f z) ≫ closedFiberι i T =
      (f.unop ≫ liftPoint i T z) ≫ closedFiberι i T
    rw [Category.assoc, liftPoint_ι, liftPoint_ι]
    exact (pullback.fst ((testToOver Y).obj T).hom i).naturality_apply f z

/-- On any representing pullback, the explicit intersection ideal is the
kernel of its scheme projection. The representing object is used only in this
proposition; it is never selected to define the closed fibre. -/
theorem fiberIdeal_eq_ker_of_isPullback (i : X ⟶ Y) (T : Test Y) (V : Over S) (q : V ⟶ T.left)
    (a : ofOver V ⟶ X)
    (sq : IsPullback (C := ((Over S)ᵒᵖ ⥤ Type u)) (a : yoneda.obj V ⟶ X.functorOfPoints) (yoneda.map q) (i : X.functorOfPoints ⟶ Y.functorOfPoints) T.hom) :
    fiberIdeal i T = q.left.ker := by
  let j : ofOver V ⟶ fiber i T := pullback.lift (yoneda.map q) a sq.w.symm
  let z := yonedaEquiv (j : yoneda.obj V ⟶ (fiber i T).functorOfPoints)
  have hz : pointMap i T z = q := by
    change (j ≫ pullback.fst ((testToOver Y).obj T).hom i).app (op V) (𝟙 V) = q
    dsimp only [j]
    rw [pullback.lift_fst]
    rfl
  apply le_antisymm
  · apply sInf_le
    exact ⟨V, z, congrArg (fun w : V ⟶ T.left => w.left.ker) hz.symm⟩
  · apply le_sInf
    rintro I ⟨W, x, rfl⟩
    let k : ofOver W ⟶ fiber i T := yonedaEquiv.symm x
    have hk : k ≫ pullback.snd ((testToOver Y).obj T).hom i ≫ i =
        k ≫ pullback.fst ((testToOver Y).obj T).hom i ≫ ((testToOver Y).obj T).hom :=
      congrArg (fun v : fiber i T ⟶ Y => k ≫ v)
        (pullback.condition (f := ((testToOver Y).obj T).hom) (g := i)).symm
    let l := sq.lift
      (k ≫ pullback.snd ((testToOver Y).obj T).hom i)
      (k ≫ pullback.fst ((testToOver Y).obj T).hom i) hk
    let b : W ⟶ V := yonedaEquiv l
    have hb : b ≫ q = pointMap i T x := by
      have h := congrArg (fun n => n.app (op W) (𝟙 W))
        (sq.lift_snd
          (k ≫ pullback.snd ((testToOver Y).obj T).hom i)
          (k ≫ pullback.fst ((testToOver Y).obj T).hom i)
          hk)
      change b ≫ q = pointMap i T (yonedaEquiv k) at h
      simpa only [k, Equiv.apply_symm_apply] using h
    rw [← hb]
    exact b.left.le_ker_comp q.left

/-- A closed immersion's fibre is exactly the closed subscheme defined by all
its point kernels. This is a property of the specified map, not an existential
choice of a scheme or an arbitrary isomorphism. -/
theorem fiberToClosed_isIso (i : X ⟶ Y) [IsClosedImmersion i] (T : Test Y) :
    IsIso (fiberToClosed i T) := by
  letI : Mono i := closedImmersion_mono i
  have hi := AlgebraicGeometry.AlgebraicSpace.IsClosedImmersion.presheaf (f := i)
  obtain ⟨V, q, a, sq⟩ := hi.1 T.hom
  haveI : AlgebraicGeometry.IsClosedImmersion q.left := hi.2 T.hom a q sq
  have hI := fiberIdeal_eq_ker_of_isPullback i T V q a sq
  rw [NatTrans.isIso_iff_isIso_app]
  intro W
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro z z' h
    apply (yonedaEquiv (X := W.unop) (F := (fiber i T).functorOfPoints)).symm.injective
    have ee : (yonedaEquiv.symm z : ofOver W.unop ⟶ fiber i T) ≫
        pullback.fst ((testToOver Y).obj T).hom i =
        (yonedaEquiv.symm z' : ofOver W.unop ⟶ fiber i T) ≫
        pullback.fst ((testToOver Y).obj T).hom i := by
      apply (yonedaEquiv (X := W.unop) (F := yoneda.obj T.left)).injective
      have hh := congrArg (fun w : W.unop ⟶ closedFiber i T => w ≫ closedFiberι i T) h
      change liftPoint i T z ≫ closedFiberι i T = liftPoint i T z' ≫ closedFiberι i T at hh
      rw [liftPoint_ι, liftPoint_ι] at hh
      simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply, pointMap] using! hh
    exact (cancel_mono (pullback.fst ((testToOver Y).obj T).hom i)
      (Z := ofOver W.unop)
      (g := (yonedaEquiv.symm z : ofOver W.unop ⟶ fiber i T))
      (h := (yonedaEquiv.symm z' : ofOver W.unop ⟶ fiber i T))).mp ee
  · intro w
    let g := w.left ≫ (fiberIdeal i T).subschemeι
    have hg : q.left.ker ≤ g.ker := by
      rw [← hI]
      simpa only [Scheme.IdealSheafData.ker_subschemeι] using
        w.left.le_ker_comp (fiberIdeal i T).subschemeι
    let b : W.unop ⟶ V := Over.homMk (AlgebraicGeometry.IsClosedImmersion.lift q.left g hg)
      (by rw [← q.w, ← Category.assoc, AlgebraicGeometry.IsClosedImmersion.lift_fac]
          exact w.w)
    have hb : b ≫ q = w ≫ closedFiberι i T := by
      apply Over.OverMorphism.ext
      exact AlgebraicGeometry.IsClosedImmersion.lift_fac q.left g hg
    let j : ofOver V ⟶ fiber i T := pullback.lift (yoneda.map q) a sq.w.symm
    let z := j.app W b
    refine ⟨z, ?_⟩
    letI : Mono (closedFiberι i T) := by dsimp [closedFiberι]; infer_instance
    apply (cancel_mono (closedFiberι i T)).mp
    change liftPoint i T z ≫ closedFiberι i T = _
    rw [liftPoint_ι, ← hb]
    change (j ≫ pullback.fst ((testToOver Y).obj T).hom i).app W b = b ≫ q
    dsimp only [j]
    rw [pullback.lift_fst]
    rfl

/-- The isomorphism induced by the specified closed-fibre comparison. -/
def fiberIso (i : X ⟶ Y) [IsClosedImmersion i] (T : Test Y) :
    (fiber i T).functorOfPoints ≅ yoneda.obj (closedFiber i T) := by
  letI := fiberToClosed_isIso i T
  exact asIso (fiberToClosed i T)

/-- The specified comparison respects the closed immersion into the test. -/
@[simp]
theorem fiberToClosed_ι (i : X ⟶ Y) (T : Test Y) :
    fiberToClosed i T ≫ yoneda.map (closedFiberι i T) =
      pullback.fst ((testToOver Y).obj T).hom i := by
  ext W z
  exact liftPoint_ι i T z

/-- The actual base-changed map on scheme tests. -/
abbrev fiberMap (i : X ⟶ Y) {T T' : Test Y} (f : T ⟶ T') :
    (fiber i T).functorOfPoints ⟶ (fiber i T').functorOfPoints :=
  ((Over.pullback i).map ((testToOver Y).map f)).left

/-- The closed-fibre scheme map, recovered by explicit Yoneda evaluation. -/
def closedFiberMap (i : X ⟶ Y) [IsClosedImmersion i]
    {T T' : Test Y} (f : T ⟶ T') : closedFiber i T ⟶ closedFiber i T' :=
  Yoneda.fullyFaithful.preimage
    ((fiberIso i T).inv ≫ fiberMap i f ≫ (fiberIso i T').hom)

@[simp]
theorem yoneda_closedFiberMap (i : X ⟶ Y) [IsClosedImmersion i]
    {T T' : Test Y} (f : T ⟶ T') :
    yoneda.map (closedFiberMap i f) =
      (fiberIso i T).inv ≫ fiberMap i f ≫ (fiberIso i T').hom :=
  Yoneda.fullyFaithful.map_preimage _

/-- Naturality is for the specified closed-fibre comparisons. -/
theorem fiberIso_naturality (i : X ⟶ Y) [IsClosedImmersion i]
    {T T' : Test Y} (f : T ⟶ T') :
    (fiberIso i T).hom ≫ yoneda.map (closedFiberMap i f) =
      (fiberMap i f : (fiber i T).functorOfPoints ⟶ (fiber i T').functorOfPoints) ≫
        (fiberIso i T').hom := by
  simp

@[simp]
theorem closedFiberMap_id (i : X ⟶ Y) [IsClosedImmersion i] (T : Test Y) :
    closedFiberMap i (𝟙 T) = 𝟙 (closedFiber i T) := by
  apply yoneda.map_injective
  rw [yoneda_closedFiberMap, yoneda.map_id]
  have h : (fiberMap i (𝟙 T) : (fiber i T).functorOfPoints ⟶ _) = 𝟙 _ := by
    change ((Over.pullback i).map ((testToOver Y).map (𝟙 T))).left = _
    rw [(testToOver Y).map_id, (Over.pullback i).map_id]
    rfl
  rw [h]
  change (fiberIso i T).inv ≫ 𝟙 (fiber i T).functorOfPoints ≫ (fiberIso i T).hom = _
  simp

theorem closedFiberMap_comp (i : X ⟶ Y) [IsClosedImmersion i]
    {T T' T'' : Test Y} (f : T ⟶ T') (g : T' ⟶ T'') :
    closedFiberMap i (f ≫ g) = closedFiberMap i f ≫ closedFiberMap i g := by
  apply yoneda.map_injective
  rw [yoneda.map_comp, yoneda_closedFiberMap, yoneda_closedFiberMap, yoneda_closedFiberMap]
  have h : (fiberMap i (f ≫ g) : (fiber i T).functorOfPoints ⟶ _) =
      (fiberMap i f : (fiber i T).functorOfPoints ⟶ _) ≫ fiberMap i g := by
    change ((Over.pullback i).map ((testToOver Y).map (f ≫ g))).left = _
    rw [(testToOver Y).map_comp, (Over.pullback i).map_comp]
    rfl
  rw [h]
  simp [Category.assoc]

/-- A scheme already mapping to `X` gives a scheme test over `Y`. -/
def closedTest (i : X ⟶ Y) (T : Test X) : Test Y :=
  CostructuredArrow.mk (T.hom ≫ i)

/-- On a test factoring through a closed immersion, the fibre projection is invertible. -/
theorem closedTest_fst_isIso (i : X ⟶ Y) [IsClosedImmersion i] (T : Test X) :
    IsIso (pullback.fst ((testToOver Y).obj (closedTest i T)).hom i) := by
  letI : Mono i := closedImmersion_mono i
  change IsIso (pullback.fst (T.hom ≫ i : ofOver T.left ⟶ Y) i)
  infer_instance

/-- The closed-fibre computation on tests already over `X`, before Yoneda. -/
def closedTestFiberIso (i : X ⟶ Y) [IsClosedImmersion i] (T : Test X) :
    yoneda.obj T.left ≅ (fiber i (closedTest i T)).functorOfPoints := by
  letI := closedTest_fst_isIso i T
  let e := asIso (pullback.fst ((testToOver Y).obj (closedTest i T)).hom i)
  exact
    { hom := e.inv
      inv := e.hom
      hom_inv_id := e.inv_hom_id
      inv_hom_id := e.hom_inv_id }

/-- The actual closed fibre of a scheme test already over `X` is that same scheme. -/
def closedFiberOfClosedIso (i : X ⟶ Y) [IsClosedImmersion i] (T : Test X) :
    T.left ≅ closedFiber i (closedTest i T) :=
  Yoneda.fullyFaithful.preimageIso
    (closedTestFiberIso i T ≪≫ fiberIso i (closedTest i T))

/-- This isomorphism lies over the identity of the test, fixing the computation. -/
@[simp]
theorem closedFiberOfClosedIso_hom_ι (i : X ⟶ Y) [IsClosedImmersion i]
    (T : Test X) :
    (closedFiberOfClosedIso i T).hom ≫ closedFiberι i (closedTest i T) = 𝟙 T.left := by
  apply yoneda.map_injective
  rw [yoneda.map_comp, yoneda.map_id]
  simp only [closedFiberOfClosedIso, Functor.FullyFaithful.preimageIso_hom,
    Yoneda.fullyFaithful.map_preimage, Iso.trans_hom]
  rw [Category.assoc]
  change (closedTestFiberIso i T).hom ≫
    (fiberToClosed i (closedTest i T) ≫ yoneda.map (closedFiberι i (closedTest i T))) = _
  rw [fiberToClosed_ι]
  exact (closedTestFiberIso i T).hom_inv_id

/-- Ordinary Yoneda evaluation after the specified closed-fibre comparison. -/
def homEquiv (i : X ⟶ Y) [IsClosedImmersion i] (T : Test Y)
    (V : AlgebraicSpace S) :
    (fiber i T ⟶ V) ≃ V.functorOfPoints.obj (op (closedFiber i T)) where
  toFun s := yonedaEquiv ((fiberIso i T).inv ≫
    (s : (fiber i T).functorOfPoints ⟶ V.functorOfPoints))
  invFun s := ((fiberIso i T).hom ≫
    (yonedaEquiv.symm s : yoneda.obj (closedFiber i T) ⟶ V.functorOfPoints) :
      (fiber i T).functorOfPoints ⟶ V.functorOfPoints)
  left_inv s := by simp
  right_inv s := by simp [← Category.assoc]

/-- Evaluation commutes with postcomposition of the target. -/
theorem homEquiv_comp (i : X ⟶ Y) [IsClosedImmersion i] (T : Test Y)
    {V W : AlgebraicSpace S} (s : fiber i T ⟶ V) (f : V ⟶ W) :
    homEquiv i T W (s ≫ f) = f.app _ (homEquiv i T V s) := by
  change yonedaEquiv ((fiberIso i T).inv ≫
    ((s : (fiber i T).functorOfPoints ⟶ V.functorOfPoints) ≫ f)) = _
  rw [← Category.assoc]
  exact yonedaEquiv_comp _ _

/-- Small sections: points of `U` on the actual closed fibre, satisfying the
relative-section equation. Only the predicate has a large expression. -/
def Sections (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X)
    (T : Test Y) : Type u :=
  {s : U.left.functorOfPoints.obj (op (closedFiber i T)) //
    (fiberToClosed i T ≫ yonedaEquiv.symm s) ≫ U.hom =
      pullback.snd ((testToOver Y).obj T).hom i}

/-- Evaluate a relative section on a test which already factors through `X`.
The map from that test into its closed fibre is given by `liftPoint`, without
selecting an inverse to a representability or algebraicity certificate. -/
def evaluateOfFactorization (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X)
    (T : Test Y) (x : ofOver T.left ⟶ X)
    (hx : x ≫ i = (T.hom : ofOver T.left ⟶ Y)) (s : Sections i U T) :
    U.left.functorOfPoints.obj (op T.left) := by
  let j : ofOver T.left ⟶ fiber i T :=
    pullback.lift (𝟙 (ofOver T.left)) x (by
      change 𝟙 (ofOver T.left) ≫ (T.hom : ofOver T.left ⟶ Y) = x ≫ i
      exact (Category.id_comp _).trans hx.symm)
  exact U.left.functorOfPoints.map (liftPoint i T (yonedaEquiv j)).op s.val

/-- The specified comparison to large relative sections, in both directions. -/
def sectionsEquiv (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X)
    (T : Test Y) : Sections i U T ≃
      ((Over.pullback i).obj ((testToOver Y).obj T) ⟶ Over.mk U.hom) where
  toFun s := Over.homMk ((homEquiv i T U.left).symm s.val) s.property
  invFun s := ⟨homEquiv i T U.left s.left, by
    change (homEquiv i T U.left).symm (homEquiv i T U.left s.left) ≫ U.hom = _
    simpa only [Equiv.symm_apply_apply, Functor.fromPUnit, Functor.const] using! s.w⟩
  left_inv s := by apply Subtype.ext; exact (homEquiv i T U.left).apply_symm_apply s.val
  right_inv s := by
    apply Over.OverMorphism.ext
    exact (homEquiv i T U.left).symm_apply_apply s.left

/-- Restriction uses the actual base-changed test map and closed-fibre evaluation. -/
def restrict (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X)
    {T T' : Test Y} (f : T ⟶ T') (s : Sections i U T') : Sections i U T :=
  (sectionsEquiv i U T).symm
    ((Over.pullback i).map ((testToOver Y).map f) ≫ sectionsEquiv i U T' s)

/-- Restriction on the small carrier is pullback along the actual closed-fibre scheme map. -/
theorem restrict_val (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X)
    {T T' : Test Y} (f : T ⟶ T') (s : Sections i U T') :
    (restrict i U f s).val =
      U.left.functorOfPoints.map (closedFiberMap i f).op s.val := by
  change yonedaEquiv ((fiberIso i T).inv ≫
    (fiberMap i f ≫ ((fiberIso i T').hom ≫ yonedaEquiv.symm s.val))) = _
  calc
    _ = yonedaEquiv (yoneda.map (closedFiberMap i f) ≫ yonedaEquiv.symm s.val) := by
      rw [yoneda_closedFiberMap]
      simp only [Category.assoc]
    _ = _ := by
      simpa only [Equiv.apply_symm_apply] using
        (yonedaEquiv_naturality (yonedaEquiv.symm s.val) (closedFiberMap i f)).symm

@[simp]
theorem sectionsEquiv_restrict (i : X ⟶ Y) [IsClosedImmersion i]
    (U : spacesEtaleSite X) {T T' : Test Y} (f : T ⟶ T') (s : Sections i U T') :
    sectionsEquiv i U T (restrict i U f s) =
      (Over.pullback i).map ((testToOver Y).map f) ≫ sectionsEquiv i U T' s :=
  (sectionsEquiv i U T).apply_symm_apply _

@[simp]
theorem restrict_id (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X)
    {T : Test Y} (s : Sections i U T) : restrict i U (𝟙 T) s = s := by
  apply (sectionsEquiv i U T).injective
  simp

theorem restrict_comp (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X)
    {T T' T'' : Test Y} (f : T ⟶ T') (g : T' ⟶ T'') (s : Sections i U T'') :
    restrict i U (f ≫ g) s = restrict i U f (restrict i U g s) := by
  apply (sectionsEquiv i U T).injective
  simp [Category.assoc]

/-- The fixed small presheaf on all scheme tests, with no algebraicity input. -/
def presheaf (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X) :
    (Test Y)ᵒᵖ ⥤ Type u where
  obj T := Sections i U T.unop
  map f := TypeCat.ofHom (restrict i U f.unop)
  map_id _ := by ext s; exact restrict_id i U s
  map_comp f g := by ext s; exact restrict_comp i U g.unop f.unop s

/-- The distinguished point of `X` on the closed fibre. -/
def closedPoint (i : X ⟶ Y) [IsClosedImmersion i] (T : Test Y) :
    X.functorOfPoints.obj (op (closedFiber i T)) :=
  homEquiv i T X (pullback.snd ((testToOver Y).obj T).hom i)

/-- Closed-fibre computation: the defining equation is precisely equality with
its distinguished `X`-point, rather than an arbitrary section predicate. -/
theorem sections_condition (i : X ⟶ Y) [IsClosedImmersion i]
    (U : spacesEtaleSite X) (T : Test Y)
    (s : U.left.functorOfPoints.obj (op (closedFiber i T))) :
    ((homEquiv i T U.left).symm s ≫ U.hom =
      pullback.snd ((testToOver Y).obj T).hom i) ↔
      (U.hom : U.left.functorOfPoints ⟶ X.functorOfPoints).app _ s = closedPoint i T := by
  constructor
  · intro h
    have e := congrArg (homEquiv i T X) h
    simpa only [homEquiv_comp, Equiv.apply_symm_apply, closedPoint, Functor.fromPUnit, Functor.const] using! e
  · intro h
    apply (homEquiv i T X).injective
    simpa only [homEquiv_comp, Equiv.apply_symm_apply, closedPoint, Functor.fromPUnit, Functor.const] using! h

end AlgebraicGeometry.AlgebraicSpace.ThickeningSections.Small
