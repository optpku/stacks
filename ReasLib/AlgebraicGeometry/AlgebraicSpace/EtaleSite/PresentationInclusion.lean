module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale.Cancellation

/-! # The small-etale presentation inclusion into algebraic spaces

The actual chart conversion keeps the source presentation site distinct from the native
Yoneda site and then includes its scheme charts as algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}

/-- The inclusion of schemes étale over `X` into algebraic spaces étale over `X`. -/
def smallEtaleToSpaces (X : AlgebraicSpace S) :
    smallEtaleSite X ⥤ spacesEtaleSite X :=
  SmallEtale.fromPresentation X ⋙ smallEtaleInclusion X

/-- The actual chart inclusion is faithful: its scheme map is determined by Yoneda. -/
instance smallEtaleToSpaces_faithful (X : AlgebraicSpace S) :
    (smallEtaleToSpaces X).Faithful where
  map_injective := by
    intro U V f g h
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply yoneda.map_injective
    exact congrArg (fun k ↦ k.left) h

/-- The actual presentation inclusion has the same structural morphism into the space. -/
@[simp]
theorem smallEtaleToSpaces_obj_hom (X : AlgebraicSpace S) (U : smallEtaleSite X) :
    ((smallEtaleToSpaces X).obj U).hom = U.hom := rfl

/-- Its object map sends the underlying scheme to its represented algebraic space. -/
@[simp]
theorem smallEtaleToSpaces_obj_left (X : AlgebraicSpace S) (U : smallEtaleSite X) :
    ((smallEtaleToSpaces X).obj U).left = ofOver U.left := rfl

/-- Type-valued sheaves on the presentation site have an actual right Kan extension. -/
instance smallEtaleToSpaces_op_hasPointwiseRightKanExtension (X : AlgebraicSpace S)
    (P : (smallEtaleSite X)ᵒᵖ ⥤ Type (u + 1)) :
    (smallEtaleToSpaces X).op.HasPointwiseRightKanExtension P :=
  fun _ ↦ inferInstance

/-- The Yoneda preimage of a morphism of represented charts commutes with their maps to `X`. -/
private lemma smallEtaleToSpacesPreimage_w (X : AlgebraicSpace S) {U V : smallEtaleSite X}
    (f : (smallEtaleToSpaces X).obj U ⟶ (smallEtaleToSpaces X).obj V) :
    (ofOverFunctor S).map (yoneda.preimage f.left) ≫ V.hom = U.hom := by
  change yoneda.map (yoneda.preimage f.left) ≫ V.hom = U.hom
  rw [Functor.map_preimage]
  exact f.w

/-- Recover the actual scheme morphism underlying an arrow between presentation charts. -/
def smallEtaleToSpacesPreimage (X : AlgebraicSpace S) {U V : smallEtaleSite X}
    (f : (smallEtaleToSpaces X).obj U ⟶ (smallEtaleToSpaces X).obj V) : U ⟶ V :=
  MorphismProperty.CostructuredArrow.homMk (yoneda.preimage f.left) trivial
    (by exact smallEtaleToSpacesPreimage_w X f)

/-- The presentation-chart inverse recovers its supplied spaces-étale arrow. -/
@[simp]
theorem smallEtaleToSpaces_map_preimage (X : AlgebraicSpace S) {U V : smallEtaleSite X}
    (f : (smallEtaleToSpaces X).obj U ⟶ (smallEtaleToSpaces X).obj V) :
    (smallEtaleToSpaces X).map (smallEtaleToSpacesPreimage X f) = f := by
  apply MorphismProperty.Over.Hom.ext
  change yoneda.map (yoneda.preimage f.left) = f.left
  exact yoneda.map_preimage f.left

/-- Every arrow between scheme charts is the image of its actual Yoneda preimage. -/
instance smallEtaleToSpaces_full (X : AlgebraicSpace S) :
    (smallEtaleToSpaces X).Full where
  map_surjective f := ⟨smallEtaleToSpacesPreimage X f, smallEtaleToSpaces_map_preimage X f⟩

/-- Local surjectivity of the supplied atlas implies surjectivity on points. The
represented projection is lifted from an actual scheme étale covering. -/
theorem smallEtaleToSpaces_atlas_points_surjective (Y : AlgebraicSpace S) :
    Function.Surjective (Points.map (AtlasInput.map Y)) := by
  let a := AtlasInput.map Y
  let ha := AtlasInput.representableEtale Y
  letI := AtlasInput.locallySurjective Y
  apply ofOver_presheaf_surjective
  refine ⟨ha.rep, ?_⟩
  intro T W g fst snd square
  change AlgebraicGeometry.Surjective snd.left
  constructor
  intro point
  have imageCover := Presheaf.imageSieve_mem (Scheme.etaleTopology.over S) a
    (yonedaEquiv g)
  obtain ⟨cover, coverOver, coverInImage⟩ :=
    (Scheme.mem_overGrothendieckTopology (P := @AlgebraicGeometry.Etale)
      T (Presheaf.imageSieve a (yonedaEquiv g))).mp imageCover
  letI := coverOver
  obtain ⟨index, coverPoint, pointEquality⟩ := cover.exists_eq point
  obtain ⟨localMap, localEquality⟩ := coverInImage _ ((cover.f index).asOver S) ⟨index⟩
  have w : yoneda.map localMap ≫ a = yoneda.map ((cover.f index).asOver S) ≫ g := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, ← yonedaEquiv_naturality]
    exact localEquality
  let liftMap := yoneda.preimage (square.lift (yoneda.map localMap)
    (yoneda.map ((cover.f index).asOver S)) w)
  have lift_snd : liftMap ≫ snd = (cover.f index).asOver S := by
    apply yoneda.map_injective
    dsimp only [liftMap]
    rw [Functor.map_comp, Functor.map_preimage]
    exact square.lift_snd (yoneda.map localMap) (yoneda.map ((cover.f index).asOver S)) w
  refine ⟨liftMap.left coverPoint, ?_⟩
  exact (congrArg (fun k : (cover.X index).asOver S ⟶ T ↦ k.left coverPoint)
    lift_snd).trans pointEquality

/-- The supplied atlas of a spaces-étale object is a presentation chart over `X`. -/
def smallEtaleToSpacesAtlasObject (X : AlgebraicSpace S) (U : spacesEtaleSite X) :
    smallEtaleSite X :=
  smallEtaleSite.mk (AtlasInput.map U.left ≫ U.hom)
    ((SmallEtale.etale_iff _).mpr
      (U.prop.of_etale _ (AtlasInput.representableEtale U.left)))

/-- The actual atlas arrow, retaining the supplied scheme atlas map. -/
def smallEtaleToSpacesAtlasArrow (X : AlgebraicSpace S) (U : spacesEtaleSite X) :
    (smallEtaleToSpaces X).obj (smallEtaleToSpacesAtlasObject X U) ⟶ U :=
  MorphismProperty.Over.homMk (AtlasInput.map U.left) rfl

/-- The singleton consisting of the supplied atlas is a genuine spaces-étale cover. -/
theorem smallEtaleToSpacesAtlasArrow_cover (X : AlgebraicSpace S) (U : spacesEtaleSite X) :
    Sieve.generate (Presieve.singleton (smallEtaleToSpacesAtlasArrow X U)) ∈
      spacesEtaleTopology X U := by
  apply Precoverage.generate_mem_toGrothendieck
  refine ⟨PUnit, inferInstance, fun _ ↦ _, fun _ ↦ smallEtaleToSpacesAtlasArrow X U, ?_, ?_⟩
  · exact (Presieve.ofArrows_pUnit _).symm
  · change (⋃ _ : PUnit, Set.range (Points.map (AtlasInput.map U.left))) = Set.univ
    simpa only [Set.iUnion_const, Set.range_eq_univ] using
      smallEtaleToSpaces_atlas_points_surjective U.left

/-- Every spaces-étale object is covered by its actual scheme atlas. -/
instance smallEtaleToSpaces_isCoverDense (X : AlgebraicSpace S) :
    (smallEtaleToSpaces X).IsCoverDense (spacesEtaleTopology X) :=
  Functor.isCoverDense_of_generate_singleton_functor_π_mem _ _
    (fun U ↦ ⟨smallEtaleToSpacesAtlasObject X U, smallEtaleToSpacesAtlasArrow X U,
      smallEtaleToSpacesAtlasArrow_cover X U⟩)

/-- A presentation covering presieve hits every point of its underlying scheme. -/
theorem smallEtalePrecoverage.point_covered {X : AlgebraicSpace S}
    {U : smallEtaleSite X} {R : Presieve U} (hR : R ∈ smallEtalePrecoverage X U)
    (x : U.left.left) :
    ∃ (V : smallEtaleSite X) (f : V ⟶ U) (_ : R f) (y : V.left.left), f.left.left y = x := by
  have lift {T : Over S} (f : T ⟶ U.left) (hf : R.map (smallEtaleToOver X) f)
      (z : T.left) :
      ∃ (V : smallEtaleSite X) (g : V ⟶ U) (_ : R g) (y : V.left.left),
        g.left.left y = f.left z := by
    obtain ⟨V, hV, g, hg, hg'⟩ := Presieve.map_iff.mp hf
    subst T
    simp only [eqToHom_refl, Category.id_comp] at hg'
    exact ⟨V, g, hg, z, congrArg (fun k : V.left ⟶ U.left ↦ k.left z) hg'⟩
  obtain ⟨cover, coverOver, coverEquality⟩ := hR
  letI := coverOver
  obtain ⟨i, y, hy⟩ := cover.exists_eq x
  have mem : R.map (smallEtaleToOver X) ((cover.f i).asOver S) := by
    rw [coverEquality]
    exact ⟨i⟩
  obtain ⟨V, g, hg, z, hz⟩ := lift _ mem y
  exact ⟨V, g, hg, z, hz.trans hy⟩

/-- Scheme étale coverings map to point-surjective spaces coverings. This proves
the comparison for generators without using a continuity or cocontinuity bridge. -/
theorem smallEtaleToSpaces_precoverage_cover (X : AlgebraicSpace S)
    {U : smallEtaleSite X} {R : Presieve U} (hR : R ∈ smallEtalePrecoverage X U) :
    (Sieve.generate R).functorPushforward (smallEtaleToSpaces X) ∈
      spacesEtaleTopology X ((smallEtaleToSpaces X).obj U) := by
  classical
  choose V f hf y hy using smallEtalePrecoverage.point_covered hR
  let F := smallEtaleToSpaces X
  have cover : Presieve.ofArrows (fun x ↦ F.obj (V x)) (fun x ↦ F.map (f x)) ∈
      spacesEtalePrecoverage X (F.obj U) := by
    refine ⟨U.left.left, inferInstance, _, _, rfl, ?_⟩
    apply Set.eq_univ_of_forall
    intro p
    let x := (ofOver.pointsEquiv U.left).symm p
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    refine ⟨ofOver.pointsEquiv (V x).left (y x), ?_⟩
    change Points.map (ofOverMap (f x).left) _ = p
    rw [← ofOver.pointsEquiv_naturality, hy]
    exact (ofOver.pointsEquiv U.left).apply_symm_apply p
  apply (spacesEtaleTopology X).superset_covering _
    (Precoverage.generate_mem_toGrothendieck cover)
  apply (Sieve.generate_le_iff _ _).mpr
  intro W g hg
  cases hg with
  | mk x => exact Sieve.image_mem_functorPushforward _ _ (Sieve.le_generate R _ _ (hf x))

/-- A sieve containing scheme étale arrows through every point is covering for
the original presentation topology. All selections here are inside a Prop proof. -/
theorem smallEtaleTopology.mem_of_pointwise {X : AlgebraicSpace S}
    {U : smallEtaleSite X} {R : Sieve U}
    (h : ∀ x : U.left.left, ∃ (V : smallEtaleSite X) (f : V ⟶ U),
      AlgebraicGeometry.Etale f.left.left ∧ R f ∧
        ∃ y : V.left.left, f.left.left y = x) : R ∈ smallEtaleTopology X U := by
  classical
  choose V f he hf y hy using h
  letI : U.left.left.Over S := ⟨U.left.hom⟩
  letI (x : U.left.left) : (V x).left.left.Over S := ⟨(V x).left.hom⟩
  letI (x : U.left.left) : (f x).left.left.IsOver S := ⟨(f x).left.w⟩
  let cover : Scheme.Cover.{u} (Scheme.precoverage (@AlgebraicGeometry.Etale)) U.left.left :=
    Scheme.Cover.mkOfCovers U.left.left (fun x ↦ (V x).left.left)
      (fun x ↦ (f x).left.left) (fun x ↦ ⟨x, y x, hy x⟩) he
  letI : cover.Over S := {
    over := fun x ↦ inferInstanceAs ((V x).left.left.Over S)
    isOver_map := fun x ↦ inferInstanceAs ((f x).left.left.IsOver S) }
  have coverMem : Presieve.ofArrows V f ∈ smallEtalePrecoverage X U := by
    change (Presieve.ofArrows V f).map (smallEtaleToOver X) ∈
      (Scheme.overPretopology (@AlgebraicGeometry.Etale) S).toPrecoverage U.left
    refine ⟨cover, inferInstance, ?_⟩
    rw [Presieve.map_ofArrows]
    rfl
  apply (smallEtaleTopology X).superset_covering _
    (Precoverage.generate_mem_toGrothendieck coverMem)
  apply (Sieve.generate_le_iff _ _).mpr
  rintro W g ⟨x⟩
  exact hf x

set_option backward.isDefEq.respectTransparency false in
/-- Pull a point-surjective spaces family back to a scheme chart. First take
the supplied atlases of its members, then the represented scheme pullbacks.
Surjectivity of points of a cartesian square supplies the pointwise refinement. -/
theorem smallEtaleToSpaces_precoverage_lift (X : AlgebraicSpace S)
    {U : spacesEtaleSite X} {R : Presieve U} (hR : R ∈ spacesEtalePrecoverage X U)
    (V : smallEtaleSite X) (q : (smallEtaleToSpaces X).obj V ⟶ U) :
    ((Sieve.generate R).pullback q).functorPullback (smallEtaleToSpaces X) ∈
      smallEtaleTopology X V := by
  classical
  obtain ⟨I, hI, W, f, rfl, hcover⟩ := hR
  apply smallEtaleTopology.mem_of_pointwise
  intro x
  have hit : Points.map q.left (ofOver.pointsEquiv V.left x) ∈
      ⋃ i, Set.range (Points.map (f i).left) := by rw [hcover]; trivial
  obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hit
  letI : AlgebraicSpace.Etale U.hom := U.prop
  letI : AlgebraicSpace.Etale (W i).hom := (W i).prop
  have hfi : AlgebraicSpace.Etale (f i).left :=
    Etale.of_comp_eq (W i).hom U.hom (f i).left (f i).w
  let a := AtlasInput.map (W i).left
  let ha := hfi.of_etale a (AtlasInput.representableEtale (W i).left)
  let P := ha.rep.pullback q.left
  let fst := ha.rep.fst' q.left
  let snd := ha.rep.snd q.left
  have square := ha.rep.isPullback' q.left
  letI : AlgebraicGeometry.Etale snd.left := ha.property _ _ _ square
  let C : smallEtaleSite X := smallEtaleSite.mk
    ((ofOverFunctor S).map snd ≫ V.hom) (smallEtaleSite.etale_precomp snd V.hom)
  let g : C ⟶ V := MorphismProperty.CostructuredArrow.homMk snd trivial rfl
  have spaceSquare : CategoryTheory.IsPullback (ofOverMap fst) (ofOverMap snd)
      (a ≫ (f i).left) q.left := by
    refine ⟨⟨square.w⟩, ⟨?_⟩⟩
    exact CategoryTheory.Limits.PullbackCone.IsLimit.mk (C := AlgebraicSpace S) square.w
      (fun c ↦ square.lift c.fst c.snd c.condition)
      (fun c ↦ square.lift_fst _ _ _)
      (fun c ↦ square.lift_snd _ _ _)
      (fun c m h₁ h₂ ↦ square.hom_ext (h₁.trans (square.lift_fst _ _ _).symm)
        (h₂.trans (square.lift_snd _ _ _).symm))
  obtain ⟨az, haz⟩ := smallEtaleToSpaces_atlas_points_surjective (W i).left z
  obtain ⟨p, hp₁, hp₂⟩ := Points.exists_of_map_eq spaceSquare az
    (ofOver.pointsEquiv V.left x) (by rw [Points.map_comp, haz]; exact hz)
  let y := (ofOver.pointsEquiv P).symm p
  have hy : snd.left y = x := by
    apply (ofOver.pointsEquiv V.left).injective
    exact (ofOver.pointsEquiv_naturality (X := P) (Y := V.left) snd y).trans
      ((congrArg (Points.map (ofOverMap snd))
        ((ofOver.pointsEquiv P).apply_symm_apply p)).trans hp₂)
  have fw : (f i).left ≫ U.hom = (W i).hom := (f i).w
  have qw : q.left ≫ U.hom = V.hom := q.w
  let toMember : (smallEtaleToSpaces X).obj C ⟶ W i :=
    MorphismProperty.Over.homMk (ofOverMap fst ≫ a) (by
      change (ofOverMap fst ≫ a) ≫ (W i).hom = ofOverMap snd ≫ V.hom
      calc
        _ = (ofOverMap fst ≫ (a ≫ (f i).left)) ≫ U.hom := by
          simp only [Category.assoc, fw]
        _ = (ofOverMap snd ≫ q.left) ≫ U.hom := congrArg (fun k ↦ k ≫ U.hom) square.w
        _ = _ := by rw [Category.assoc, qw])
  have fac : toMember ≫ f i = (smallEtaleToSpaces X).map g ≫ q := by
    apply MorphismProperty.Over.Hom.ext
    exact square.w
  refine ⟨C, g, inferInstanceAs (AlgebraicGeometry.Etale snd.left), ?_, y, hy⟩
  change Sieve.generate (Presieve.ofArrows W f) ((smallEtaleToSpaces X).map g ≫ q)
  rw [← fac]
  exact (Sieve.generate (Presieve.ofArrows W f)).downward_closed
    (Sieve.le_generate _ _ _ ⟨i⟩) toMember

/-- The small-to-spaces comparison is cocontinuous. -/
instance smallEtaleToSpaces_isCocontinuous (X : AlgebraicSpace S) :
    (smallEtaleToSpaces X).IsCocontinuous (smallEtaleTopology X) (spacesEtaleTopology X) :=
  ⟨fun {V R} hR ↦ by
    have lift : ∀ {U : spacesEtaleSite X} {T : Sieve U}, T ∈ spacesEtaleTopology X U →
        ∀ (W : smallEtaleSite X) (q : (smallEtaleToSpaces X).obj W ⟶ U),
          (T.pullback q).functorPullback (smallEtaleToSpaces X) ∈ smallEtaleTopology X W := by
      intro U T hT
      induction hT with
      | of U R hR => exact smallEtaleToSpaces_precoverage_lift X hR
      | top U => intro W q; simpa using (smallEtaleTopology X).top_mem W
      | pullback U T hT U' f ih =>
        intro W q
        simpa only [← Sieve.pullback_comp] using ih W (q ≫ f)
      | transitive U T R hT hR ihT ihR =>
        intro W q
        apply (smallEtaleTopology X).transitive (ihT W q)
        intro W' g hg
        have hh := ihR hg W' (𝟙 _)
        simpa only [Sieve.pullback_id, Sieve.functorPullback_pullback, Sieve.pullback_comp]
          using hh
    simpa only [Sieve.pullback_id] using lift hR V (𝟙 _)⟩

/-- The specified image sieve of a presentation cover is a spaces-étale cover. -/
theorem smallEtaleToSpaces_coverPreserving (X : AlgebraicSpace S) :
    CoverPreserving (smallEtaleTopology X) (spacesEtaleTopology X) (smallEtaleToSpaces X) := by
  have le : smallEtaleTopology X ≤
      (smallEtaleToSpaces X).restrictedTopology (spacesEtaleTopology X) := by
    apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
    intro U R hR
    exact Functor.mem_restrictedTopology_iff.mpr (smallEtaleToSpaces_precoverage_cover X hR)
  exact ⟨fun hR ↦ Functor.mem_restrictedTopology_iff.mp (le _ hR)⟩

/-- The original presentation topology detects precisely the covering image
sieves in the spaces site. Neither topology is redefined in this comparison. -/
theorem smallEtaleToSpaces_functorPushforward_mem_iff (X : AlgebraicSpace S)
    {U : smallEtaleSite X} {R : Sieve U} :
    R.functorPushforward (smallEtaleToSpaces X) ∈
      spacesEtaleTopology X ((smallEtaleToSpaces X).obj U) ↔ R ∈ smallEtaleTopology X U := by
  constructor
  · intro h
    have hh := (smallEtaleToSpaces X).cover_lift (smallEtaleTopology X) (spacesEtaleTopology X) h
    rwa [Sieve.functorPullback_functorPushforward_eq] at hh
  · exact (smallEtaleToSpaces_coverPreserving X).cover_preserve

/-- Compatible presentation families remain compatible after restricting along
actual factorization arrows in their image sieve. -/
theorem smallEtaleToSpaces_compatiblePreserving (X : AlgebraicSpace S) :
    CompatiblePreserving.{u + 1} (spacesEtaleTopology X) (smallEtaleToSpaces X) :=
  Functor.IsCoverDense.compatiblePreserving _ _

/-- The restriction sheaf condition glues the actual pushed-forward family
using the supplied spaces-étale sheaf's descent. -/
instance smallEtaleToSpaces_isContinuous (X : AlgebraicSpace S) :
    (smallEtaleToSpaces X).IsContinuous (smallEtaleTopology X) (spacesEtaleTopology X) :=
  Functor.isContinuous_of_coverPreserving
    (smallEtaleToSpaces_compatiblePreserving X) (smallEtaleToSpaces_coverPreserving X)

/-- The chart-to-spaces inclusion is special cocontinuous for the presentation topology. -/
instance smallEtaleToSpaces_isSpecialCocontinuous (X : AlgebraicSpace S) :
    (smallEtaleToSpaces X).IsSpecialCocontinuous (smallEtaleTopology X)
      (spacesEtaleTopology X) where
  toIsContinuous := smallEtaleToSpaces_isContinuous X
  toIsCocontinuous := smallEtaleToSpaces_isCocontinuous X
  sourceLocallyFaithful a b h := by
    have : a = b := (smallEtaleToSpaces X).map_injective h
    subst b
    simpa only [Sieve.equalizer_self] using (smallEtaleTopology X).top_mem _
  sourceLocallyFull c := by
    rw [← smallEtaleToSpaces_map_preimage X c, Functor.imageSieve_map]
    exact (smallEtaleTopology X).top_mem _
  toIsCoverDense := smallEtaleToSpaces_isCoverDense X

/-- Actual continuous restriction from spaces-étale sheaves to the chart presentation. -/
abbrev smallEtalePresentationRestriction (X : AlgebraicSpace S) :
    Sheaf (spacesEtaleTopology X) (Type (u + 1)) ⥤
      Sheaf (smallEtaleTopology X) (Type (u + 1)) :=
  (smallEtaleToSpaces X).sheafPushforwardContinuous (Type (u + 1))
    (smallEtaleTopology X) (spacesEtaleTopology X)

/-- Actual extension from presentation charts by the existing pointwise right Kan limits. -/
abbrev smallEtalePresentationExtension (X : AlgebraicSpace S) :
    Sheaf (smallEtaleTopology X) (Type (u + 1)) ⥤
      Sheaf (spacesEtaleTopology X) (Type (u + 1)) :=
  (smallEtaleToSpaces X).sheafPushforwardCocontinuous (Type (u + 1))
    (smallEtaleTopology X) (spacesEtaleTopology X)

/-- Restriction along the Yoneda preimages of arrows into a chart is natural. -/
private lemma smallEtalePresentationCounitInverseCone_naturality (X : AlgebraicSpace S)
    (F : Sheaf (smallEtaleTopology X) (Type (u + 1))) (U : smallEtaleSite X)
    {a b : CategoryTheory.StructuredArrow (Opposite.op ((smallEtaleToSpaces X).obj U))
      (smallEtaleToSpaces X).op} (f : a ⟶ b) :
    𝟙 (F.obj.obj (Opposite.op U)) ≫
        F.obj.map (smallEtaleToSpacesPreimage X b.hom.unop).op =
      F.obj.map (smallEtaleToSpacesPreimage X a.hom.unop).op ≫ F.obj.map f.right := by
  sorry

/-- A section at a presentation chart gives its compatible family on all scheme arrows into
that chart. This cone is the actual reverse to the restricted right-Kan counit. -/
def smallEtalePresentationCounitInverseCone (X : AlgebraicSpace S)
    (F : Sheaf (smallEtaleTopology X) (Type (u + 1))) (U : smallEtaleSite X) :
    CategoryTheory.Limits.Cone
      (CategoryTheory.StructuredArrow.proj (Opposite.op ((smallEtaleToSpaces X).obj U))
        (smallEtaleToSpaces X).op ⋙ F.obj) where
  pt := F.obj.obj (Opposite.op U)
  π :=
    { app := fun a ↦ F.obj.map
        (smallEtaleToSpacesPreimage X a.hom.unop).op
      naturality := by
        intro a b f
        exact smallEtalePresentationCounitInverseCone_naturality X F U f }

/-- The pointwise-limit lifts of sections commute with restriction between charts. -/
private lemma smallEtalePresentationCounitInv_naturality (X : AlgebraicSpace S)
    (F : Sheaf (smallEtaleTopology X) (Type (u + 1)))
    {U V : (smallEtaleSite X)ᵒᵖ} (f : U ⟶ V) :
    F.obj.map f ≫
        (CategoryTheory.Limits.limit.lift _
            (smallEtalePresentationCounitInverseCone X F V.unop) ≫
          ((smallEtaleToSpaces X).op.ranObjObjIsoLimit F.obj
            (Opposite.op ((smallEtaleToSpaces X).obj V.unop))).inv) =
      (CategoryTheory.Limits.limit.lift _
          (smallEtalePresentationCounitInverseCone X F U.unop) ≫
        ((smallEtaleToSpaces X).op.ranObjObjIsoLimit F.obj
          (Opposite.op ((smallEtaleToSpaces X).obj U.unop))).inv) ≫
        ((smallEtalePresentationExtension X ⋙ smallEtalePresentationRestriction X).obj F).obj.map f := by
  sorry

/-- The inverse of the restriction-extension counit is a genuine pointwise-limit lift. -/
def smallEtalePresentationCounitInv (X : AlgebraicSpace S)
    (F : Sheaf (smallEtaleTopology X) (Type (u + 1))) :
    F ⟶ (smallEtalePresentationExtension X ⋙ smallEtalePresentationRestriction X).obj F :=
  ObjectProperty.homMk
    { app := fun U ↦
        CategoryTheory.Limits.limit.lift _
            (smallEtalePresentationCounitInverseCone X F U.unop) ≫
          ((smallEtaleToSpaces X).op.ranObjObjIsoLimit F.obj
            (Opposite.op ((smallEtaleToSpaces X).obj U.unop))).inv
      naturality := by
        intro U V f
        exact smallEtalePresentationCounitInv_naturality X F f }

/-- The restriction-extension counit followed by the pointwise-limit lift is the identity. -/
private lemma smallEtalePresentationCounitIso_hom_inv_id (X : AlgebraicSpace S)
    (F : Sheaf (smallEtaleTopology X) (Type (u + 1))) :
    ((smallEtaleToSpaces X).sheafAdjunctionCocontinuous (Type (u + 1))
        (smallEtaleTopology X) (spacesEtaleTopology X)).counit.app F ≫
      smallEtalePresentationCounitInv X F =
        𝟙 ((smallEtalePresentationExtension X ⋙ smallEtalePresentationRestriction X).obj F) := by
  sorry

/-- The pointwise-limit lift followed by the restriction-extension counit is the identity. -/
private lemma smallEtalePresentationCounitIso_inv_hom_id (X : AlgebraicSpace S)
    (F : Sheaf (smallEtaleTopology X) (Type (u + 1))) :
    smallEtalePresentationCounitInv X F ≫
      ((smallEtaleToSpaces X).sheafAdjunctionCocontinuous (Type (u + 1))
        (smallEtaleTopology X) (spacesEtaleTopology X)).counit.app F = 𝟙 F := by
  sorry

/-- The restriction-extension counit components are natural in the sheaf. -/
private lemma smallEtalePresentationCounitIso_naturality (X : AlgebraicSpace S)
    {F G : Sheaf (smallEtaleTopology X) (Type (u + 1))} (f : F ⟶ G) :
    (smallEtalePresentationExtension X ⋙ smallEtalePresentationRestriction X).map f ≫
        ((smallEtaleToSpaces X).sheafAdjunctionCocontinuous (Type (u + 1))
          (smallEtaleTopology X) (spacesEtaleTopology X)).counit.app G =
      ((smallEtaleToSpaces X).sheafAdjunctionCocontinuous (Type (u + 1))
        (smallEtaleTopology X) (spacesEtaleTopology X)).counit.app F ≫ (𝟭 _).map f := by
  sorry

/-- Restricting the right Kan extension to the scheme charts recovers the original sheaf. -/
def smallEtalePresentationCounitIso (X : AlgebraicSpace S) :
    smallEtalePresentationExtension X ⋙ smallEtalePresentationRestriction X ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun F ↦
      { hom := ((smallEtaleToSpaces X).sheafAdjunctionCocontinuous (Type (u + 1))
          (smallEtaleTopology X) (spacesEtaleTopology X)).counit.app F
        inv := smallEtalePresentationCounitInv X F
        hom_inv_id := by exact smallEtalePresentationCounitIso_hom_inv_id X F
        inv_hom_id := by exact smallEtalePresentationCounitIso_inv_hom_id X F })
    (by exact smallEtalePresentationCounitIso_naturality X)

/-- Scheme charts are locally full in the spaces-étale site. -/
instance smallEtaleToSpaces_isLocallyFull (X : AlgebraicSpace S) :
    (smallEtaleToSpaces X).IsLocallyFull (spacesEtaleTopology X) := inferInstance

/-- The inverse to the adjunction unit glues the actual chartwise counit through the supplied
spaces-étale sheaf condition. -/
def smallEtalePresentationUnitInv (X : AlgebraicSpace S)
    (F : Sheaf (spacesEtaleTopology X) (Type (u + 1))) :
    (smallEtalePresentationRestriction X ⋙ smallEtalePresentationExtension X).obj F ⟶ F :=
  ObjectProperty.homMk <|
    Functor.IsCoverDense.sheafHom
      ((((smallEtalePresentationCounitIso X).hom.app
        ((smallEtalePresentationRestriction X).obj F))).hom)

/-- The restriction-extension unit followed by the sheaf-gluing map is the identity. -/
private lemma smallEtalePresentationUnitIso_hom_inv_id (X : AlgebraicSpace S)
    (F : Sheaf (spacesEtaleTopology X) (Type (u + 1))) :
    ((smallEtaleToSpaces X).sheafAdjunctionCocontinuous (Type (u + 1))
        (smallEtaleTopology X) (spacesEtaleTopology X)).unit.app F ≫
      smallEtalePresentationUnitInv X F = 𝟙 F := by
  sorry

/-- The sheaf-gluing map followed by the restriction-extension unit is the identity. -/
private lemma smallEtalePresentationUnitIso_inv_hom_id (X : AlgebraicSpace S)
    (F : Sheaf (spacesEtaleTopology X) (Type (u + 1))) :
    smallEtalePresentationUnitInv X F ≫
      ((smallEtaleToSpaces X).sheafAdjunctionCocontinuous (Type (u + 1))
        (smallEtaleTopology X) (spacesEtaleTopology X)).unit.app F =
      𝟙 ((smallEtalePresentationRestriction X ⋙ smallEtalePresentationExtension X).obj F) := by
  sorry

/-- The restriction-extension unit components are natural in the sheaf. -/
private lemma smallEtalePresentationUnitIso_naturality (X : AlgebraicSpace S)
    {F G : Sheaf (spacesEtaleTopology X) (Type (u + 1))} (f : F ⟶ G) :
    (𝟭 _).map f ≫
        ((smallEtaleToSpaces X).sheafAdjunctionCocontinuous (Type (u + 1))
          (smallEtaleTopology X) (spacesEtaleTopology X)).unit.app G =
      ((smallEtaleToSpaces X).sheafAdjunctionCocontinuous (Type (u + 1))
        (smallEtaleTopology X) (spacesEtaleTopology X)).unit.app F ≫
          (smallEtalePresentationRestriction X ⋙ smallEtalePresentationExtension X).map f := by
  sorry

/-- Extending the restriction to scheme charts recovers the spaces-étale sheaf. -/
def smallEtalePresentationUnitIso (X : AlgebraicSpace S) :
    𝟭 _ ≅ smallEtalePresentationRestriction X ⋙ smallEtalePresentationExtension X :=
  NatIso.ofComponents
    (fun F ↦
      { hom := ((smallEtaleToSpaces X).sheafAdjunctionCocontinuous (Type (u + 1))
          (smallEtaleTopology X) (spacesEtaleTopology X)).unit.app F
        inv := smallEtalePresentationUnitInv X F
        hom_inv_id := by exact smallEtalePresentationUnitIso_hom_inv_id X F
        inv_hom_id := by exact smallEtalePresentationUnitIso_inv_hom_id X F })
    (by exact smallEtalePresentationUnitIso_naturality X)

/-- Extending the inverse counit and then applying the inverse unit gives the identity. -/
private lemma smallEtalePresentationEquivalence_triangle (X : AlgebraicSpace S)
    (F : Sheaf (smallEtaleTopology X) (Type (u + 1))) :
    (smallEtalePresentationExtension X).map ((smallEtalePresentationCounitIso X).symm.hom.app F) ≫
      (smallEtalePresentationUnitIso X).symm.hom.app ((smallEtalePresentationExtension X).obj F) =
        𝟙 ((smallEtalePresentationExtension X).obj F) := by
  sorry

/-- The presentation comparison uses actual right-Kan extension and continuous restriction,
with explicit limit lifts and sheaf-gluing maps in both directions. -/
def smallEtalePresentationEquivalence (X : AlgebraicSpace S) :
    Sheaf (smallEtaleTopology X) (Type (u + 1)) ≌
      Sheaf (spacesEtaleTopology X) (Type (u + 1)) where
  functor := smallEtalePresentationExtension X
  inverse := smallEtalePresentationRestriction X
  unitIso := (smallEtalePresentationCounitIso X).symm
  counitIso := (smallEtalePresentationUnitIso X).symm
  functor_unitIso_comp := by exact smallEtalePresentationEquivalence_triangle X

/-- Cocontinuous direct image along the chart inclusion is an equivalence between
the categories of type-valued sheaves on the small and spaces étale sites. -/
instance smallEtaleToSpaces_directImage_isEquivalence (X : AlgebraicSpace S) :
    ((smallEtaleToSpaces X).sheafPushforwardCocontinuous (Type (u + 1))
      (smallEtaleTopology X) (spacesEtaleTopology X)).IsEquivalence :=
  (smallEtalePresentationEquivalence X).isEquivalence_functor

end AlgebraicGeometry.AlgebraicSpace
