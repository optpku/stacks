module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme.Thickening.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Immersion
public import Mathlib.AlgebraicGeometry.Gluing

/-!
# Restriction of affine representatives of a general thickening

The open over `U ⊆ T` is the concrete open subfunctor of `Y` with point set
`|j|(U)`. Restrictions are the subtype inclusions, conjugated by the specified
absolute-affinization comparisons of `ThickeningAffine`. In particular no
representing object is selected from an essential-surjectivity assertion.

The affine-open diagram supplies an actual glued scheme over the original base.
Its comparison with `Y` is obtained by sheaf descent on affine refinements;
both inverse laws and the chart calculation laws are proved below.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsScheme.ThickeningGluing

private theorem ofOverMap_comp {S : Scheme.{u}} {A B C : Over S}
    (a : A ⟶ B) (b : B ⟶ C) : ofOverMap (a ≫ b) = ofOverMap a ≫ ofOverMap b :=
  (ofOverFunctor S).map_comp a b

private theorem section_precomp {S : Scheme.{u}} {A B : Over S}
    {Z : AlgebraicSpace S} (a : A ⟶ B) (f : ofOver B ⟶ Z) :
    yonedaEquiv (ofOverMap a ≫ f) = Z.functorOfPoints.map a.op (yonedaEquiv f) := by
  change yonedaEquiv (yoneda.map a ≫ (f : yoneda.obj B ⟶ Z.functorOfPoints)) = _
  exact (yonedaEquiv_naturality f a).symm

private theorem section_postcomp {S : Scheme.{u}} {A B : Over S}
    {Z : AlgebraicSpace S} (a : A ⟶ B) (f : ofOver B ⟶ Z) :
    yonedaEquiv (ofOverMap a ≫ f) = f.app (op A) a := by
  change yonedaEquiv (yoneda.map a ≫ (f : yoneda.obj B ⟶ Z.functorOfPoints)) = _
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  rfl

/-- A jointly surjective family of open immersions over the base is an fppf cover. -/
private theorem openFamily_mem {S : Scheme.{u}} {W : Over S} {I : Type*}
    {V : I → Over S} (a : ∀ i, V i ⟶ W)
    (ho : ∀ i, AlgebraicGeometry.IsOpenImmersion (a i).left)
    (hc : ∀ x : W.left, ∃ i z, (a i).left z = x) :
    Sieve.ofArrows V a ∈ (Scheme.fppfTopology.over S) W := by
  rw [Scheme.fppfTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  let C : W.left.OpenCover := Scheme.Cover.mkOfCovers I
    (fun i ↦ (V i).left) (fun i ↦ (a i).left) hc ho
  exact (Precoverage.toGrothendieck_mono
    Scheme.zariskiPrecoverage_le_fppfPrecoverage) _ C.mem_grothendieckTopology

/-- Separation on a specified scheme cover, expressed as equality of maps of spaces. -/
private theorem sheaf_hom_ext {S : Scheme.{u}} (Z : AlgebraicSpace S)
    {W : Over S} {I : Type*} {V : I → Over S} (a : ∀ i, V i ⟶ W)
    (hc : Sieve.ofArrows V a ∈ (Scheme.fppfTopology.over S) W)
    {f g : ofOver W ⟶ Z}
    (h : ∀ i, ofOverMap (a i) ≫ f = ofOverMap (a i) ≫ g) : f = g := by
  apply (yonedaEquiv (X := W) (F := Z.functorOfPoints)).injective
  have he : (TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ yonedaEquiv f)) =
      TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ yonedaEquiv g) := by
    apply Z.isSheaf.hom_ext_ofArrows a hc
    intro i
    ext x
    change Z.functorOfPoints.map (a i).op (yonedaEquiv f) =
      Z.functorOfPoints.map (a i).op (yonedaEquiv g)
    exact (section_precomp (Z := Z) (a i) f).symm.trans
      ((congrArg (yonedaEquiv (X := V i) (F := Z.functorOfPoints)) (h i)).trans
        (section_precomp (Z := Z) (a i) g))
  exact ConcreteCategory.congr_hom he PUnit.unit

/-- Descent into an algebraic space along an actual scheme cover. -/
private theorem sheaf_hom_glue {S : Scheme.{u}} (Z : AlgebraicSpace S)
    {W : Over S} {I : Type*} {V : I → Over S} (a : ∀ i, V i ⟶ W)
    (hc : Sieve.ofArrows V a ∈ (Scheme.fppfTopology.over S) W)
    (q : ∀ i, ofOver (V i) ⟶ Z)
    (hq : ∀ {B : Over S} {i k : I} (b : B ⟶ V i) (c : B ⟶ V k),
      b ≫ a i = c ≫ a k → ofOverMap b ≫ q i = ofOverMap c ≫ q k) :
    ∃ f : ofOver W ⟶ Z, ∀ i, ofOverMap (a i) ≫ f = q i := by
  obtain ⟨s, hs, _⟩ := Z.isSheaf.existsUnique_amalgamation_ofArrows a hc
    (fun i ↦ TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ yonedaEquiv (q i))) (by
      intro B i k b c h
      ext x
      change Z.functorOfPoints.map b.op (yonedaEquiv (q i)) =
        Z.functorOfPoints.map c.op (yonedaEquiv (q k))
      exact (section_precomp (Z := Z) b (q i)).symm.trans
        ((congrArg (yonedaEquiv (X := B) (F := Z.functorOfPoints)) (hq b c h)).trans
          (section_precomp (Z := Z) c (q k))))
  refine ⟨yonedaEquiv.symm (s PUnit.unit), fun i ↦ ?_⟩
  apply (yonedaEquiv (X := V i) (F := Z.functorOfPoints)).injective
  calc
    yonedaEquiv (ofOverMap (a i) ≫ yonedaEquiv.symm (s PUnit.unit)) =
        Z.functorOfPoints.map (a i).op (yonedaEquiv (yonedaEquiv.symm (s PUnit.unit))) :=
      section_precomp (Z := Z) (a i) _
    _ = Z.functorOfPoints.map (a i).op (s PUnit.unit) := by rw [Equiv.apply_symm_apply]
    _ = yonedaEquiv (q i) := ConcreteCategory.congr_hom (hs i) PUnit.unit

/-- The concrete scheme fibre product with its inherited map to the base. -/
private def fiberOver {S : Scheme.{u}} {A B C : Over S} (a : A ⟶ C) (b : B ⟶ C) :
    Over S := Over.mk (pullback.fst a.left b.left ≫ A.hom)

private def fiberFst {S : Scheme.{u}} {A B C : Over S} (a : A ⟶ C) (b : B ⟶ C) :
    fiberOver a b ⟶ A := Over.homMk (pullback.fst _ _) rfl

private def fiberSnd {S : Scheme.{u}} {A B C : Over S} (a : A ⟶ C) (b : B ⟶ C) :
    fiberOver a b ⟶ B := Over.homMk (pullback.snd _ _) (by
  change pullback.snd _ _ ≫ B.hom = pullback.fst _ _ ≫ A.hom
  rw [← b.w, ← Category.assoc, ← pullback.condition, Category.assoc, a.w])

private theorem fiber_condition {S : Scheme.{u}} {A B C : Over S}
    (a : A ⟶ C) (b : B ⟶ C) : fiberFst a b ≫ a = fiberSnd a b ≫ b := by
  apply Over.OverMorphism.ext
  exact pullback.condition

variable {S : Scheme.{u}} (T : Over S) {Y : AlgebraicSpace S}
variable (j : ofOver T ⟶ Y) [hj : IsThickening j]
include hj

/-- A thickening identifies the opens of its source and target; this formulation
only asks for openness of the image and does not choose an inverse on points. -/
theorem image_isOpen (U : T.left.Opens) :
    IsOpen (Points.mapOfOver j '' (U : Set T.left)) := by
  have he := (IsImmersion.isEmbedding_points j).isOpenEmbedding_of_surjective
    (Surjective.map_surjective (f := j))
  change IsOpen ((Points.map j ∘ ofOver.pointsEquiv T) '' (U : Set T.left))
  rw [Set.image_comp]
  exact he.isOpenMap _ ((ofOver.pointsHomeomorph T).isOpenMap _ U.isOpen)

/-- The target open is specified by the image of the given source open. -/
def targetOpen (U : T.left.Opens) : Opens (Points Y) :=
  ⟨Points.mapOfOver j '' (U : Set T.left), image_isOpen T j U⟩

/-- The specified target open pulls back to the original source open on points. -/
@[simp]
theorem preimage_targetOpen (U : T.left.Opens) :
    Points.mapOfOver j ⁻¹' (targetOpen T j U : Set (Points Y)) = (U : Set T.left) := by
  have hi : Function.Injective (Points.mapOfOver j) :=
    (IsImmersion.isEmbedding_points j).injective.comp (ofOver.pointsEquiv T).injective
  exact Set.preimage_image_eq _ hi

/-- The concrete open subspace of the thickened space. -/
def targetSubspace (U : T.left.Opens) : OpenSubspace Y :=
  OpenSubspace.fromOpens (targetOpen T j U)

instance targetSubspace_isOpenImmersion (U : T.left.Opens) :
    AlgebraicSpace.IsOpenImmersion (targetSubspace T j U).ι :=
  (targetSubspace T j U).isOpenImmersion

/-- The restricted source scheme, with its original structural morphism. -/
def sourceOver (U : T.left.Opens) : Over S := Over.mk (U.ι ≫ T.hom)

/-- Inclusion of a source open as a scheme over the base. -/
def sourceInclusion (U : T.left.Opens) : sourceOver T U ⟶ T :=
  Over.homMk U.ι rfl

/-- The original map on a source open lands in the specified target open. -/
theorem restrictedMap_range (U : T.left.Opens) :
    Set.range (Points.map (ofOverMap (sourceInclusion T U) ≫ j)) ⊆ targetOpen T j U := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨x, rfl⟩ := (ofOver.pointsEquiv (sourceOver T U)).surjective x
  refine ⟨U.ι x, x.property, ?_⟩
  change Points.map j (ofOver.pointsEquiv T (U.ι x)) = _
  rw [Points.map_comp]
  exact congrArg (Points.map j) (ofOver.pointsEquiv_naturality (sourceInclusion T U) x)

/-- The restricted thickening retains the original section at every test scheme. -/
def restrictedMap (U : T.left.Opens) :
    ofOver (sourceOver T U) ⟶ (targetSubspace T j U).X :=
  OpenSubspace.Construction.lift (ofOverMap (sourceInclusion T U) ≫ j)
    (restrictedMap_range T j U)

@[reassoc]
theorem restrictedMap_comp (U : T.left.Opens) :
    restrictedMap T j U ≫ (targetSubspace T j U).ι =
      ofOverMap (sourceInclusion T U) ≫ j :=
  OpenSubspace.Construction.lift_ι _ _

/-- A scheme test landing in the target open has its source image in `U`. -/
theorem sourceMap_range {V : Over S} (f : V ⟶ T) (U : T.left.Opens)
    (h : Set.range (Points.map (ofOverMap f ≫ j)) ⊆ targetOpen T j U) :
    Set.range f.left ⊆ (U : Set T.left) := by
  rintro _ ⟨x, rfl⟩
  have hx := h ⟨ofOver.pointsEquiv V x, rfl⟩
  have he : Points.mapOfOver j (f.left x) ∈ (targetOpen T j U : Set (Points Y)) := by
    change Points.map j (ofOver.pointsEquiv T (f.left x)) ∈ _
    rw [ofOver.pointsEquiv_naturality]
    simpa only [Points.map_comp] using hx
  change f.left x ∈ Points.mapOfOver j ⁻¹' (targetOpen T j U : Set (Points Y)) at he
  rwa [preimage_targetOpen] at he

/-- The source leg of the restriction's pullback lift, constructed by the
scheme open-immersion lift, without selecting a factorization. -/
def sourceLift {V : Over S} (f : V ⟶ T) (U : T.left.Opens)
    (h : Set.range (Points.map (ofOverMap f ≫ j)) ⊆ targetOpen T j U) :
    V ⟶ sourceOver T U :=
  Over.homMk (AlgebraicGeometry.IsOpenImmersion.lift U.ι f.left
    (by
      rintro y hy
      exact ⟨⟨y, sourceMap_range T j f U h hy⟩, rfl⟩)) (by
      change _ ≫ (U.ι ≫ T.hom) = V.hom
      rw [← Category.assoc, AlgebraicGeometry.IsOpenImmersion.lift_fac]
      exact f.w)

@[reassoc]
theorem sourceLift_comp {V : Over S} (f : V ⟶ T) (U : T.left.Opens)
    (h : Set.range (Points.map (ofOverMap f ≫ j)) ⊆ targetOpen T j U) :
    sourceLift T j f U h ≫ sourceInclusion T U = f := by
  apply Over.OverMorphism.ext
  exact AlgebraicGeometry.IsOpenImmersion.lift_fac U.ι f.left _

/-- Sectionwise range calculation for the concrete target subfunctor. -/
theorem testSection_range (U : T.left.Opens) (V : (Over S)ᵒᵖ)
    (a : V.unop ⟶ T) (b : (targetSubspace T j U).X.functorOfPoints.obj V)
    (h : j.app V a = (targetSubspace T j U).ι.app V b) :
    Set.range (Points.map (ofOverMap a ≫ j)) ⊆ targetOpen T j U := by
  cases V
  have hb : j.app _ a ∈ (OpenSubspace.Construction.subfunctor Y
      (targetOpen T j U)).obj _ := by
    rw [h]
    exact b.property
  change Set.range (Points.map (X := ofOver _) (Y := Y) (yonedaEquiv.symm (j.app _ a) : ofOver _ ⟶ Y)) ⊆ _ at hb
  have he : (yonedaEquiv.symm (j.app _ a) : ofOver _ ⟶ Y) = ofOverMap a ≫ j := by
    change yonedaEquiv.symm (j.app _ a) = yoneda.map a ≫ j
    apply yonedaEquiv.injective
    simp only [Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    rfl
  rwa [he] at hb

set_option maxHeartbeats 1500000 in
/-- The restriction square is Cartesian on functors of points. Its universal
lift is the scheme open-immersion lift on every test scheme. -/
theorem restrictedMap_isPullback (U : T.left.Opens) :
    IsPullback (C := (Over S)ᵒᵖ ⥤ Type u)
      (ofOverMap (sourceInclusion T U)) (restrictedMap T j U) j
      (targetSubspace T j U).ι := by
  haveI : Mono (sourceInclusion T U) := by
    dsimp only [sourceInclusion]
    infer_instance
  haveI : Mono (C := (Over S)ᵒᵖ ⥤ Type u) (ofOverMap (sourceInclusion T U)) := by
    change Mono (yoneda.map (sourceInclusion T U))
    infer_instance
  haveI : Mono (C := (Over S)ᵒᵖ ⥤ Type u) (targetSubspace T j U).ι := by
    change Mono (OpenSubspace.Construction.subfunctor Y (targetOpen T j U)).ι
    infer_instance
  apply IsPullback.of_isLimit (C := (Over S)ᵒᵖ ⥤ Type u) (c := PullbackCone.mk
    (ofOverMap (sourceInclusion T U)) (restrictedMap T j U)
    (restrictedMap_comp T j U).symm)
  refine PullbackCone.IsLimit.mk (C := (Over S)ᵒᵖ ⥤ Type u) _ (fun c ↦ ?_) ?_ ?_ ?_
  · exact {
      app V := TypeCat.ofHom fun s ↦ sourceLift T j (c.fst.app V s) U
        (testSection_range T j U V _ _ (ConcreteCategory.congr_hom (NatTrans.congr_app c.condition V) s))
      naturality := by
        intro V W q
        ext s
        apply (cancel_mono (sourceInclusion T U)).mp
        have hV := testSection_range T j U V (c.fst.app V s) (c.snd.app V s)
          (ConcreteCategory.congr_hom (NatTrans.congr_app c.condition V) s)
        have hW := testSection_range T j U W (c.fst.app W (c.pt.map q s))
          (c.snd.app W (c.pt.map q s))
          (ConcreteCategory.congr_hom (NatTrans.congr_app c.condition W) (c.pt.map q s))
        change sourceLift T j (c.fst.app W (c.pt.map q s)) U hW ≫ _ =
          (q.unop ≫ sourceLift T j (c.fst.app V s) U hV) ≫ _
        rw [Category.assoc, sourceLift_comp, sourceLift_comp]
        exact c.fst.naturality_apply q s }
  · intro c
    ext V s
    exact sourceLift_comp T j (c.fst.app V s) U
      (testSection_range T j U V _ _
        (ConcreteCategory.congr_hom (NatTrans.congr_app c.condition V) s))
  · intro c
    apply (cancel_mono (C := (Over S)ᵒᵖ ⥤ Type u) (targetSubspace T j U).ι).mp
    ext V s
    have h := testSection_range T j U V (c.fst.app V s) (c.snd.app V s)
      (ConcreteCategory.congr_hom (NatTrans.congr_app c.condition V) s)
    change j.app V (sourceLift T j (c.fst.app V s) U h ≫ sourceInclusion T U) =
      (targetSubspace T j U).ι.app V (c.snd.app V s)
    rw [sourceLift_comp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app c.condition V) s
  · intro c m hm₁ hm₂
    apply (cancel_mono (C := (Over S)ᵒᵖ ⥤ Type u) (ofOverMap (sourceInclusion T U))).mp
    rw [hm₁]
    ext V s
    exact (sourceLift_comp T j (c.fst.app V s) U
      (testSection_range T j U V _ _
        (ConcreteCategory.congr_hom (NatTrans.congr_app c.condition V) s))).symm

/- The pullback calculation for the concrete open subfunctor is the only
   scheme-theoretic input needed below.  The statement is deliberately kept
   as a named proposition: it records the square used to descend the closed
   immersion, rather than selecting an open by essential surjectivity. -/
theorem restrictedMap_closed_pullback_obligation (U : T.left.Opens) :
    (MorphismProperty.over (@AlgebraicGeometry.IsClosedImmersion :
      MorphismProperty Scheme.{u})).presheaf (restrictedMap T j U) := by
  let P : MorphismProperty (Over S) :=
    MorphismProperty.over (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})
  letI : P.presheaf.IsStableUnderBaseChange := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) P
  exact P.presheaf.of_isPullback (restrictedMap_isPullback T j U)
    (AlgebraicSpace.IsClosedImmersion.presheaf (f := j))

/- The point-surjectivity half of the same Cartesian restriction calculation. -/
theorem restrictedMap_surjective_obligation (U : T.left.Opens) :
    AlgebraicSpace.Surjective (restrictedMap T j U) := by
  constructor
  intro y
  have hy : Points.map (targetSubspace T j U).ι y ∈ (targetOpen T j U : Set (Points Y)) := by
    rw [← OpenSubspace.Construction.inclusion_range Y (targetOpen T j U)]
    exact ⟨y, rfl⟩
  obtain ⟨x, hx, hxy⟩ := hy
  refine ⟨ofOver.pointsEquiv (sourceOver T U) ⟨x, hx⟩, ?_⟩
  apply (IsImmersion.isEmbedding_points (targetSubspace T j U).ι).injective
  rw [← Points.map_comp, restrictedMap_comp, Points.map_comp]
  rw [← ofOver.pointsEquiv_naturality (sourceInclusion T U)]
  exact hxy

/-- Restricting to corresponding opens preserves a general thickening.
There is no finite-order or uniform nilpotence hypothesis. -/
theorem restrictedMap_isThickening (U : T.left.Opens) :
    IsThickening (restrictedMap T j U) := by
  have hc : AlgebraicSpace.IsClosedImmersion (restrictedMap T j U) :=
    (AlgebraicSpace.isClosedImmersion_iff _).mpr
      (restrictedMap_closed_pullback_obligation T j U)
  have hs : AlgebraicSpace.Surjective (restrictedMap T j U) :=
    restrictedMap_surjective_obligation T j U
  exact { toIsClosedImmersion := hc, toSurjective := hs }

attribute [local instance] restrictedMap_isThickening

/-- Inclusion of source opens gives inclusion of their specified target opens. -/
theorem targetOpen_mono {U V : T.left.Opens} (h : U ≤ V) :
    targetOpen T j U ≤ targetOpen T j V := Set.image_mono h

/-- The inclusion of a target open lands in every larger target open. -/
theorem inclusion_range {U V : T.left.Opens} (h : U ≤ V) :
    Set.range (Points.map (targetSubspace T j U).ι) ⊆ targetOpen T j V := by
  change Set.range (Points.map (OpenSubspace.Construction.ι Y (targetOpen T j U))) ⊆ _
  rw [OpenSubspace.Construction.inclusion_range]
  exact targetOpen_mono T j h

/-- Actual restriction between target opens: each section is unchanged. -/
def openMap {U V : T.left.Opens} (h : U ≤ V) :
    (targetSubspace T j U).X ⟶ (targetSubspace T j V).X :=
  OpenSubspace.Construction.lift (targetSubspace T j U).ι (inclusion_range T j h)

@[reassoc]
theorem openMap_comp_inclusion {U V : T.left.Opens} (h : U ≤ V) :
    openMap T j h ≫ (targetSubspace T j V).ι = (targetSubspace T j U).ι :=
  OpenSubspace.Construction.lift_ι _ _

/-- Restriction preserves identities. -/
@[simp]
theorem openMap_refl (U : T.left.Opens) : openMap T j (le_refl U) = 𝟙 _ := by
  apply (cancel_mono (targetSubspace T j U).ι).mp
  rw [openMap_comp_inclusion, Category.id_comp]

/-- The overlap comparison satisfies the cocycle law on nested opens. -/
@[reassoc]
theorem openMap_trans {U V W : T.left.Opens} (h : U ≤ V) (k : V ≤ W) :
    openMap T j h ≫ openMap T j k = openMap T j (h.trans k) := by
  apply (cancel_mono (targetSubspace T j W).ι).mp
  rw [Category.assoc, openMap_comp_inclusion, openMap_comp_inclusion,
    openMap_comp_inclusion]

omit hj in
instance sourceOver_isAffine (U : T.left.affineOpens) :
    AlgebraicGeometry.IsAffine (sourceOver T U.1).left := U.property

/-- Affine representatives use the existing explicit spectrum construction. -/
def chart (U : T.left.affineOpens) : Over S :=
  ThickeningAffine.representative (sourceOver T U.1) (restrictedMap T j U.1)

/-- The corresponding opens cover `Y`, since a thickening is surjective on points. -/
theorem targetOpen_cover (y : Points Y) :
    ∃ U : T.left.affineOpens, y ∈ targetOpen T j U.1 := by
  obtain ⟨x, rfl⟩ := Surjective.map_surjective (f := j) y
  obtain ⟨x, rfl⟩ := (ofOver.pointsEquiv T).surjective x
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := T.left) (U := ⊤) (x := x) (by trivial)
  exact ⟨⟨U, hU⟩, x, hx, rfl⟩

/-- The specified affine comparison into its target open. -/
def chartToOpen (U : T.left.affineOpens) :
    ofOver (chart T j U) ⟶ (targetSubspace T j U.1).X :=
  ThickeningAffine.fromRepresentative (sourceOver T U.1) (restrictedMap T j U.1)

/-- The inverse of the specified comparison, as supplied by the affine owner. -/
def openToChart (U : T.left.affineOpens) :
    (targetSubspace T j U.1).X ⟶ ofOver (chart T j U) :=
  ThickeningAffine.toRepresentative (sourceOver T U.1) (restrictedMap T j U.1)

@[simp, reassoc (attr := simp)]
theorem chartToOpen_openToChart (U : T.left.affineOpens) :
    chartToOpen T j U ≫ openToChart T j U = 𝟙 _ :=
  ThickeningAffine.from_to _ _

@[simp, reassoc (attr := simp)]
theorem openToChart_chartToOpen (U : T.left.affineOpens) :
    openToChart T j U ≫ chartToOpen T j U = 𝟙 _ :=
  ThickeningAffine.to_from _ _

/-- The restriction map between affine representatives, recovered by Yoneda. -/
def chartMap {U V : T.left.affineOpens} (h : U ≤ V) : chart T j U ⟶ chart T j V :=
  ofOverPreimage (chartToOpen T j U ≫ openMap T j h ≫ openToChart T j V)

/-- Restriction commutes with the specified affine comparisons. -/
@[reassoc]
theorem chartMap_comp (U V : T.left.affineOpens) (h : U ≤ V) :
    ofOverMap (chartMap T j h) ≫ chartToOpen T j V =
      chartToOpen T j U ≫ openMap T j h := by
  rw [chartMap, ofOverMap_preimage]
  simp only [Category.assoc, openToChart_chartToOpen, Category.comp_id]

@[simp]
theorem chartMap_refl (U : T.left.affineOpens) : chartMap T j (le_refl U) = 𝟙 _ := by
  apply yoneda.map_injective
  change ofOverMap (chartMap T j (le_refl U)) = ofOverMap (𝟙 (chart T j U))
  rw [chartMap, ofOverMap_preimage, openMap_refl, Category.id_comp,
    chartToOpen_openToChart]
  exact ((ofOverFunctor S).map_id _).symm

/-- Restriction comparisons satisfy the cocycle law on any affine refinement. -/
@[reassoc]
theorem chartMap_trans {U V W : T.left.affineOpens} (h : U ≤ V) (k : V ≤ W) :
    chartMap T j h ≫ chartMap T j k = chartMap T j (h.trans k) := by
  have hm : ofOverMap (chartMap T j h ≫ chartMap T j k) =
      ofOverMap (chartMap T j (h.trans k)) := by
    rw [show ofOverMap (chartMap T j h ≫ chartMap T j k) =
      ofOverMap (chartMap T j h) ≫ ofOverMap (chartMap T j k) from
        (ofOverFunctor S).map_comp _ _]
    rw [chartMap, chartMap, chartMap, ofOverMap_preimage,
      ofOverMap_preimage, ofOverMap_preimage]
    simp only [Category.assoc, openToChart_chartToOpen_assoc]
    rw [← Category.assoc (openMap T j h), openMap_trans]
  exact yoneda.map_injective hm

/-- The chart map to the ambient space uses the specified comparison and inclusion. -/
def chartToTarget (U : T.left.affineOpens) : ofOver (chart T j U) ⟶ Y :=
  chartToOpen T j U ≫ (targetSubspace T j U.1).ι

@[reassoc]
theorem chartMap_comp_target {U V : T.left.affineOpens} (h : U ≤ V) :
    ofOverMap (chartMap T j h) ≫ chartToTarget T j V = chartToTarget T j U := by
  rw [chartToTarget, ← Category.assoc, chartMap_comp, Category.assoc,
    openMap_comp_inclusion]
  rfl

/-- The explicit map from a chart's scheme points into the target point space. -/
def chartPoint (U : T.left.affineOpens) : (chart T j U).left → Points Y :=
  Points.mapOfOver (chartToTarget T j U)

/-- A chart embeds on points, by the inverse comparison and the open inclusion. -/
theorem chartPoint_injective (U : T.left.affineOpens) :
    Function.Injective (chartPoint T j U) := by
  intro x y h
  have hi := (IsImmersion.isEmbedding_points (targetSubspace T j U.1).ι).injective
  have he : Points.map (chartToOpen T j U) (ofOver.pointsEquiv (chart T j U) x) =
      Points.map (chartToOpen T j U) (ofOver.pointsEquiv (chart T j U) y) := by
    apply hi
    simpa only [chartPoint, Points.mapOfOver, chartToTarget, Points.map_comp] using h
  have he' := congrArg (Points.map (openToChart T j U)) he
  apply (ofOver.pointsEquiv (chart T j U)).injective
  simpa only [← Points.map_comp, chartToOpen_openToChart, Points.map_id] using he'

/-- The chart occupies exactly the specified target open. -/
theorem chartPoint_range (U : T.left.affineOpens) :
    Set.range (chartPoint T j U) = targetOpen T j U.1 := by
  have hr : Set.range (Points.map (targetSubspace T j U.1).ι) = targetOpen T j U.1 :=
    OpenSubspace.Construction.inclusion_range Y (targetOpen T j U.1)
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    rw [← hr]
    refine ⟨Points.map (chartToOpen T j U) (ofOver.pointsEquiv (chart T j U) x), ?_⟩
    exact (Points.map_comp (chartToOpen T j U) (targetSubspace T j U.1).ι
      (ofOver.pointsEquiv (chart T j U) x)).symm
  · intro y hy
    rw [← hr] at hy
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨x, hx⟩ := (ofOver.pointsEquiv (chart T j U)).surjective
      (Points.map (openToChart T j U) z)
    refine ⟨x, ?_⟩
    change Points.map (chartToOpen T j U ≫ (targetSubspace T j U.1).ι)
      (ofOver.pointsEquiv (chart T j U) x) = _
    rw [hx, Points.map_comp]
    apply congrArg (Points.map (targetSubspace T j U.1).ι)
    rw [← Points.map_comp, openToChart_chartToOpen, Points.map_id]

/-- Chart restrictions retain the same point of the target. -/
theorem chartMap_point {U V : T.left.affineOpens} (h : U ≤ V)
    (x : (chart T j U).left) :
    chartPoint T j V ((chartMap T j h).left x) = chartPoint T j U x := by
  change Points.map (chartToTarget T j V)
    (ofOver.pointsEquiv (chart T j V) ((chartMap T j h).left x)) = _
  rw [ofOver.pointsEquiv_naturality, ← Points.map_comp, chartMap_comp_target]
  rfl

/-- The concrete affine charts cover every point of the target. -/
theorem chartPoint_cover (y : Points Y) :
    ∃ (U : T.left.affineOpens) (x : (chart T j U).left), chartPoint T j U x = y := by
  obtain ⟨U, hy⟩ := targetOpen_cover T j y
  have hyr : y ∈ Set.range (chartPoint T j U) := by
    rw [chartPoint_range T j U]
    exact hy
  obtain ⟨x, hx⟩ := hyr
  exact ⟨U, x, hx⟩

/-- The diagram over all affine opens, without a chosen cover or chosen overlaps. -/
def affineDiagram : T.left.affineOpens ⥤ Over S where
  obj U := chart T j U
  map f := chartMap T j (leOfHom f)
  map_id U := chartMap_refl T j U
  map_comp f g := (chartMap_trans T j (leOfHom f) (leOfHom g)).symm

/-- The underlying scheme diagram. -/
def schemeDiagram : T.left.affineOpens ⥤ Scheme := affineDiagram T j ⋙ Over.forget S

/-- The presheaf comparison has the specified forward and backward maps. -/
def chartComparison (U : T.left.affineOpens) :
    (ofOver (chart T j U)).functorOfPoints ≅ (targetSubspace T j U.1).X.functorOfPoints where
  hom := chartToOpen T j U
  inv := openToChart T j U
  hom_inv_id := chartToOpen_openToChart T j U
  inv_hom_id := openToChart_chartToOpen T j U

/-- Restriction of the affine realization is an open immersion. -/
theorem chartMap_isOpenImmersion {U V : T.left.affineOpens} (h : U ≤ V) :
    AlgebraicGeometry.IsOpenImmersion (chartMap T j h).left := by
  let Q : MorphismProperty (Over S) :=
    (@AlgebraicGeometry.IsOpenImmersion : MorphismProperty Scheme.{u}).inverseImage
      (Over.forget S)
  let P : MorphismProperty ((Over S)ᵒᵖ ⥤ Type u) := Q.presheaf
  have ho : P (openMap T j h) :=
    (AlgebraicSpace.IsOpenImmersion.of_comp (targetSubspace T j U.1).ι
      (targetSubspace T j V.1).ι (openMap T j h)
      (openMap_comp_inclusion T j h)).presheaf
  haveI : IsIso (C := (Over S)ᵒᵖ ⥤ Type u) (chartComparison T j U).hom :=
    (chartComparison T j U).isIso_hom
  haveI : IsIso (C := (Over S)ᵒᵖ ⥤ Type u) (chartComparison T j V).inv :=
    (chartComparison T j V).isIso_inv
  have hc : P (ofOverMap (chartMap T j h)) := by
    rw [chartMap, ofOverMap_preimage]
    exact P.comp_mem (chartComparison T j U).hom _
      (P.of_isIso (chartComparison T j U).hom)
      (P.comp_mem _ (chartComparison T j V).inv ho
        (P.of_isIso (chartComparison T j V).inv))
  exact MorphismProperty.of_relative_map (F := yoneda) (P := Q)
    (f := chartMap T j h) hc

instance diagram_map_isOpenImmersion {U V : T.left.affineOpens} (f : U ⟶ V) :
    AlgebraicGeometry.IsOpenImmersion ((schemeDiagram T j).map f) :=
  chartMap_isOpenImmersion T j (leOfHom f)

/-- Affine refinements of intersections make the restriction diagram locally directed. -/
theorem schemeDiagram_isLocallyDirected :
    (schemeDiagram T j ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro U V W f g x y hxy
  change (chart T j U).left at x
  change (chart T j V).left at y
  change (chartMap T j (leOfHom f)).left x = (chartMap T j (leOfHom g)).left y at hxy
  have he : chartPoint T j U x = chartPoint T j V y := by
    rw [← chartMap_point T j (leOfHom f), ← chartMap_point T j (leOfHom g)]
    exact congrArg (chartPoint T j W) hxy
  have hx : chartPoint T j U x ∈ targetOpen T j U.1 := by
    exact (chartPoint_range T j U).le ⟨x, rfl⟩
  have hy : chartPoint T j V y ∈ targetOpen T j V.1 := by
    exact (chartPoint_range T j V).le ⟨y, rfl⟩
  obtain ⟨a, ha, hea⟩ := hx
  obtain ⟨b, hb, heb⟩ := hy
  have hab : a = b := by
    apply (ofOver.pointsEquiv T).injective
    apply (IsImmersion.isEmbedding_points j).injective
    exact hea.trans (he.trans heb.symm)
  subst b
  obtain ⟨L, hL, haL, hLU⟩ := exists_isAffineOpen_mem_and_subset
    (X := T.left) (U := U.1 ⊓ V.1) (x := a) ⟨ha, hb⟩
  let K : T.left.affineOpens := ⟨L, hL⟩
  have hKU : K ≤ U := fun _ hz ↦ (hLU hz).1
  have hKV : K ≤ V := fun _ hz ↦ (hLU hz).2
  have haK : Points.mapOfOver j a ∈ targetOpen T j K.1 := ⟨a, haL, rfl⟩
  have haKr : Points.mapOfOver j a ∈ Set.range (chartPoint T j K) := by
    rw [chartPoint_range T j K]
    exact haK
  obtain ⟨z, hz⟩ := haKr
  refine ⟨K, homOfLE hKU, homOfLE hKV, z, ?_, ?_⟩
  · apply chartPoint_injective T j U
    exact (chartMap_point T j hKU z).trans (hz.trans hea)
  · apply chartPoint_injective T j V
    exact (chartMap_point T j hKV z).trans (hz.trans heb)

attribute [local instance] schemeDiagram_isLocallyDirected

/-- The actual overlap schemes, transition maps and triple-overlap maps of the gluing. -/
def glueData : Scheme.GlueData := Scheme.IsLocallyDirected.glueData (schemeDiagram T j)

/-- Triple-overlap transitions satisfy the cocycle identity. -/
theorem overlap_cocycle (a b c : (glueData T j).J) :
    (glueData T j).t' a b c ≫ (glueData T j).t' b c a ≫
      (glueData T j).t' c a b = 𝟙 _ :=
  (glueData T j).cocycle a b c

/-- The scheme obtained by mathlib's gluing of the actual restriction diagram. -/
def gluedScheme : Scheme := colimit (schemeDiagram T j)

/-- The structural maps of the affine charts form a cocone over the original base. -/
def baseCocone : Cocone (schemeDiagram T j) where
  pt := S
  ι.app U := (chart T j U).hom
  ι.naturality {U V} f := by
    change (chartMap T j (leOfHom f)).left ≫ _ = _ ≫ 𝟙 S
    rw [Over.w, Category.comp_id]

/-- The glued scheme over `S`; its base map is the colimit descent of the chart base maps. -/
def gluedOver : Over S := Over.mk (colimit.desc (schemeDiagram T j) (baseCocone T j))

/-- Each affine representative maps into the glued scheme over the same base. -/
def chartInclusion (U : T.left.affineOpens) : chart T j U ⟶ gluedOver T j :=
  Over.homMk (colimit.ι (schemeDiagram T j) U) (colimit.ι_desc _ _)

/-- The gluing maps obey the restriction calculation law. -/
@[reassoc]
theorem chartMap_chartInclusion {U V : T.left.affineOpens} (h : U ≤ V) :
    chartMap T j h ≫ chartInclusion T j V = chartInclusion T j U := by
  apply Over.OverMorphism.ext
  exact colimit.w (schemeDiagram T j) (homOfLE h)

/-- The open cover of the glued scheme furnished by the actual affine charts. -/
def gluedCover : (gluedOver T j).left.OpenCover :=
  Scheme.IsLocallyDirected.openCover (schemeDiagram T j)

/-- The chart maps cover the actual glued scheme, including the empty case. -/
theorem chartInclusion_jointly_surjective (x : (gluedOver T j).left) :
    ∃ (U : T.left.affineOpens) (y : (chart T j U).left),
      (chartInclusion T j U).left y = x :=
  Scheme.IsLocallyDirected.ι_jointly_surjective (schemeDiagram T j) x

/-- Equality on a generalized overlap is checked on its affine refinements.
The refinement schemes are actual pullbacks of chart restrictions. -/
private theorem refinement_compatible {F Z : AlgebraicSpace S}
    (r : ∀ U, ofOver (chart T j U) ⟶ F)
    (hr : ∀ U, Mono (r U))
    (rw : ∀ {U V} (h : U ≤ V), ofOverMap (chartMap T j h) ≫ r V = r U)
    (q : ∀ U, ofOver (chart T j U) ⟶ Z)
    (qw : ∀ {U V} (h : U ≤ V), ofOverMap (chartMap T j h) ≫ q V = q U)
    {W : Over S} {U V : T.left.affineOpens}
    (a : W ⟶ chart T j U) (b : W ⟶ chart T j V)
    (hab : ofOverMap a ≫ r U = ofOverMap b ≫ r V)
    (hp : ∀ x : W.left, ∃ (K : T.left.affineOpens) (hU : K ≤ U) (hV : K ≤ V)
      (z : (chart T j K).left), (chartMap T j hU).left z = a.left x ∧
        (chartMap T j hV).left z = b.left x) :
    ofOverMap a ≫ q U = ofOverMap b ≫ q V := by
  let L := {K : T.left.affineOpens // K ≤ U ∧ K ≤ V}
  let B : L → Over S := fun k ↦ fiberOver a (chartMap T j k.2.1)
  let α : ∀ k, B k ⟶ W := fun k ↦ fiberFst a (chartMap T j k.2.1)
  let β : ∀ k, B k ⟶ chart T j k.1 := fun k ↦ fiberSnd a (chartMap T j k.2.1)
  have hw (k : L) : α k ≫ a = β k ≫ chartMap T j k.2.1 := by
    apply Over.OverMorphism.ext
    exact pullback.condition
  have hcov : Sieve.ofArrows B α ∈ (Scheme.fppfTopology.over S) W := by
    apply openFamily_mem α
    · intro k
      haveI := chartMap_isOpenImmersion T j k.2.1
      exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
        (pullback.fst a.left (chartMap T j k.2.1).left))
    · intro x
      obtain ⟨K, hU, hV, z, hz, _⟩ := hp x
      obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback x z hz.symm
      exact ⟨⟨K, hU, hV⟩, w, hw⟩
  apply sheaf_hom_ext Z α hcov
  intro k
  haveI := hr V
  have hw' : α k ≫ b = β k ≫ chartMap T j k.2.2 := by
    apply yoneda.map_injective
    change ofOverMap (α k ≫ b) = ofOverMap (β k ≫ chartMap T j k.2.2)
    apply (cancel_mono (r V)).mp
    calc
      ofOverMap (α k ≫ b) ≫ r V = ofOverMap (α k) ≫ (ofOverMap a ≫ r U) := by
        simp only [ofOverMap_comp, Category.assoc] at hab ⊢
        rw [hab]
      _ = ofOverMap (β k ≫ chartMap T j k.2.1) ≫ r U := by
        rw [← hw]
        simp only [ofOverMap_comp, Category.assoc]
      _ = ofOverMap (β k ≫ chartMap T j k.2.2) ≫ r V := by
        simp only [ofOverMap_comp, Category.assoc] at rw ⊢
        rw [rw, rw]
  change ofOverMap (α k) ≫ (ofOverMap a ≫ q U) =
    ofOverMap (α k) ≫ (ofOverMap b ≫ q V)
  have he : ofOverMap (α k ≫ a) ≫ q U = ofOverMap (α k ≫ b) ≫ q V := by
    rw [hw, hw']
    simp only [ofOverMap_comp, Category.assoc] at qw ⊢
    rw [qw, qw]
  simpa only [ofOverMap_comp, Category.assoc] using he

/-- The chart inclusions are monomorphisms on functors of points. -/
instance chartInclusion_mono (U : T.left.affineOpens) :
    Mono (ofOverMap (chartInclusion T j U)) := by
  haveI : AlgebraicGeometry.IsOpenImmersion (chartInclusion T j U).left :=
    inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (colimit.ι (schemeDiagram T j) U))
  haveI : Mono (chartInclusion T j U) := Over.mono_of_mono_left _
  haveI : Mono (yoneda.map (chartInclusion T j U)) := inferInstance
  constructor
  intro Z a b h
  exact (cancel_mono (C := (Over S)ᵒᵖ ⥤ Type u)
    (yoneda.map (chartInclusion T j U))).mp h

/-- The specified maps agree on every actual overlap in the glued scheme. -/
theorem chartToTarget_overlap {W : Over S} {U V : T.left.affineOpens}
    (a : W ⟶ chart T j U) (b : W ⟶ chart T j V)
    (h : a ≫ chartInclusion T j U = b ≫ chartInclusion T j V) :
    ofOverMap a ≫ chartToTarget T j U = ofOverMap b ≫ chartToTarget T j V := by
  apply refinement_compatible T j (fun U ↦ ofOverMap (chartInclusion T j U))
    (fun U ↦ chartInclusion_mono T j U) (fun {U V} h ↦ by
      simpa only [← ofOverMap_comp] using
        congrArg (fun f ↦ ofOverMap f) (chartMap_chartInclusion T j h))
    (chartToTarget T j) (fun {U V} h ↦ chartMap_comp_target T j h) a b
  · simpa only [← ofOverMap_comp] using congrArg (fun f ↦ ofOverMap f) h
  · intro x
    obtain ⟨K, f, g, z, hz₁, hz₂⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (schemeDiagram T j)).mp
        (congrArg (fun f : W ⟶ gluedOver T j ↦ f.left x) h)
    exact ⟨K, leOfHom f, leOfHom g, z, hz₁, hz₂⟩

/-- Descent of the chart maps along the actual open cover of the glued scheme. -/
theorem gluedToTarget_descent_obligation :
    ∃ f : ofOver (gluedOver T j) ⟶ Y,
      ∀ U : T.left.affineOpens,
        ofOverMap (chartInclusion T j U) ≫ f = chartToTarget T j U := by
  apply sheaf_hom_glue Y (chartInclusion T j)
  · apply openFamily_mem
    · intro U
      exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
        (colimit.ι (schemeDiagram T j) U))
    · exact chartInclusion_jointly_surjective T j
  · exact fun {W U V} a b h ↦ chartToTarget_overlap T j a b h

/-- The global comparison is chosen only after descent, with its chart formula proved. -/
def gluedToTarget : ofOver (gluedOver T j) ⟶ Y :=
  (gluedToTarget_descent_obligation T j).choose

@[reassoc]
theorem chartInclusion_gluedToTarget (U : T.left.affineOpens) :
    ofOverMap (chartInclusion T j U) ≫ gluedToTarget T j = chartToTarget T j U :=
  (gluedToTarget_descent_obligation T j).choose_spec U

/-- The chart calculation law uniquely specifies the descended comparison. -/
theorem gluedToTarget_unique (f : ofOver (gluedOver T j) ⟶ Y)
    (hf : ∀ U, ofOverMap (chartInclusion T j U) ≫ f = chartToTarget T j U) :
    f = gluedToTarget T j := by
  apply sheaf_hom_ext Y (chartInclusion T j)
  · apply openFamily_mem
    · intro U
      exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
        (colimit.ι (schemeDiagram T j) U))
    · exact chartInclusion_jointly_surjective T j
  · intro U
    rw [hf, chartInclusion_gluedToTarget]

/-- The specified global comparison reaches every point of the target. -/
theorem gluedToTarget_map_surjective : Function.Surjective (Points.map (gluedToTarget T j)) := by
  intro y
  obtain ⟨U, x, hx⟩ := chartPoint_cover T j y
  refine ⟨Points.map (ofOverMap (chartInclusion T j U))
    (ofOver.pointsEquiv (chart T j U) x), ?_⟩
  rw [← Points.map_comp, chartInclusion_gluedToTarget]
  exact hx

/-- Equal target points admit a common affine refinement of the two charts. -/
theorem target_point_refinement {U V : T.left.affineOpens}
    (x : (chart T j U).left) (y : (chart T j V).left)
    (he : chartPoint T j U x = chartPoint T j V y) :
    ∃ (K : T.left.affineOpens) (hU : K ≤ U) (hV : K ≤ V)
      (z : (chart T j K).left), (chartMap T j hU).left z = x ∧
        (chartMap T j hV).left z = y := by
  have hx := (chartPoint_range T j U).le ⟨x, rfl⟩
  have hy := (chartPoint_range T j V).le ⟨y, rfl⟩
  obtain ⟨a, ha, hea⟩ := hx
  obtain ⟨b, hb, heb⟩ := hy
  have hab : a = b := by
    apply (ofOver.pointsEquiv T).injective
    apply (IsImmersion.isEmbedding_points j).injective
    exact hea.trans (he.trans heb.symm)
  subst b
  obtain ⟨L, hL, haL, hLU⟩ := exists_isAffineOpen_mem_and_subset
    (X := T.left) (U := U.1 ⊓ V.1) (x := a) ⟨ha, hb⟩
  let K : T.left.affineOpens := ⟨L, hL⟩
  have hKU : K ≤ U := fun _ hz ↦ (hLU hz).1
  have hKV : K ≤ V := fun _ hz ↦ (hLU hz).2
  have haKr : Points.mapOfOver j a ∈ Set.range (chartPoint T j K) := by
    rw [chartPoint_range T j K]
    exact ⟨a, haL, rfl⟩
  obtain ⟨z, hz⟩ := haKr
  refine ⟨K, hKU, hKV, z, ?_, ?_⟩
  · apply chartPoint_injective T j U
    exact (chartMap_point T j hKU z).trans (hz.trans hea)
  · apply chartPoint_injective T j V
    exact (chartMap_point T j hKV z).trans (hz.trans heb)

/-- The chart comparisons followed by open inclusion are monomorphisms. -/
instance chartToTarget_mono (U : T.left.affineOpens) :
    Mono (chartToTarget T j U) := by
  let e : ofOver (chart T j U) ≅ (targetSubspace T j U.1).X :=
    { hom := chartToOpen T j U
      inv := openToChart T j U
      hom_inv_id := chartToOpen_openToChart T j U
      inv_hom_id := openToChart_chartToOpen T j U }
  haveI : IsIso (chartToOpen T j U) := e.isIso_hom
  change Mono (chartToOpen T j U ≫ (targetSubspace T j U.1).ι)
  infer_instance

/-- The inverse local maps agree on every overlap of target opens. -/
theorem chartInclusion_overlap {W : Over S} {U V : T.left.affineOpens}
    (a : W ⟶ chart T j U) (b : W ⟶ chart T j V)
    (h : ofOverMap a ≫ chartToTarget T j U = ofOverMap b ≫ chartToTarget T j V) :
    ofOverMap a ≫ ofOverMap (chartInclusion T j U) =
      ofOverMap b ≫ ofOverMap (chartInclusion T j V) := by
  apply refinement_compatible T j (chartToTarget T j) (chartToTarget_mono T j)
    (fun {U V} h ↦ chartMap_comp_target T j h)
    (fun U ↦ ofOverMap (chartInclusion T j U)) (fun {U V} h ↦ by
      simpa only [← ofOverMap_comp] using
        congrArg (fun f ↦ ofOverMap f) (chartMap_chartInclusion T j h)) a b h
  intro x
  apply target_point_refinement T j
  change Points.map (chartToTarget T j U) (ofOver.pointsEquiv (chart T j U) (a.left x)) =
    Points.map (chartToTarget T j V) (ofOver.pointsEquiv (chart T j V) (b.left x))
  rw [ofOver.pointsEquiv_naturality, ofOver.pointsEquiv_naturality,
    ← Points.map_comp, ← Points.map_comp, h]

/-- Pulling the glued chart cover back along a scheme map gives an fppf cover. -/
private theorem pullback_chart_mem {W : Over S} (a : W ⟶ gluedOver T j) :
    Sieve.ofArrows (fun U ↦ fiberOver a (chartInclusion T j U))
      (fun U ↦ fiberFst a (chartInclusion T j U)) ∈ (Scheme.fppfTopology.over S) W := by
  apply openFamily_mem
  · intro U
    exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
      (pullback.fst a.left (colimit.ι (schemeDiagram T j) U)))
  · exact Scheme.Cover.exists_eq ((gluedCover T j).pullback₁ a.left)

/-- The descended comparison is injective on all scheme-valued points. -/
theorem comparison_injective
    (f : ofOver (gluedOver T j) ⟶ Y)
    (hf : ∀ U, ofOverMap (chartInclusion T j U) ≫ f = chartToTarget T j U)
    {W : Over S} (a b : W ⟶ gluedOver T j)
    (h : ofOverMap a ≫ f = ofOverMap b ≫ f) : a = b := by
  apply yoneda.map_injective
  change ofOverMap a = ofOverMap b
  apply sheaf_hom_ext (ofOver (gluedOver T j))
    (fun U ↦ fiberFst a (chartInclusion T j U)) (pullback_chart_mem T j a)
  intro U
  let pU := fiberFst a (chartInclusion T j U)
  apply sheaf_hom_ext (ofOver (gluedOver T j))
    (fun V ↦ fiberFst (pU ≫ b) (chartInclusion T j V))
    (pullback_chart_mem T j (pU ≫ b))
  intro V
  let pV := fiberFst (pU ≫ b) (chartInclusion T j V)
  let u := pV ≫ fiberSnd a (chartInclusion T j U)
  let v := fiberSnd (pU ≫ b) (chartInclusion T j V)
  have ha : pV ≫ pU ≫ a = u ≫ chartInclusion T j U := by
    simpa only [u, Category.assoc] using
      congrArg (fun q ↦ pV ≫ q) (fiber_condition a (chartInclusion T j U))
  have hb : pV ≫ pU ≫ b = v ≫ chartInclusion T j V :=
    fiber_condition (pU ≫ b) (chartInclusion T j V)
  have he : ofOverMap u ≫ chartToTarget T j U =
      ofOverMap v ≫ chartToTarget T j V := by
    rw [← hf, ← hf]
    simp only [← Category.assoc, ← ofOverMap_comp]
    rw [← ha, ← hb]
    simpa only [ofOverMap_comp, Category.assoc] using
      congrArg (fun q ↦ ofOverMap (pV ≫ pU) ≫ q) h
  have he' := chartInclusion_overlap T j u v he
  have he'' : ofOverMap (pV ≫ pU ≫ a) = ofOverMap (pV ≫ pU ≫ b) := by
    simpa only [← ofOverMap_comp, ← ha, ← hb] using he'
  simpa only [ofOverMap_comp, Category.assoc, pU, pV] using he''

/-- A target section is locally a section of a chart, on its actual inverse-image opens. -/
private theorem target_section_cover {W : Over S} (y : ofOver W ⟶ Y) :
    ∃ (B : T.left.affineOpens → Over S) (p : ∀ U, B U ⟶ W)
      (a : ∀ U, B U ⟶ chart T j U),
      Sieve.ofArrows B p ∈ (Scheme.fppfTopology.over S) W ∧
      ∀ U, ofOverMap (a U) ≫ chartToTarget T j U = ofOverMap (p U) ≫ y := by
  let O : T.left.affineOpens → W.left.Opens := fun U ↦
    ⟨Points.mapOfOver y ⁻¹' (targetOpen T j U.1),
      (targetOpen T j U.1).isOpen.preimage
        ((Points.continuous_map y).comp (ofOver.pointsHomeomorph W).continuous)⟩
  let B : T.left.affineOpens → Over S := fun U ↦ sourceOver W (O U)
  let p : ∀ U, B U ⟶ W := fun U ↦ sourceInclusion W (O U)
  have hr (U : T.left.affineOpens) :
      Set.range (Points.map (ofOverMap (p U) ≫ y)) ⊆ targetOpen T j U.1 := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := (ofOver.pointsEquiv (B U)).surjective x
    rw [Points.map_comp, ← ofOver.pointsEquiv_naturality (p U)]
    exact x.property
  let a : ∀ U, B U ⟶ chart T j U := fun U ↦ ofOverPreimage
    (OpenSubspace.Construction.lift (ofOverMap (p U) ≫ y) (hr U) ≫ openToChart T j U)
  refine ⟨B, p, a, ?_, ?_⟩
  · apply openFamily_mem
    · intro U
      exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (O U).ι)
    · intro x
      obtain ⟨U, hx⟩ := targetOpen_cover T j (Points.mapOfOver y x)
      exact ⟨U, ⟨x, hx⟩, rfl⟩
  · intro U
    dsimp only [a]
    rw [ofOverMap_preimage, chartToTarget, Category.assoc,
      openToChart_chartToOpen_assoc]
    exact OpenSubspace.Construction.lift_ι _ _

/-- Surjectivity on sections follows by sheaf descent of the compatible local inverses. -/
theorem comparison_surjective
    (f : ofOver (gluedOver T j) ⟶ Y)
    (hf : ∀ U, ofOverMap (chartInclusion T j U) ≫ f = chartToTarget T j U)
    {W : Over S} (y : ofOver W ⟶ Y) :
    ∃ a : W ⟶ gluedOver T j, ofOverMap a ≫ f = y := by
  obtain ⟨B, p, a, hc, ha⟩ := target_section_cover T j y
  obtain ⟨g, hg⟩ := sheaf_hom_glue (ofOver (gluedOver T j)) p hc
    (fun U ↦ ofOverMap (a U) ≫ ofOverMap (chartInclusion T j U)) (by
      intro L U V b c hbc
      have he : ofOverMap (b ≫ a U) ≫ chartToTarget T j U =
          ofOverMap (c ≫ a V) ≫ chartToTarget T j V := by
        simp only [ofOverMap_comp, Category.assoc] at ha ⊢
        rw [ha, ha, ← Category.assoc, ← Category.assoc, ← ofOverMap_comp,
          ← ofOverMap_comp, hbc]
      simpa only [ofOverMap_comp, Category.assoc] using
        chartInclusion_overlap T j (b ≫ a U) (c ≫ a V) he)
  refine ⟨ofOverPreimage g, ?_⟩
  rw [ofOverMap_preimage]
  apply sheaf_hom_ext Y p hc
  intro U
  rw [← Category.assoc, hg, Category.assoc, hf, ha]

/-- Both directions of section descent prove invertibility of the specified comparison. -/
theorem comparison_isIso
    (f : ofOver (gluedOver T j) ⟶ Y)
    (hf : ∀ U, ofOverMap (chartInclusion T j U) ≫ f = chartToTarget T j U) :
    IsIso (C := (Over S)ᵒᵖ ⥤ Type u) f := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro W
  rw [isIso_iff_bijective]
  constructor
  · intro a b hab
    have he : ofOverMap a ≫ f = ofOverMap b ≫ f := by
      apply (yonedaEquiv (X := W.unop) (F := Y.functorOfPoints)).injective
      exact (section_postcomp (Z := Y) a f).trans
        (hab.trans (section_postcomp (Z := Y) b f).symm)
    exact comparison_injective T j f hf a b he
  · intro y
    obtain ⟨a, ha⟩ := comparison_surjective T j f hf
      (yonedaEquiv.symm y : ofOver W.unop ⟶ Y)
    refine ⟨a, ?_⟩
    calc
      f.app W a = yonedaEquiv (ofOverMap a ≫ f) := (section_postcomp (Z := Y) a f).symm
      _ = yonedaEquiv (yonedaEquiv.symm y) :=
        congrArg (yonedaEquiv (X := W.unop) (F := Y.functorOfPoints)) ha
      _ = y := Equiv.apply_symm_apply _ _

theorem targetToGlued_descent_obligation
    (f : ofOver (gluedOver T j) ⟶ Y)
    (hf : ∀ U : T.left.affineOpens,
      ofOverMap (chartInclusion T j U) ≫ f = chartToTarget T j U) :
    ∃ g : Y ⟶ ofOver (gluedOver T j),
      (∀ U : T.left.affineOpens,
        chartToTarget T j U ≫ g = ofOverMap (chartInclusion T j U)) ∧
      f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ := by
  letI := comparison_isIso T j f hf
  refine ⟨inv (C := (Over S)ᵒᵖ ⥤ Type u) f, ?_,
    IsIso.hom_inv_id (C := (Over S)ᵒᵖ ⥤ Type u) f,
    IsIso.inv_hom_id (C := (Over S)ᵒᵖ ⥤ Type u) f⟩
  intro U
  rw [← hf, Category.assoc]
  exact congrArg (fun q ↦ ofOverMap (chartInclusion T j U) ≫ q)
    (IsIso.hom_inv_id (C := (Over S)ᵒᵖ ⥤ Type u) f) |>.trans (Category.comp_id _)

/-- The inverse of the specified, now proved invertible, descended map. -/
def targetToGlued : Y ⟶ ofOver (gluedOver T j) := by
  letI := comparison_isIso T j (gluedToTarget T j) (chartInclusion_gluedToTarget T j)
  exact inv (C := (Over S)ᵒᵖ ⥤ Type u) (gluedToTarget T j)

@[simp, reassoc (attr := simp)]
theorem gluedToTarget_targetToGlued :
    gluedToTarget T j ≫ targetToGlued T j = 𝟙 _ := by
  letI := comparison_isIso T j (gluedToTarget T j) (chartInclusion_gluedToTarget T j)
  exact IsIso.hom_inv_id (C := (Over S)ᵒᵖ ⥤ Type u) _

@[simp, reassoc (attr := simp)]
theorem targetToGlued_gluedToTarget :
    targetToGlued T j ≫ gluedToTarget T j = 𝟙 _ := by
  letI := comparison_isIso T j (gluedToTarget T j) (chartInclusion_gluedToTarget T j)
  exact IsIso.inv_hom_id (C := (Over S)ᵒᵖ ⥤ Type u) _

@[reassoc]
theorem chartToTarget_targetToGlued (U : T.left.affineOpens) :
    chartToTarget T j U ≫ targetToGlued T j = ofOverMap (chartInclusion T j U) := by
  rw [← chartInclusion_gluedToTarget, Category.assoc,
    gluedToTarget_targetToGlued, Category.comp_id]

/-- On each target open, the global inverse is the specified local inverse
followed by the inclusion into the glued scheme. -/
@[reassoc]
theorem openToChart_chartInclusion (U : T.left.affineOpens) :
    openToChart T j U ≫ ofOverMap (chartInclusion T j U) =
      (targetSubspace T j U.1).ι ≫ targetToGlued T j := by
  rw [← chartToTarget_targetToGlued, chartToTarget]
  simp only [Category.assoc, openToChart_chartToOpen_assoc]

/-- The realization of a general thickening by the actual glued scheme over its base. -/
def realizationIso : ofOver (gluedOver T j) ≅ Y where
  hom := gluedToTarget T j
  inv := targetToGlued T j
  hom_inv_id := gluedToTarget_targetToGlued T j
  inv_hom_id := targetToGlued_gluedToTarget T j

end AlgebraicGeometry.AlgebraicSpace.IsScheme.ThickeningGluing
