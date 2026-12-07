module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Extension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Global étale lifts across thickenings

Affine lifts are glued along the diagram of affine charts subordinate to affine opens
of the base. The diagram is locally directed; its colimit is mathlib's scheme gluing.
The full and faithful hypotheses below are the separately proved morphism lifting
interface, and are discharged by the thickening theorem in the public facade.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Etale

variable {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) [hi : IsThickening i]

/-- An affine open pair, before specifying its lifted equations. -/
abbrev ThickeningLiftBaseChart (Y : S₀.Etale) :=
  {UV : S.affineOpens × Y.left.affineOpens //
    UV.2.1 ≤ (Y.hom ≫ i) ⁻¹ᵁ UV.1.1}

namespace ThickeningLiftBaseChart

variable {i} {Y : S₀.Etale}

def restrictedHom (j : ThickeningLiftBaseChart i Y) :
    j.val.2.1.toScheme ⟶ (i ⁻¹ᵁ j.val.1.1).toScheme :=
  Y.hom.resLE (i ⁻¹ᵁ j.val.1.1) j.val.2.1 j.property

instance (j : ThickeningLiftBaseChart i Y) : Etale j.restrictedHom := by
  letI : Etale Y.hom := Y.prop
  exact inferInstanceAs (Etale (Y.hom.resLE _ _ _))

end ThickeningLiftBaseChart

/-- All affine open pairs with all finite presentations and actual lifted equations.
No lift object or reduction isomorphism is supplied as input. -/
structure ThickeningLiftChart (Y : S₀.Etale) where
  chart : ThickeningLiftBaseChart i Y
  equations : AffineLiftEquations (i ∣_ chart.val.1.1) (Over.mk chart.restrictedHom)

namespace ThickeningLiftChart

variable {i} {Y : S₀.Etale}

def base (j : ThickeningLiftChart i Y) : S.affineOpens := j.chart.val.1

def source (j : ThickeningLiftChart i Y) : Y.left.affineOpens := j.chart.val.2

instance : Preorder (ThickeningLiftChart i Y) :=
  Preorder.lift (fun j ↦ j.source.1)

/-- The original chart, as an étale scheme over the closed base. -/
def reduction (j : ThickeningLiftChart i Y) : S₀.Etale :=
  Scheme.Etale.mk (j.source.1.ι ≫ Y.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Inclusion of reduced charts. -/
def reductionMap {j k : ThickeningLiftChart i Y} (h : j ⟶ k) :
    j.reduction ⟶ k.reduction :=
  MorphismProperty.Over.homMk (Y.left.homOfLE (leOfHom h)) (by
    change (Y.left.homOfLE (leOfHom h)) ≫ k.source.1.ι ≫ Y.hom = j.source.1.ι ≫ Y.hom
    simp)

omit [IsThickening i] in
@[simp]
lemma reductionMap_apply_val {j k : ThickeningLiftChart i Y} (h : j ⟶ k)
    (x : j.source.1.toScheme) : ((reductionMap h).left x).1 = x.1 := by
  change (Y.left.homOfLE (leOfHom h) x).1 = x.1
  exact Scheme.homOfLE_apply _ _

/-- The étale structure map of a chart into the affine restriction of the closed base. -/
def restrictedHom (j : ThickeningLiftChart i Y) :
    j.source.1.toScheme ⟶ (i ⁻¹ᵁ j.base.1).toScheme :=
  j.chart.restrictedHom

instance (j : ThickeningLiftChart i Y) : Etale j.restrictedHom :=
  inferInstanceAs (Etale j.chart.restrictedHom)

instance (j : ThickeningLiftChart i Y) : IsAffine (i ⁻¹ᵁ j.base.1).toScheme :=
  j.base.2.preimage i

set_option backward.isDefEq.respectTransparency false in
/-- The already proved affine lift at a chart. -/
def affineData (j : ThickeningLiftChart i Y) :
    AffineLiftData (i ∣_ j.base.1) (Over.mk j.restrictedHom) := by
  letI : IsAffine j.source.1.toScheme := j.source.2
  letI : IsAffine j.base.1.toScheme := j.base.2
  letI : IsAffine (Over.mk j.restrictedHom).left := j.source.2
  letI : Etale (Over.mk j.restrictedHom).hom := inferInstanceAs (Etale j.restrictedHom)
  exact affineLiftData (i ∣_ j.base.1) (Over.mk j.restrictedHom)
    j.equations.presentation j.equations.dimension_eq_zero
    j.equations.equations j.equations.map_equations

/-- The affine lift regarded over the entire ambient base. -/
def lift (j : ThickeningLiftChart i Y) : S.Etale := by
  letI := j.affineData.etale
  exact Scheme.Etale.mk (j.affineData.f ≫ j.base.1.ι)

/-- The chart-to-lift map on the closed fibre. -/
def toLift (j : ThickeningLiftChart i Y) : j.source.1.toScheme ⟶ j.lift.left :=
  j.affineData.iso.hom.left ≫ pullback.snd (i ∣_ j.base.1) j.affineData.f

set_option backward.isDefEq.respectTransparency false in
lemma isPullback_toLift (j : ThickeningLiftChart i Y) :
    IsPullback j.toLift j.reduction.hom j.lift.hom i := by
  have H : IsPullback j.restrictedHom j.toLift (i ∣_ j.base.1) j.affineData.f := by
    apply (IsPullback.of_hasPullback (i ∣_ j.base.1) j.affineData.f).of_iso
      ((Over.forget _).mapIso j.affineData.iso.symm) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simpa using j.affineData.iso.inv.w.symm
    · simp [toLift]
    · simp
    · simp
  have H' := H.flip.paste_vert (isPullback_morphismRestrict i j.base.1)
  simpa [lift, reduction, restrictedHom, ThickeningLiftBaseChart.restrictedHom,
    base, source, Scheme.Hom.resLE_comp_ι] using H'

/-- The specified base-change comparison for an individual affine chart. -/
def comparison (j : ThickeningLiftChart i Y) :
    (Scheme.smallEtalePullback i).obj j.lift ≅ j.reduction :=
  MorphismProperty.Over.isoMk j.isPullback_toLift.isoPullback.symm
    (by exact j.isPullback_toLift.isoPullback_inv_snd)

end ThickeningLiftChart

omit [IsThickening i] in
/-- Base change reflects open immersions between étale objects. Faithfulness reflects
monomorphisms, and mathlib proves that flat monomorphisms of finite presentation are open. -/
theorem isOpenImmersion_of_pullback_of_isThickening
    [(Scheme.smallEtalePullback i).Faithful] {X Y : S.Etale} (f : X ⟶ Y)
    [IsOpenImmersion ((Scheme.smallEtalePullback i).map f).left] :
    IsOpenImmersion f.left := by
  let F := Scheme.smallEtalePullback i
  let G := Scheme.Etale.forget S₀
  haveI : Mono (G.map (F.map f)).left :=
    inferInstanceAs (Mono ((Scheme.smallEtalePullback i).map f).left)
  haveI : Mono (F.map f) :=
    G.mono_of_mono_map (Over.mono_of_mono_left (G.map (F.map f)))
  haveI : Mono f := F.mono_of_mono_map inferInstance
  haveI : Mono ((Scheme.Etale.forget S).map f) :=
    (Scheme.Etale.forget S).map_mono f
  haveI : Mono f.left := Over.mono_left_of_mono ((Scheme.Etale.forget S).map f)
  exact IsOpenImmersion.of_flat_of_mono f.left

namespace ThickeningLiftChart

variable {i} {Y : S₀.Etale}

instance (j : ThickeningLiftChart i Y) : IsClosedImmersion j.toLift :=
  MorphismProperty.of_isPullback j.isPullback_toLift.flip hi.toIsClosedImmersion

instance (j : ThickeningLiftChart i Y) : Surjective j.toLift :=
  MorphismProperty.of_isPullback j.isPullback_toLift.flip hi.toSurjective

@[reassoc (attr := simp)]
lemma comparison_hom_toLift (j : ThickeningLiftChart i Y) :
    j.comparison.hom.left ≫ j.toLift = pullback.fst j.lift.hom i :=
  j.isPullback_toLift.isoPullback_inv_fst

/-- These charts form a basis, so intersections are covered by charts in the same diagram. -/
theorem exists_source_le (Y : S₀.Etale) (V : Y.left.Opens) (x : Y.left) (hx : x ∈ V) :
    ∃ j : ThickeningLiftChart i Y, x ∈ j.source.1 ∧ j.source.1 ≤ V := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ((Y.hom ≫ i) x)) isOpen_univ
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    Y.left.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ V ⊓ (Y.hom ≫ i) ⁻¹ᵁ U from ⟨hx, hxU⟩)
      (V ⊓ (Y.hom ≫ i) ⁻¹ᵁ U).isOpen
  let c : ThickeningLiftBaseChart i Y :=
    ⟨(⟨U, hU⟩, ⟨W, hW⟩), hWV.trans inf_le_right⟩
  letI : IsAffine (Scheme.Opens.toScheme (X := S) U) := hU
  letI : IsAffine (i ⁻¹ᵁ U).toScheme := hU.preimage i
  letI : IsAffine (Scheme.Opens.toScheme (X := Y.left) W) := hW
  letI : IsAffine (Over.mk c.restrictedHom).left := hW
  letI : Etale (Over.mk c.restrictedHom).hom :=
    inferInstanceAs (Etale c.restrictedHom)
  obtain ⟨e⟩ := nonempty_affineLiftEquations (i ∣_ U) (Over.mk c.restrictedHom)
  exact ⟨⟨c, e⟩, hxW, hWV.trans inf_le_left⟩

end ThickeningLiftChart

namespace ThickeningLift

variable [(Scheme.smallEtalePullback i).Full] [(Scheme.smallEtalePullback i).Faithful]
variable (Y : S₀.Etale)

set_option backward.isDefEq.respectTransparency false in
/-- The lifted diagram uses the unique preimages of inclusions of original affine charts. -/
def etaleDiagram : ThickeningLiftChart i Y ⥤ S.Etale where
  obj j := j.lift
  map {j k} h := (Scheme.smallEtalePullback i).preimage
    (j.comparison.hom ≫ ThickeningLiftChart.reductionMap h ≫ k.comparison.inv)
  map_id j := by
    apply (Scheme.smallEtalePullback i).map_injective
    simp only [Functor.map_preimage]
    have hr : ThickeningLiftChart.reductionMap (𝟙 j) = 𝟙 j.reduction := by
      apply MorphismProperty.Over.Hom.ext
      change Y.left.homOfLE le_rfl = 𝟙 _
      simp
    rw [hr]
    simp
  map_comp {j k l} h h' := by
    apply (Scheme.smallEtalePullback i).map_injective
    simp only [Functor.map_preimage, Functor.map_comp, Category.assoc,
      Iso.inv_hom_id_assoc]
    congr 1
    have hr : ThickeningLiftChart.reductionMap (h ≫ h') =
        ThickeningLiftChart.reductionMap h ≫ ThickeningLiftChart.reductionMap h' := by
      apply MorphismProperty.Over.Hom.ext
      change Y.left.homOfLE (leOfHom (h ≫ h')) =
        Y.left.homOfLE (leOfHom h) ≫ Y.left.homOfLE (leOfHom h')
      simp
    rw [hr]
    simp

/-- The underlying diagram of schemes. -/
def diagram : ThickeningLiftChart i Y ⥤ Scheme :=
  etaleDiagram i Y ⋙ Scheme.Etale.forget S ⋙ Over.forget S

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma map_reduction {j k : ThickeningLiftChart i Y} (h : j ⟶ k) :
    ((Scheme.smallEtalePullback i).map ((etaleDiagram i Y).map h)).left ≫
      k.comparison.hom.left =
    j.comparison.hom.left ≫ (ThickeningLiftChart.reductionMap h).left := by
  have hm := (Scheme.smallEtalePullback i).map_preimage
    (j.comparison.hom ≫ ThickeningLiftChart.reductionMap h ≫ k.comparison.inv)
  change (Scheme.smallEtalePullback i).map ((etaleDiagram i Y).map h) = _ at hm
  have he : (Scheme.smallEtalePullback i).map ((etaleDiagram i Y).map h) ≫
      k.comparison.hom = j.comparison.hom ≫ ThickeningLiftChart.reductionMap h := by
    rw [hm]
    simp [Category.assoc]
  exact congrArg (fun m : (Scheme.smallEtalePullback i).obj j.lift ⟶ k.reduction ↦
    m.left) he

set_option backward.isDefEq.respectTransparency false in
instance {j k : ThickeningLiftChart i Y} (h : j ⟶ k) :
    IsOpenImmersion ((diagram i Y).map h) := by
  let f := (etaleDiagram i Y).map h
  have hm : (Scheme.smallEtalePullback i).map f =
      j.comparison.hom ≫ ThickeningLiftChart.reductionMap h ≫ k.comparison.inv :=
    (Scheme.smallEtalePullback i).map_preimage _
  haveI : IsOpenImmersion (ThickeningLiftChart.reductionMap h).left := by
    change IsOpenImmersion (Y.left.homOfLE (leOfHom h))
    infer_instance
  haveI : IsOpenImmersion ((Scheme.smallEtalePullback i).map f).left := by
    rw [hm]
    change IsOpenImmersion (j.comparison.hom.left ≫
      (ThickeningLiftChart.reductionMap h).left ≫ k.comparison.inv.left)
    infer_instance
  exact isOpenImmersion_of_pullback_of_isThickening i f

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma toLift_naturality {j k : ThickeningLiftChart i Y} (h : j ⟶ k) :
    j.toLift ≫ (diagram i Y).map h =
      (ThickeningLiftChart.reductionMap h).left ≫ k.toLift := by
  rw [← cancel_epi j.comparison.hom.left, ← Category.assoc,
    ThickeningLiftChart.comparison_hom_toLift]
  have he : ((Scheme.smallEtalePullback i).map ((etaleDiagram i Y).map h)).left ≫
      pullback.fst k.lift.hom i =
    pullback.fst j.lift.hom i ≫ (diagram i Y).map h :=
    pullback.lift_fst _ _ _
  rw [← he, ← ThickeningLiftChart.comparison_hom_toLift k, ← Category.assoc,
    map_reduction]
  simp [Category.assoc]

lemma map_toLift_apply {j k : ThickeningLiftChart i Y} (h : j ⟶ k)
    (x : j.source.1.toScheme) :
    ((diagram i Y).map h) (j.toLift x) =
      k.toLift ((ThickeningLiftChart.reductionMap h).left x) :=
  congrArg (fun f ↦ f x) (toLift_naturality i Y h)

set_option backward.isDefEq.respectTransparency false in
instance diagram_isLocallyDirected : ((diagram i Y) ⋙ Scheme.forget).IsLocallyDirected where
  cond := by
    intro j k l hj hk xj xk he
    obtain ⟨yj, rfl⟩ := j.toLift.surjective xj
    obtain ⟨yk, hyk⟩ := k.toLift.surjective xk
    subst xk
    change j.source.1 at yj
    change k.source.1 at yk
    change ((diagram i Y).map hj) (j.toLift yj) =
      ((diagram i Y).map hk) (k.toLift yk) at he
    have he' : (ThickeningLiftChart.reductionMap hj).left yj =
        (ThickeningLiftChart.reductionMap hk).left yk := by
      apply l.toLift.isClosedEmbedding.injective
      have hjpt := congrArg (fun f ↦ f yj) (toLift_naturality i Y hj)
      have hkpt := congrArg (fun f ↦ f yk) (toLift_naturality i Y hk)
      exact hjpt.symm.trans (he.trans hkpt)
    have heY : yj.1 = yk.1 := by
      have hev := congrArg (fun x : l.source.1.toScheme ↦ x.1) he'
      simpa only [ThickeningLiftChart.reductionMap_apply_val] using hev
    obtain ⟨m, hym, hm⟩ := ThickeningLiftChart.exists_source_le (i := i) Y
      (j.source.1 ⊓ k.source.1) yj.1 ⟨yj.property, heY.symm ▸ yk.property⟩
    let hj' : m ⟶ j := homOfLE (hm.trans inf_le_left)
    let hk' : m ⟶ k := homOfLE (hm.trans inf_le_right)
    refine ⟨m, hj', hk', m.toLift ⟨yj.1, hym⟩, ?_, ?_⟩
    · change ((diagram i Y).map hj') (m.toLift ⟨yj.1, hym⟩) = j.toLift yj
      rw [map_toLift_apply]
      congr 1
      apply Subtype.ext
      exact ThickeningLiftChart.reductionMap_apply_val hj' _
    · change ((diagram i Y).map hk') (m.toLift ⟨yj.1, hym⟩) = k.toLift yk
      rw [map_toLift_apply]
      congr 1
      apply Subtype.ext
      exact (ThickeningLiftChart.reductionMap_apply_val hk' _).trans heY

/-- The actual global scheme is the colimit of the locally directed diagram of affine lifts. -/
def glued : Scheme := colimit (diagram i Y)

/-- The structural morphism is induced by the compatible structure maps of the lifts. -/
def hom : glued i Y ⟶ S :=
  colimit.desc (diagram i Y)
    { pt := S
      ι := { app := fun j ↦ j.lift.hom
             naturality := fun _ _ h ↦ ((etaleDiagram i Y).map h).w } }

@[reassoc (attr := simp)]
lemma ι_hom (j : ThickeningLiftChart i Y) :
    colimit.ι (diagram i Y) j ≫ hom i Y = j.lift.hom :=
  colimit.ι_desc _ _

set_option backward.isDefEq.respectTransparency false in
instance hom_etale : Etale (hom i Y) := by
  apply IsZariskiLocalAtSource.of_openCover
    (Scheme.IsLocallyDirected.openCover (diagram i Y))
  intro j
  change Etale (colimit.ι (diagram i Y) j ≫ hom i Y)
  rw [ι_hom]
  exact j.lift.prop

set_option backward.isDefEq.respectTransparency false in
/-- The original affine charts cover the object to be lifted. -/
def reductionCover : Y.left.OpenCover :=
  Y.left.openCoverOfIsOpenCover (fun j : ThickeningLiftChart i Y ↦ j.source.1)
    (.mk (top_unique fun y _ ↦ by
      obtain ⟨j, hj, -⟩ := ThickeningLiftChart.exists_source_le (i := i) Y ⊤ y trivial
      exact Opens.mem_iSup.mpr ⟨j, hj⟩))

set_option backward.isDefEq.respectTransparency false in
/-- The maps from original charts into the glued scheme agree on intersections. -/
lemma toGlued_compatible (j k : ThickeningLiftChart i Y) :
    pullback.fst (j.source.1.ι) (k.source.1.ι) ≫ j.toLift ≫ colimit.ι (diagram i Y) j =
    pullback.snd (j.source.1.ι) (k.source.1.ι) ≫ k.toLift ≫ colimit.ι (diagram i Y) k := by
  apply Scheme.hom_ext_of_forall
  intro x
  let y : Y.left := j.source.1.ι (pullback.fst j.source.1.ι k.source.1.ι x)
  have hyj : y ∈ j.source.1 := (pullback.fst j.source.1.ι k.source.1.ι x).property
  have hyk : y ∈ k.source.1 := by
    have he := congrArg (fun f ↦ f x)
      (pullback.condition (f := j.source.1.ι) (g := k.source.1.ι))
    change j.source.1.ι (pullback.fst j.source.1.ι k.source.1.ι x) ∈ k.source.1
    rw [show j.source.1.ι (pullback.fst j.source.1.ι k.source.1.ι x) =
      k.source.1.ι (pullback.snd j.source.1.ι k.source.1.ι x) from he]
    exact (pullback.snd j.source.1.ι k.source.1.ι x).property
  obtain ⟨m, hym, hm⟩ :=
    ThickeningLiftChart.exists_source_le (i := i) Y (j.source.1 ⊓ k.source.1) y ⟨hyj, hyk⟩
  let hj : m ⟶ j := homOfLE (hm.trans inf_le_left)
  let hk : m ⟶ k := homOfLE (hm.trans inf_le_right)
  let α : m.source.1.toScheme ⟶ pullback j.source.1.ι k.source.1.ι :=
    pullback.lift (Y.left.homOfLE (leOfHom hj)) (Y.left.homOfLE (leOfHom hk)) (by simp)
  haveI : IsOpenImmersion (α ≫ pullback.fst _ _) := by
    dsimp [α]
    rw [pullback.lift_fst]
    infer_instance
  haveI : IsOpenImmersion α := IsOpenImmersion.of_comp α (pullback.fst _ _)
  have hx : α ⟨y, hym⟩ = x := by
    apply (pullback.fst j.source.1.ι k.source.1.ι).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
    apply Subtype.ext
    simp [Scheme.homOfLE_apply, y]
  refine ⟨α.opensRange, ⟨⟨y, hym⟩, hx⟩, ?_⟩
  rw [← cancel_epi α.isoOpensRange.hom]
  simp only [Scheme.Hom.isoOpensRange_hom_ι_assoc]
  simp only [α, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  change (ThickeningLiftChart.reductionMap hj).left ≫ j.toLift ≫
      colimit.ι (diagram i Y) j =
    (ThickeningLiftChart.reductionMap hk).left ≫ k.toLift ≫ colimit.ι (diagram i Y) k
  rw [← toLift_naturality_assoc, ← toLift_naturality_assoc]
  simp only [colimit.w]

set_option backward.isDefEq.respectTransparency false in
/-- The closed object maps into the glued lift by gluing the actual affine comparison maps. -/
def toGlued : Y.left ⟶ glued i Y :=
  (reductionCover i Y).glueMorphisms
    (fun j ↦ j.toLift ≫ colimit.ι (diagram i Y) j) (toGlued_compatible i Y)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma source_ι_toGlued (j : ThickeningLiftChart i Y) :
    j.source.1.ι ≫ toGlued i Y = j.toLift ≫ colimit.ι (diagram i Y) j :=
  (reductionCover i Y).ι_glueMorphisms _ _ j

set_option backward.isDefEq.respectTransparency false in
lemma toGlued_hom : toGlued i Y ≫ hom i Y = Y.hom ≫ i := by
  apply (reductionCover i Y).hom_ext
  intro j
  change j.source.1.ι ≫ toGlued i Y ≫ hom i Y = j.source.1.ι ≫ Y.hom ≫ i
  rw [source_ι_toGlued_assoc, ι_hom]
  exact j.isPullback_toLift.w

set_option backward.isDefEq.respectTransparency false in
/-- The preimage of a glued chart is exactly the original affine chart. This uses
mathlib's equality criterion for the colimit of a locally directed diagram. -/
lemma toGlued_preimage_chart (j : ThickeningLiftChart i Y) :
    toGlued i Y ⁻¹ᵁ (colimit.ι (diagram i Y) j).opensRange = j.source.1 := by
  ext y
  constructor
  · intro hy
    obtain ⟨w, hw⟩ := hy
    obtain ⟨k, hyk, -⟩ := ThickeningLiftChart.exists_source_le (i := i) Y ⊤ y trivial
    have hq : colimit.ι (diagram i Y) k (k.toLift ⟨y, hyk⟩) = toGlued i Y y :=
      (congrArg (fun f ↦ f ⟨y, hyk⟩) (source_ι_toGlued i Y k)).symm
    obtain ⟨m, hmk, hmj, z, hzk, -⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram i Y)).mp (hq.trans hw.symm)
    obtain ⟨v, rfl⟩ := m.toLift.surjective z
    change m.source.1 at v
    have hev : (ThickeningLiftChart.reductionMap hmk).left v = (⟨y, hyk⟩ : k.source.1) := by
      apply k.toLift.isClosedEmbedding.injective
      exact (map_toLift_apply i Y hmk v).symm.trans hzk
    have hevY : v.val = y := by
      have hv := congrArg (fun t : k.source.1.toScheme ↦ t.1) hev
      simpa only [ThickeningLiftChart.reductionMap_apply_val] using hv
    exact hevY ▸ (leOfHom hmj : m.source.1 ≤ j.source.1) v.property
  · intro hy
    refine ⟨j.toLift ⟨y, hy⟩, ?_⟩
    exact (congrArg (fun f ↦ f ⟨y, hy⟩) (source_ι_toGlued i Y j)).symm

set_option backward.isDefEq.respectTransparency false in
lemma isPullback_chart (j : ThickeningLiftChart i Y) :
    IsPullback j.toLift j.source.1.ι (colimit.ι (diagram i Y) j) (toGlued i Y) :=
  IsOpenImmersion.isPullback _ _ _ _ (source_ι_toGlued i Y j)
    (by simpa using toGlued_preimage_chart i Y j)

set_option backward.isDefEq.respectTransparency false in
/-- The glued object has precisely the prescribed closed fibre. The assertion is
checked on the genuine open cover of the glued scheme by its lifted affine charts. -/
theorem isPullback_toGlued :
    IsPullback (toGlued i Y) Y.hom (hom i Y) i := by
  apply Scheme.isPullback_of_openCover (toGlued i Y) Y.hom (hom i Y) i
    (Scheme.IsLocallyDirected.openCover (diagram i Y))
  intro j
  change IsPullback
    (pullback.snd (toGlued i Y) (colimit.ι (diagram i Y) j))
    (pullback.fst (toGlued i Y) (colimit.ι (diagram i Y) j) ≫ Y.hom)
    (colimit.ι (diagram i Y) j ≫ hom i Y) i
  let e := (isPullback_chart i Y j).flip.isoPullback
  apply j.isPullback_toLift.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · exact (isPullback_chart i Y j).flip.isoPullback_hom_snd.symm
  · change j.source.1.ι ≫ Y.hom =
      e.hom ≫ pullback.fst (toGlued i Y) (colimit.ι (diagram i Y) j) ≫ Y.hom
    rw [(isPullback_chart i Y j).flip.isoPullback_hom_fst_assoc]
  · simp
  · simp

/-- The étale object over the ambient base, constructed by gluing affine lifts. -/
def obj : S.Etale := Scheme.Etale.mk (hom i Y)

set_option backward.isDefEq.respectTransparency false in
/-- The actual reduction isomorphism of the global lift, oriented as base change. -/
def comparison : (Scheme.smallEtalePullback i).obj (obj i Y) ≅ Y :=
  MorphismProperty.Over.isoMk (isPullback_toGlued i Y).isoPullback.symm
    (by exact (isPullback_toGlued i Y).isoPullback_inv_snd)

@[reassoc (attr := simp)]
theorem comparison_hom_w :
    (comparison i Y).hom.left ≫ Y.hom = pullback.snd (hom i Y) i :=
  (comparison i Y).hom.w

@[reassoc (attr := simp)]
theorem comparison_inv_w :
    (comparison i Y).inv.left ≫ pullback.snd (hom i Y) i = Y.hom :=
  (comparison i Y).inv.w

@[reassoc (attr := simp)]
theorem comparison_inv_fst :
    (comparison i Y).inv.left ≫ pullback.fst (hom i Y) i = toGlued i Y :=
  (isPullback_toGlued i Y).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem comparison_hom_toGlued :
    (comparison i Y).hom.left ≫ toGlued i Y = pullback.fst (hom i Y) i :=
  (isPullback_toGlued i Y).isoPullback_inv_fst

end ThickeningLift

/-- The global existence certificate follows from an actual glued object and comparison.
Fullness and faithfulness here concern only morphisms, and are separately proved for thickenings. -/
theorem nonempty_etaleOverPullbackLift_of_isThickening
    [(Scheme.smallEtalePullback i).Full] [(Scheme.smallEtalePullback i).Faithful]
    (Y : S₀.Etale) :
    ∃ X : S.Etale, Nonempty ((Scheme.smallEtalePullback i).obj X ≅ Y) :=
  ⟨ThickeningLift.obj i Y, ⟨ThickeningLift.comparison i Y⟩⟩

end AlgebraicGeometry.Etale
