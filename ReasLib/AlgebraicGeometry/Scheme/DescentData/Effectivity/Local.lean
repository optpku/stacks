module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Gluing
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc.Opens
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Effectivity
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback.Family.Zariski

/-!
# Local effectivity of scheme descent data

Effectivity of scheme descent data can be checked on invariant open neighborhoods.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.DescentData.IsEffective

/-- Descent data on a small family of open immersions are effective, with the model
constructed by gluing their explicit overlaps. The family need not cover the base:
the glued model is empty away from its image in the base. -/
theorem ofOpenImmersions {S : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) [∀ i, IsOpenImmersion (f i)] (D : Scheme.DescentData X f) :
    IsEffective D :=
  ⟨ZariskiGluing.model D, ⟨(ZariskiGluing.descentIso D).symm⟩⟩

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true
attribute [local reducible] overPseudofunctor DescentData.ofObj Over.pullback
set_option allowUnsafeReducibility false

variable {X S : Scheme.{u}}

/-- An effective open subdatum, displayed by its scheme over the base and its
open embedding into the given datum. No choice of an effective object is made here. -/
structure OpenChart (f : X ⟶ S)
    (D : Scheme.DescentData (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f)) where
  obj : Over S
  map : DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) obj ⟶ D
  isOpenImmersion : IsOpenImmersion (map.hom PUnit.unit).left

namespace OpenChart

variable {f : X ⟶ S}
variable {D : Scheme.DescentData (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f)}

/-- The actual open immersion upstairs supplied by a chart. -/
abbrev ι (C : OpenChart f D) : pullback C.obj.hom f ⟶ (D.obj PUnit.unit).left :=
  (C.map.hom PUnit.unit).left

instance (C : OpenChart f D) : IsOpenImmersion C.ι := C.isOpenImmersion

/-- The square underlying pullback of a morphism in a slice is a pullback. -/
theorem isPullback_map {V U : Over S} (g : V ⟶ U) :
    IsPullback ((Over.pullback f).map g).left (pullback.fst V.hom f)
      (pullback.fst U.hom f) g.left := by
  apply IsPullback.of_right (t := (IsPullback.of_hasPullback U.hom f).flip)
  · change IsPullback
      (pullback.lift (pullback.fst V.hom f ≫ g.left) (pullback.snd V.hom f) _ ≫
        pullback.snd U.hom f) (pullback.fst V.hom f) f (g.left ≫ U.hom)
    rw [pullback.lift_snd, Over.w g]
    exact (IsPullback.of_hasPullback V.hom f).flip
  · exact pullback.lift_fst _ _ _

/-- Pullback of an open immersion in the slice is an open immersion. -/
theorem isOpenImmersion_map {V U : Over S} (g : V ⟶ U)
    [IsOpenImmersion g.left] : IsOpenImmersion ((Over.pullback f).map g).left :=
  MorphismProperty.of_isPullback (isPullback_map g).flip inferInstance

/-- The range of the canonical base-change map, with its projection to the
unrestricted chart retained. -/
theorem range_map {V U : Over S} (g : V ⟶ U) :
    Set.range ((Over.pullback f).map g).left =
      pullback.fst U.hom f ⁻¹' Set.range g.left := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨pullback.fst V.hom f y, ?_⟩
    exact (congrArg (fun k : pullback V.hom f ⟶ U.left ↦ k y)
      (isPullback_map (f := f) g).w).symm
  · rintro ⟨y, hy⟩
    obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback
      (isPullback_map (f := f) g).flip y x hy
    exact ⟨z, hz⟩

/-- The intersection, viewed on the pullback of the first effective chart. -/
def upstairsOverlap (C C' : OpenChart f D) : (pullback C.obj.hom f).Opens :=
  C.ι ⁻¹ᵁ C'.ι.opensRange

private theorem preimage_range_of_comm {A B V W : Scheme.{u}}
    (a : A ⟶ V) (b : B ⟶ W) (e : A ≅ B) (e' : V ≅ W)
    (he : a ≫ e'.hom = e.hom ≫ b) :
    e'.hom ⁻¹' Set.range b = Set.range a := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.inv y, ?_⟩
    apply e'.hom.isOpenEmbedding.injective
    have h := congrArg (fun k : A ⟶ W ↦ k (e.inv y)) he
    change e'.hom (a (e.inv y)) = b (e.hom (e.inv y)) at h
    have hi : e.hom (e.inv y) = y := by
      rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
      rfl
    rw [hi] at h
    exact h.trans hy
  · rintro ⟨y, rfl⟩
    exact ⟨e.hom y, (congrArg (fun k : A ⟶ W ↦ k y) he).symm⟩

/-- Images of open subdata are invariant under every descent comparison. -/
theorem comparison_preimage (C : OpenChart f D)
    {T : Scheme.{u}} (q : T ⟶ S) (a b : T ⟶ X)
    (ha : a ≫ f = q) (hb : b ≫ f = q) :
    (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb).left ⁻¹ᵁ
        (pullback.fst (D.obj PUnit.unit).hom b ⁻¹ᵁ C.ι.opensRange) =
      pullback.fst (D.obj PUnit.unit).hom a ⁻¹ᵁ C.ι.opensRange := by
  let E := DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) C.obj
  let e := (Over.forget T).mapIso (E.iso q
    (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb)
  let e' := (Over.forget T).mapIso (D.iso q
    (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb)
  have hc : ((Over.pullback a).map (C.map.hom PUnit.unit)).left ≫ e'.hom =
      e.hom ≫ ((Over.pullback b).map (C.map.hom PUnit.unit)).left :=
    congrArg Over.Hom.left (C.map.comm q a b ha hb)
  have hr := preimage_range_of_comm _ _ e e' hc
  have hra := range_map (f := a) (C.map.hom PUnit.unit)
  have hrb := range_map (f := b) (C.map.hom PUnit.unit)
  exact SetLike.coe_injective
    ((congrArg (fun W ↦ e'.hom ⁻¹' W) hrb).symm.trans (hr.trans hra))

/-- Invariance of an intersection of open subdata under the kernel pair of the
projection to the effective chart. This is the range form of `C.map.comm` and
`C'.map.comm`. -/
theorem upstairsOverlap_compatible (C C' : OpenChart f D) :
    pullback.fst (pullback.fst C.obj.hom f) (pullback.fst C.obj.hom f) ⁻¹ᵁ
        upstairsOverlap C C' =
      pullback.snd (pullback.fst C.obj.hom f) (pullback.fst C.obj.hom f) ⁻¹ᵁ
        upstairsOverlap C C' := by
  let p := pullback.fst C.obj.hom f
  let R : Scheme.{u} := pullback p p
  let l : R ⟶ pullback C.obj.hom f := pullback.fst p p
  let r : R ⟶ pullback C.obj.hom f := pullback.snd p p
  let a := l ≫ pullback.snd C.obj.hom f
  let b := r ≫ pullback.snd C.obj.hom f
  let q := a ≫ f
  have hb : b ≫ f = q := by
    calc
      b ≫ f = r ≫ p ≫ C.obj.hom := by simp only [b, p, Category.assoc, pullback.condition]
      _ = l ≫ p ≫ C.obj.hom := by
        simpa only [Category.assoc] using
          congrArg (fun k ↦ k ≫ C.obj.hom) (pullback.condition (f := p) (g := p)).symm
      _ = q := by simp only [q, a, p, Category.assoc, pullback.condition]
  let α := (DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) C.obj).hom
    q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b rfl hb
  let sl : R ⟶ pullback (pullback.snd C.obj.hom f) a :=
    pullback.lift l (𝟙 R) (by simp [a])
  let sr : R ⟶ pullback (pullback.snd C.obj.hom f) b :=
    pullback.lift r (𝟙 R) (by simp [b])
  have hα : α.left ≫ pullback.snd (pullback.snd C.obj.hom f) b =
      pullback.snd (pullback.snd C.obj.hom f) a := Over.w α
  have hs : sl ≫ α.left = sr := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc]
        change sl ≫ α.left ≫ pullback.fst (pullback.snd C.obj.hom f) b ≫
            pullback.fst C.obj.hom f =
          sr ≫ pullback.fst (pullback.snd C.obj.hom f) b ≫ pullback.fst C.obj.hom f
        rw [ofObj_hom_fst]
        simp only [sl, sr, pullback.lift_fst_assoc]
        exact pullback.condition
      · simp only [Category.assoc]
        change sl ≫ α.left ≫ pullback.fst (pullback.snd C.obj.hom f) b ≫
            pullback.snd C.obj.hom f =
          sr ≫ pullback.fst (pullback.snd C.obj.hom f) b ≫ pullback.snd C.obj.hom f
        rw [pullback.condition, reassoc_of% hα]
        simp only [sl, sr, pullback.lift_snd_assoc]
    · change sl ≫ α.left ≫ pullback.snd (pullback.snd C.obj.hom f) b =
        sr ≫ pullback.snd (pullback.snd C.obj.hom f) b
      rw [hα]
      simp only [sl, sr, pullback.lift_snd]
  let vl := sl ≫ ((Over.pullback a).map (C.map.hom PUnit.unit)).left
  let vr := sr ≫ ((Over.pullback b).map (C.map.hom PUnit.unit)).left
  have hcomp : vl ≫ (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b rfl hb).left = vr := by
    have hc := congrArg (fun k ↦ sl ≫ k.left)
      (C.map.comm q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b rfl hb)
    change sl ≫ (((Over.pullback a).map (C.map.hom PUnit.unit)).left ≫
        (D.hom q a b rfl hb).left) =
      sl ≫ (α.left ≫ ((Over.pullback b).map (C.map.hom PUnit.unit)).left) at hc
    calc
      vl ≫ (D.hom q a b rfl hb).left = sl ≫
          (((Over.pullback a).map (C.map.hom PUnit.unit)).left ≫
            (D.hom q a b rfl hb).left) := Category.assoc _ _ _
      _ = (sl ≫ α.left) ≫ ((Over.pullback b).map (C.map.hom PUnit.unit)).left :=
        hc.trans (Category.assoc _ _ _).symm
      _ = vr := congrArg
        (fun k ↦ k ≫ ((Over.pullback b).map (C.map.hom PUnit.unit)).left) hs
  have hl : vl ≫ pullback.fst (D.obj PUnit.unit).hom a = l ≫ C.ι := by
    have hma : ((Over.pullback a).map (C.map.hom PUnit.unit)).left ≫
        pullback.fst (D.obj PUnit.unit).hom a =
      pullback.fst (pullback.snd C.obj.hom f) a ≫ C.ι := pullback.lift_fst _ _ _
    change (sl ≫ _) ≫ _ = _
    rw [Category.assoc, hma, ← Category.assoc, pullback.lift_fst]
  have hr : vr ≫ pullback.fst (D.obj PUnit.unit).hom b = r ≫ C.ι := by
    have hmb : ((Over.pullback b).map (C.map.hom PUnit.unit)).left ≫
        pullback.fst (D.obj PUnit.unit).hom b =
      pullback.fst (pullback.snd C.obj.hom f) b ≫ C.ι := pullback.lift_fst _ _ _
    change (sr ≫ _) ≫ _ = _
    rw [Category.assoc, hmb, ← Category.assoc, pullback.lift_fst]
  have he := congrArg (fun W ↦ vl ⁻¹ᵁ W) (comparison_preimage C' q a b rfl hb)
  rw [← Scheme.Hom.comp_preimage, hcomp, ← Scheme.Hom.comp_preimage, hr,
    ← Scheme.Hom.comp_preimage, hl] at he
  exact he.symm

/-- The singleton covering family of an fpqc morphism. -/
theorem singleton_fpqc (f : X ⟶ S) [Surjective f] [QuasiCompact f] [Flat f] :
    Scheme.FpqcCovering (fun _ : PUnit.{1} ↦ Over.mk f) := by
  change Presieve.ofArrows (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) ∈
    Scheme.fpqcPrecoverage S
  rw [Presieve.ofArrows_pUnit]
  exact f.singleton_mem_fpqcPrecoverage

variable [Surjective f] [QuasiCompact f] [Flat f]

/-- Saturation of the upstairs overlap. Its image, rather than a selected
existence witness, is the descended subset. -/
theorem preimage_image_upstairsOverlap (C C' : OpenChart f D) :
    pullback.fst C.obj.hom f ⁻¹'
        (pullback.fst C.obj.hom f '' (upstairsOverlap C C' : Set _)) =
      (upstairsOverlap C C' : Set _) := by
  ext x
  constructor
  · rintro ⟨y, hy, heq⟩
    obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback x y heq.symm
    have hz : z ∈ pullback.snd (pullback.fst C.obj.hom f)
        (pullback.fst C.obj.hom f) ⁻¹ᵁ upstairsOverlap C C' := by
      change pullback.snd (pullback.fst C.obj.hom f)
        (pullback.fst C.obj.hom f) z ∈ upstairsOverlap C C'
      rwa [hz₂]
    rw [← upstairsOverlap_compatible C C'] at hz
    change pullback.fst (pullback.fst C.obj.hom f)
      (pullback.fst C.obj.hom f) z ∈ upstairsOverlap C C' at hz
    rwa [hz₁] at hz
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Openness of the image follows from the quotient topology of the fpqc
projection and the saturation equality. -/
theorem isOpen_image_upstairsOverlap (C C' : OpenChart f D) :
    IsOpen (pullback.fst C.obj.hom f '' (upstairsOverlap C C' : Set _)) := by
  apply (Flat.isQuotientMap_of_surjective (pullback.fst C.obj.hom f)).isOpen_preimage.mp
  rw [preimage_image_upstairsOverlap C C']
  exact (upstairsOverlap C C').isOpen

/-- The descended intersection `Uᵢⱼ`, explicitly the image of the upstairs
intersection under the fpqc projection. -/
def overlap (C C' : OpenChart f D) : C.obj.left.Opens :=
  ⟨pullback.fst C.obj.hom f '' (upstairsOverlap C C' : Set _),
    isOpen_image_upstairsOverlap C C'⟩

@[simp]
theorem preimage_overlap (C C' : OpenChart f D) :
    pullback.fst C.obj.hom f ⁻¹ᵁ overlap C C' = upstairsOverlap C C' :=
  SetLike.coe_injective (preimage_image_upstairsOverlap C C')

@[simp]
theorem overlap_self (C : OpenChart f D) : overlap C C = ⊤ := by
  apply SetLike.coe_injective
  apply (pullback.fst C.obj.hom f).surjective.preimage_injective
  have h : pullback.fst C.obj.hom f ⁻¹ᵁ overlap C C = ⊤ := by
    rw [preimage_overlap]
    exact Scheme.Hom.preimage_opensRange C.ι
  exact congrArg SetLike.coe h

/-- The overlap as a scheme over the original base. -/
def overlapObj (C C' : OpenChart f D) : Over S :=
  Over.mk ((overlap C C').ι ≫ C.obj.hom)

/-- The canonical inclusion of the descended overlap in its first chart. -/
def overlapInclusion (C C' : OpenChart f D) : overlapObj C C' ⟶ C.obj :=
  Over.homMk (overlap C C').ι

instance (C C' : OpenChart f D) : IsOpenImmersion (overlapInclusion C C').left := by
  change IsOpenImmersion (overlap C C').ι
  infer_instance

/-- The pullback of the descended overlap embedded into the original datum. -/
def overlapι (C C' : OpenChart f D) :
    pullback (overlapObj C C').hom f ⟶ (D.obj PUnit.unit).left :=
  ((Over.pullback f).map (overlapInclusion C C')).left ≫ C.ι

instance (C C' : OpenChart f D) : IsOpenImmersion (overlapι C C') := by
  letI := isOpenImmersion_map (f := f) (overlapInclusion C C')
  exact IsOpenImmersion.comp _ _

@[reassoc (attr := simp)]
theorem overlapι_hom (C C' : OpenChart f D) :
    overlapι C C' ≫ (D.obj PUnit.unit).hom = pullback.snd (overlapObj C C').hom f := by
  dsimp only [overlapι, ι]
  rw [Category.assoc, Over.w]
  exact Over.w ((Over.pullback f).map (overlapInclusion C C'))

/-- Pullback recovers exactly the common open subset, not an unspecified
isomorphic open scheme. -/
theorem range_overlapι (C C' : OpenChart f D) :
    Set.range (overlapι C C') = Set.range C.ι ∩ Set.range C'.ι := by
  change Set.range (((Over.pullback f).map (overlapInclusion C C')).left ≫ C.ι) = _
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, range_map]
  change C.ι '' (pullback.fst C.obj.hom f ⁻¹' Set.range (overlap C C').ι) = _
  rw [Scheme.Opens.range_ι]
  change C.ι '' (pullback.fst C.obj.hom f ⁻¹ᵁ overlap C C' : Set _) = _
  rw [preimage_overlap]
  change C.ι '' (C.ι ⁻¹' Set.range C'.ι) = _
  exact Set.image_preimage_eq_range_inter

/-- The specified recovery isomorphism from the base-changed descended open
to the actual intersection of the two open embeddings. Both maps are open-immersion
lifts over the original datum. -/
def overlapPullbackIso (C C' : OpenChart f D) :
    pullback (overlapObj C C').hom f ≅ pullback C.ι C'.ι :=
  IsOpenImmersion.isoOfRangeEq (overlapι C C') (pullback.fst C.ι C'.ι ≫ C.ι)
    ((range_overlapι C C').trans (IsOpenImmersion.range_pullback_to_base_of_left _ _).symm)

@[reassoc (attr := simp)]
theorem overlapPullbackIso_fac (C C' : OpenChart f D) :
    (overlapPullbackIso C C').hom ≫ pullback.fst C.ι C'.ι ≫ C.ι = overlapι C C' :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The identity of the common open set, lifted into the other recovered
overlap. Its definition fixes the comparison over `D`. -/
def localTransition (C C' : OpenChart f D) :
    (Over.pullback f).obj (overlapObj C C') ⟶
      (Over.pullback f).obj (overlapObj C' C) :=
  Over.homMk
    (IsOpenImmersion.lift (overlapι C' C) (overlapι C C')
      (le_of_eq ((range_overlapι C C').trans
        ((Set.inter_comm _ _).trans (range_overlapι C' C).symm))))
    (by
      change _ ≫ pullback.snd (overlapObj C' C).hom f = pullback.snd (overlapObj C C').hom f
      rw [← overlapι_hom C' C, ← Category.assoc, IsOpenImmersion.lift_fac, overlapι_hom])

@[reassoc (attr := simp)]
theorem localTransition_fac (C C' : OpenChart f D) :
    (localTransition C C').left ≫ overlapι C' C = overlapι C C' :=
  IsOpenImmersion.lift_fac _ _ _

@[simp]
theorem localTransition_self (C : OpenChart f D) : localTransition C C = 𝟙 _ := by
  apply Over.OverMorphism.ext
  rw [← cancel_mono (overlapι C C)]
  exact (localTransition_fac C C).trans (Category.id_comp _).symm

@[simp]
theorem localTransition_inv (C C' : OpenChart f D) :
    localTransition C C' ≫ localTransition C' C = 𝟙 _ := by
  apply Over.OverMorphism.ext
  rw [← cancel_mono (overlapι C C')]
  change ((localTransition C C').left ≫ (localTransition C' C).left) ≫
    overlapι C C' = (𝟙 _) ≫ overlapι C C'
  rw [Category.assoc, localTransition_fac, localTransition_fac, Category.id_comp]

/-- The recovered overlap is an actual open subdatum of `D`. -/
def overlapDatumMap (C C' : OpenChart f D) :
    DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) (overlapObj C C') ⟶ D :=
  (overPseudofunctor.toDescentData (fun _ : PUnit.{1} ↦ f)).map
      (overlapInclusion C C') ≫ C.map

theorem localTransition_map (C C' : OpenChart f D) :
    localTransition C C' ≫ (overlapDatumMap C' C).hom PUnit.unit =
      (overlapDatumMap C C').hom PUnit.unit := by
  apply Over.OverMorphism.ext
  exact localTransition_fac C C'

/-- The identity on the intersection is compatible with the original descent
comparisons. This fixes the morphism which will be passed to `descendHom`. -/
theorem localTransition_comm (C C' : OpenChart f D)
    {T : Scheme.{u}} (q : T ⟶ S) (a b : T ⟶ X)
    (ha : a ≫ f = q) (hb : b ≫ f = q) :
    (Over.pullback a).map (localTransition C C') ≫
        (DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f)
          (overlapObj C' C)).hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb =
      (DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f)
          (overlapObj C C')).hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb ≫
        (Over.pullback b).map (localTransition C C') := by
  let m := overlapDatumMap C C'
  let m' := overlapDatumMap C' C
  letI : IsOpenImmersion (m'.hom PUnit.unit).left :=
    inferInstanceAs (IsOpenImmersion (overlapι C' C))
  letI : Mono (m'.hom PUnit.unit) := Over.mono_of_mono_left _
  letI : IsOpenImmersion ((Over.pullback b).map (m'.hom PUnit.unit)).left :=
    isOpenImmersion_map (f := b) (m'.hom PUnit.unit)
  letI : Mono ((Over.pullback b).map (m'.hom PUnit.unit)) := Over.mono_of_mono_left _
  have hm' : (Over.pullback a).map (m'.hom PUnit.unit) ≫
        D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb =
      (DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) (overlapObj C' C)).hom
        q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb ≫
        (Over.pullback b).map (m'.hom PUnit.unit) :=
    m'.comm q a b ha hb
  have hm : (Over.pullback a).map (m.hom PUnit.unit) ≫
        D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb =
      (DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) (overlapObj C C')).hom
        q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb ≫
        (Over.pullback b).map (m.hom PUnit.unit) :=
    m.comm q a b ha hb
  have hf : localTransition C C' ≫ m'.hom PUnit.unit = m.hom PUnit.unit :=
    localTransition_map C C'
  apply (cancel_mono ((Over.pullback b).map (m'.hom PUnit.unit))).mp
  calc
    ((Over.pullback a).map (localTransition C C') ≫ _) ≫
        (Over.pullback b).map (m'.hom PUnit.unit) =
      (Over.pullback a).map (localTransition C C') ≫
        ((Over.pullback a).map (m'.hom PUnit.unit) ≫
          D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb) := by
        rw [Category.assoc, ← hm']
        rfl
    _ = (Over.pullback a).map (m.hom PUnit.unit) ≫ D.hom q a b ha hb := by
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hf]
      rfl
    _ = _ := hm
    _ = _ := by
      rw [← hf, CategoryTheory.Functor.map_comp, Category.assoc]
      rfl

/-- The canonical descent-data morphism induced by the identity on the common
open subset upstairs. -/
def localTransitionDatum (C C' : OpenChart f D) :
    DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) (overlapObj C C') ⟶
      DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) (overlapObj C' C) where
  hom _ := localTransition C C'
  comm _ q _ _ a b ha hb := localTransition_comm C C' q a b ha hb

/-- The actual transition map over `S`, obtained by fpqc descent of the identity
on the common open subset. -/
def transitionOver (C C' : OpenChart f D) : overlapObj C C' ⟶ overlapObj C' C :=
  descendHom (𝒰 := SemiRepresentableFamily.Over.ofArrows
    (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f)) (singleton_fpqc f) (localTransitionDatum C C')

/-- The scheme morphism used for the `t` field of the gluing datum. -/
abbrev transition (C C' : OpenChart f D) : (overlap C C' : Scheme) ⟶ overlap C' C :=
  (transitionOver C C').left

/-- Pullback recovers the specified overlap identity, including its second
projection to `X`. -/
theorem transitionOver_pullback (C C' : OpenChart f D) :
    (Over.pullback f).map (transitionOver C C') = localTransition C C' := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
    rw [pullback.lift_fst]
    exact descendHom_fac (𝒰 := SemiRepresentableFamily.Over.ofArrows
      (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f)) (singleton_fpqc f)
      (localTransitionDatum C C') PUnit.unit
  · change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd]
    exact (Over.w (localTransition C C')).symm

@[reassoc]
theorem transition_fac (C C' : OpenChart f D) :
    pullback.fst (overlapObj C C').hom f ≫ transition C C' =
      (localTransition C C').left ≫ pullback.fst (overlapObj C' C).hom f :=
  descendHom_fac (𝒰 := SemiRepresentableFamily.Over.ofArrows
    (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f)) (singleton_fpqc f)
    (localTransitionDatum C C') PUnit.unit

/-- The descended transition is the identity after inclusion in the original
descent datum. -/
theorem transitionDatum_fac (C C' : OpenChart f D) :
    (overPseudofunctor.toDescentData (fun _ : PUnit.{1} ↦ f)).map
        (transitionOver C C') ≫ overlapDatumMap C' C = overlapDatumMap C C' := by
  apply DescentData.hom_ext
  rintro ⟨⟩
  change (Over.pullback f).map (transitionOver C C') ≫
    (overlapDatumMap C' C).hom PUnit.unit = (overlapDatumMap C C').hom PUnit.unit
  rw [transitionOver_pullback]
  exact localTransition_map C C'

theorem transition_chart_fac (C C' : OpenChart f D) {T : Over S}
    (g : T ⟶ overlapObj C C') :
    (overPseudofunctor.toDescentData (fun _ : PUnit.{1} ↦ f)).map
        (g ≫ transitionOver C C' ≫ overlapInclusion C' C) ≫ C'.map =
      (overPseudofunctor.toDescentData (fun _ : PUnit.{1} ↦ f)).map
        (g ≫ overlapInclusion C C') ≫ C.map := by
  have h := congrArg
    (fun k ↦ (overPseudofunctor.toDescentData (fun _ : PUnit.{1} ↦ f)).map g ≫ k)
    (transitionDatum_fac C C')
  simpa only [CategoryTheory.Functor.map_comp, Category.assoc, overlapDatumMap] using h

/-- Equality of maps into an effective open chart can be tested after
base change and inclusion in the original datum. -/
theorem chart_hom_ext (C : OpenChart f D) {T : Over S} {g h : T ⟶ C.obj}
    (he : (overPseudofunctor.toDescentData (fun _ : PUnit.{1} ↦ f)).map g ≫ C.map =
      (overPseudofunctor.toDescentData (fun _ : PUnit.{1} ↦ f)).map h ≫ C.map) : g = h := by
  obtain ⟨H⟩ := fullyFaithfulOfFpqcCover (𝒰 := SemiRepresentableFamily.Over.ofArrows
    (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f)) (singleton_fpqc f)
  apply H.map_injective
  apply DescentData.hom_ext
  rintro ⟨⟩
  letI : IsOpenImmersion (C.map.hom PUnit.unit).left := C.isOpenImmersion
  letI : Mono (C.map.hom PUnit.unit) := Over.mono_of_mono_left _
  apply (cancel_mono (C.map.hom PUnit.unit)).mp
  exact congrArg (fun k ↦ k.hom PUnit.unit) he

@[simp]
theorem transition_self (C : OpenChart f D) : transition C C = 𝟙 _ := by
  apply (cancel_epi (pullback.fst (overlapObj C C).hom f)).mp
  rw [transition_fac, localTransition_self]
  rfl

@[reassoc (attr := simp)]
theorem transition_inv (C C' : OpenChart f D) :
    transition C C' ≫ transition C' C = 𝟙 _ := by
  apply (cancel_epi (pullback.fst (overlapObj C C').hom f)).mp
  rw [← Category.assoc, transition_fac, Category.assoc, transition_fac,
    ← Category.assoc]
  have h := congrArg (fun g ↦ g.left) (localTransition_inv C C')
  change (localTransition C C').left ≫ (localTransition C' C).left = 𝟙 _ at h
  rw [h]
  exact (Category.comp_id _).symm

theorem preimage_overlap_on_pullback (C C' C'' : OpenChart f D) :
    pullback.fst (overlapObj C C').hom f ⁻¹ᵁ
        ((overlap C C').ι ⁻¹ᵁ overlap C C'') =
      overlapι C C' ⁻¹ᵁ C''.ι.opensRange := by
  let k := ((Over.pullback f).map (overlapInclusion C C')).left
  have hk : k ≫ pullback.fst C.obj.hom f =
      pullback.fst (overlapObj C C').hom f ≫ (overlap C C').ι :=
    pullback.lift_fst _ _ _
  rw [← Scheme.Hom.comp_preimage, ← hk, Scheme.Hom.comp_preimage, preimage_overlap]
  rfl

/-- On a double overlap, the third chart cuts out the same open subset in
either coordinate system. -/
theorem transition_preimage_overlap (C C' C'' : OpenChart f D) :
    transition C C' ⁻¹ᵁ ((overlap C' C).ι ⁻¹ᵁ overlap C' C'') =
      (overlap C C').ι ⁻¹ᵁ overlap C C'' := by
  apply SetLike.coe_injective
  apply (pullback.fst (overlapObj C C').hom f).surjective.preimage_injective
  have h : pullback.fst (overlapObj C C').hom f ⁻¹ᵁ
        (transition C C' ⁻¹ᵁ ((overlap C' C).ι ⁻¹ᵁ overlap C' C'')) =
      pullback.fst (overlapObj C C').hom f ⁻¹ᵁ
        ((overlap C C').ι ⁻¹ᵁ overlap C C'') := by
    rw [← Scheme.Hom.comp_preimage, transition_fac, Scheme.Hom.comp_preimage,
      preimage_overlap_on_pullback, preimage_overlap_on_pullback,
      ← Scheme.Hom.comp_preimage, localTransition_fac]
  exact congrArg SetLike.coe h

/-- The transition to the second chart factors through its overlap with the
third chart on the triple intersection. -/
theorem tripleTransition_range (C C' C'' : OpenChart f D) :
    Set.range (pullback.fst (overlap C C').ι (overlap C C'').ι ≫
      transition C C' ≫ (overlap C' C).ι) ⊆ Set.range (overlap C' C'').ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  have hx : pullback.fst (overlap C C').ι (overlap C C'').ι x ∈
      (overlap C C').ι ⁻¹ᵁ overlap C C'' := by
    change (overlap C C').ι
      (pullback.fst (overlap C C').ι (overlap C C'').ι x) ∈ overlap C C''
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact (pullback.snd (overlap C C').ι (overlap C C'').ι x).property
  rw [← transition_preimage_overlap C C' C''] at hx
  exact hx

/-- The actual restricted transition map `t′`, built from the two projections
and the canonical lift into the third overlap. -/
def tripleTransition (C C' C'' : OpenChart f D) :
    pullback (overlap C C').ι (overlap C C'').ι ⟶
      pullback (overlap C' C'').ι (overlap C' C).ι :=
  pullback.lift
    (IsOpenImmersion.lift (overlap C' C'').ι
      (pullback.fst (overlap C C').ι (overlap C C'').ι ≫
        transition C C' ≫ (overlap C' C).ι) (tripleTransition_range C C' C''))
    (pullback.fst (overlap C C').ι (overlap C C'').ι ≫ transition C C')
    (by rw [IsOpenImmersion.lift_fac, Category.assoc])

@[reassoc (attr := simp)]
theorem tripleTransition_fac (C C' C'' : OpenChart f D) :
    tripleTransition C C' C'' ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ transition C C' :=
  pullback.lift_snd _ _ _

/-- The two routes from the first chart to the third chart agree on the
triple intersection, as maps into the third chart. -/
@[reassoc]
theorem tripleTransition_cocycle (C C' C'' : OpenChart f D) :
    tripleTransition C C' C'' ≫ pullback.fst _ _ ≫
        transition C' C'' ≫ (overlap C'' C').ι =
      pullback.snd (overlap C C').ι (overlap C C'').ι ≫
        transition C C'' ≫ (overlap C'' C).ι := by
  let T : Over S := Over.mk
    (pullback.fst (overlap C C').ι (overlap C C'').ι ≫ (overlapObj C C').hom)
  let p : T ⟶ overlapObj C C' :=
    Over.homMk (pullback.fst (overlap C C').ι (overlap C C'').ι)
  let r : T ⟶ overlapObj C C'' :=
    Over.homMk (pullback.snd (overlap C C').ι (overlap C C'').ι) (by
      simpa only [T, overlapObj, Over.mk_hom, Category.assoc] using
        congrArg (fun k ↦ k ≫ C.obj.hom)
          (pullback.condition (f := (overlap C C').ι) (g := (overlap C C'').ι)).symm)
  have hs₀ : tripleTransition C C' C'' ≫ pullback.fst _ _ ≫ (overlap C' C'').ι =
      pullback.fst (overlap C C').ι (overlap C C'').ι ≫
        transition C C' ≫ (overlap C' C).ι := by
    rw [pullback.condition, tripleTransition_fac_assoc]
  let s : T ⟶ overlapObj C' C'' :=
    Over.homMk (tripleTransition C C' C'' ≫ pullback.fst _ _) (by
      change (tripleTransition C C' C'' ≫ pullback.fst _ _) ≫
          ((overlap C' C'').ι ≫ C'.obj.hom) = T.hom
      calc
        _ = (pullback.fst (overlap C C').ι (overlap C C'').ι ≫ transition C C') ≫
            (overlapObj C' C).hom := by
          simpa only [overlapObj, Over.mk_hom, Category.assoc] using
            congrArg (fun k ↦ k ≫ C'.obj.hom) hs₀
        _ = T.hom := by
          exact congrArg
            (fun k ↦ pullback.fst (overlap C C').ι (overlap C C'').ι ≫ k)
            (Over.w (transitionOver C C')))
  have hs : s ≫ overlapInclusion C' C'' =
      p ≫ transitionOver C C' ≫ overlapInclusion C' C := by
    apply Over.OverMorphism.ext
    simpa only [s, p, overlapInclusion, Over.homMk_left, Over.comp_left,
      Category.assoc] using hs₀
  have hp : p ≫ overlapInclusion C C' = r ≫ overlapInclusion C C'' := by
    apply Over.OverMorphism.ext
    exact pullback.condition
  have he : s ≫ transitionOver C' C'' ≫ overlapInclusion C'' C' =
      r ≫ transitionOver C C'' ≫ overlapInclusion C'' C := by
    apply chart_hom_ext C''
    calc
      _ = (overPseudofunctor.toDescentData (fun _ : PUnit.{1} ↦ f)).map
          (s ≫ overlapInclusion C' C'') ≫ C'.map := transition_chart_fac C' C'' s
      _ = (overPseudofunctor.toDescentData (fun _ : PUnit.{1} ↦ f)).map
          (p ≫ transitionOver C C' ≫ overlapInclusion C' C) ≫ C'.map := by rw [hs]
      _ = (overPseudofunctor.toDescentData (fun _ : PUnit.{1} ↦ f)).map
          (p ≫ overlapInclusion C C') ≫ C.map := transition_chart_fac C C' p
      _ = (overPseudofunctor.toDescentData (fun _ : PUnit.{1} ↦ f)).map
          (r ≫ overlapInclusion C C'') ≫ C.map := by rw [hp]
      _ = _ := (transition_chart_fac C C'' r).symm
  exact congrArg (fun k ↦ k.left) he

/-- The cyclic law required by Mathlib's native gluing datum. -/
theorem tripleTransition_cycle (C C' C'' : OpenChart f D) :
    tripleTransition C C' C'' ≫ tripleTransition C' C'' C ≫
      tripleTransition C'' C C' = 𝟙 _ := by
  apply (cancel_mono (pullback.snd (overlap C C').ι (overlap C C'').ι ≫
    (overlap C C'').ι)).mp
  simp only [Category.assoc, Category.id_comp]
  rw [tripleTransition_fac_assoc, tripleTransition_cocycle,
    tripleTransition_fac_assoc, transition_inv_assoc, pullback.condition]

/-- Native scheme gluing data constructed from effective open charts. Every
data field is the specified chart, descended image open, or descended identity. -/
def glueData {J : Type u} (C : J → OpenChart f D) : Scheme.GlueData.{u} where
  J := J
  U i := (C i).obj.left
  V ij := overlap (C ij.1) (C ij.2)
  f i j := (overlap (C i) (C j)).ι
  f_id i := by
    rw [overlap_self]
    exact (Scheme.topIso _).isIso_hom
  t i j := transition (C i) (C j)
  t_id i := transition_self (C i)
  t' i j k := tripleTransition (C i) (C j) (C k)
  t_fac i j k := tripleTransition_fac (C i) (C j) (C k)
  cocycle i j k := tripleTransition_cycle (C i) (C j) (C k)
  f_open i j := inferInstance

/-- The actual open cover of the component of `D` given by the effective
charts. Its objects and arrows are the specified pullbacks and embeddings. -/
@[simps! I₀ X f]
def upstairsCover {J : Type u} (C : J → OpenChart f D)
    (hC : ∀ v : (D.obj PUnit.unit).left, ∃ i, v ∈ Set.range (C i).ι) :
    Scheme.OpenCover (D.obj PUnit.unit).left where
  I₀ := J
  X i := pullback (C i).obj.hom f
  f i := (C i).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨hC, fun _ ↦ inferInstance⟩

variable {J : Type u} (C : J → OpenChart f D)

/-- The chart structure morphisms agree along the descended transitions. -/
theorem structure_compatible (i j : J) :
    (overlap (C i) (C j)).ι ≫ (C i).obj.hom =
      (transition (C i) (C j) ≫ (overlap (C j) (C i)).ι) ≫ (C j).obj.hom :=
  (Over.w (transitionOver (C i) (C j))).symm

/-- Glue the given structure morphisms to the base by the colimit universal property. -/
def toBase : (glueData C).glued ⟶ S :=
  Multicoequalizer.desc (glueData C).toGlueData.diagram S
    (fun i ↦ (C i).obj.hom) (fun ⟨i, j⟩ ↦ structure_compatible C i j)

@[reassoc (attr := simp)]
theorem ι_toBase (i : J) : (glueData C).ι i ≫ toBase C = (C i).obj.hom :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- The effective model has precisely the native glued scheme as its underlying scheme. -/
def model : Over S := Over.mk (toBase C)

/-- Each supplied chart embeds into the glued model over the original base. -/
def chart (i : J) : (C i).obj ⟶ model C :=
  Over.homMk ((glueData C).ι i) (ι_toBase C i)

instance (i : J) : IsOpenImmersion (chart C i).left :=
  inferInstanceAs (IsOpenImmersion ((glueData C).ι i))

/-- The base changes of the glued chart embeddings cover the base-changed model. -/
def gluedUpstairsCover : Scheme.OpenCover (pullback (toBase C) f) where
  I₀ := J
  X i := pullback (C i).obj.hom f
  f i := ((Over.pullback f).map (chart C i)).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i ↦ isOpenImmersion_map (chart C i)⟩
    intro z
    obtain ⟨i, y, hy⟩ := (glueData C).ι_jointly_surjective
      (pullback.fst (toBase C) f z)
    refine ⟨i, ?_⟩
    change z ∈ Set.range (((Over.pullback f).map (chart C i)).left)
    rw [range_map]
    exact ⟨y, hy⟩

/-- The two maps to the gluing agree on the actual upstairs intersection. -/
theorem toGlued_compatible (i j : J) :
    pullback.fst (C i).ι (C j).ι ≫ pullback.fst (C i).obj.hom f ≫ (glueData C).ι i =
      pullback.snd (C i).ι (C j).ι ≫ pullback.fst (C j).obj.hom f ≫
        (glueData C).ι j := by
  let e := overlapPullbackIso (C i) (C j)
  have hi : e.hom ≫ pullback.fst (C i).ι (C j).ι =
      ((Over.pullback f).map (overlapInclusion (C i) (C j))).left := by
    apply (cancel_mono (C i).ι).mp
    exact overlapPullbackIso_fac (C i) (C j)
  have hj : e.hom ≫ pullback.snd (C i).ι (C j).ι =
      (localTransition (C i) (C j)).left ≫
        ((Over.pullback f).map (overlapInclusion (C j) (C i))).left := by
    apply (cancel_mono (C j).ι).mp
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hi]
    exact (localTransition_fac (C i) (C j)).symm
  apply (cancel_epi e.hom).mp
  simp only [← Category.assoc, hi, hj]
  change (pullback.lift _ _ _) ≫ pullback.fst (C i).obj.hom f ≫ _ =
    ((localTransition (C i) (C j)).left ≫ pullback.lift _ _ _) ≫
      pullback.fst (C j).obj.hom f ≫ _
  simp only [Category.assoc, pullback.lift_fst_assoc]
  rw [← transition_fac_assoc]
  exact (congrArg
    (fun k ↦ pullback.fst (overlapObj (C i) (C j)).hom f ≫ k)
    ((glueData C).glue_condition i j)).symm

variable (hC : ∀ v : (D.obj PUnit.unit).left, ∃ i, v ∈ Set.range (C i).ι)

/-- Glue the local first projections followed by the chart embeddings. -/
def toGlued : (D.obj PUnit.unit).left ⟶ (glueData C).glued :=
  (upstairsCover C hC).glueMorphisms
    (fun i ↦ pullback.fst (C i).obj.hom f ≫ (glueData C).ι i)
    (toGlued_compatible C)

@[reassoc (attr := simp)]
theorem ι_toGlued (i : J) :
    (C i).ι ≫ toGlued C hC = pullback.fst (C i).obj.hom f ≫ (glueData C).ι i :=
  (upstairsCover C hC).ι_glueMorphisms _ _ i

/-- The glued comparison respects the structure map to the base. -/
theorem toGlued_toBase : toGlued C hC ≫ toBase C = (D.obj PUnit.unit).hom ≫ f := by
  apply (upstairsCover C hC).hom_ext
  intro i
  change (C i).ι ≫ toGlued C hC ≫ toBase C =
    (C i).ι ≫ (D.obj PUnit.unit).hom ≫ f
  rw [ι_toGlued_assoc, ι_toBase]
  exact (pullback.condition (f := (C i).obj.hom) (g := f)).trans
    (congrArg (fun k ↦ k ≫ f) (Over.w ((C i).map.hom PUnit.unit))).symm

/-- The canonical comparison with the pullback of the glued model. -/
def comparison : D.obj PUnit.unit ⟶ (Over.pullback f).obj (model C) :=
  Over.homMk (pullback.lift (toGlued C hC) (D.obj PUnit.unit).hom
    (toGlued_toBase C hC)) (pullback.lift_snd _ _ _)

/-- On each effective open subdatum the comparison is the base change of its
specified embedding in the gluing. -/
theorem ι_comparison (i : J) :
    (C i).map.hom PUnit.unit ≫ comparison C hC = (Over.pullback f).map (chart C i) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (C i).ι ≫ (pullback.lift _ _ _) ≫ pullback.fst (toBase C) f = _
    simp only [chart, model, Over.mk_hom, Over.homMk_left,
      pullback.lift_fst]
    exact ι_toGlued C hC i
  · change (C i).ι ≫ (pullback.lift _ _ _) ≫ pullback.snd (toBase C) f = _
    simp only [model, Over.mk_hom, Over.homMk_left,
      pullback.lift_snd]
    exact Over.w ((C i).map.hom PUnit.unit)

omit hC in
/-- The original chart maps agree on intersections of the base-changed glued charts.
The factor through the descended overlap is obtained from its pullback universal property. -/
theorem fromGlued_compatible (i j : J) :
    pullback.fst (((Over.pullback f).map (chart C i)).left)
        (((Over.pullback f).map (chart C j)).left) ≫ (C i).ι =
      pullback.snd (((Over.pullback f).map (chart C i)).left)
        (((Over.pullback f).map (chart C j)).left) ≫ (C j).ι := by
  let ki := ((Over.pullback f).map (chart C i)).left
  let kj := ((Over.pullback f).map (chart C j)).left
  let p := pullback.fst ki kj
  let r := pullback.snd ki kj
  have H : IsPullback (overlap (C i) (C j)).ι
      (transition (C i) (C j) ≫ (overlap (C j) (C i)).ι)
      ((glueData C).ι i) ((glueData C).ι j) :=
    IsPullback.of_isLimit ((glueData C).vPullbackConeIsLimit i j)
  have hp : ki ≫ pullback.fst (toBase C) f =
      pullback.fst (C i).obj.hom f ≫ (glueData C).ι i := pullback.lift_fst _ _ _
  have hr : kj ≫ pullback.fst (toBase C) f =
      pullback.fst (C j).obj.hom f ≫ (glueData C).ι j := pullback.lift_fst _ _ _
  have hw : (p ≫ pullback.fst (C i).obj.hom f) ≫ (glueData C).ι i =
      (r ≫ pullback.fst (C j).obj.hom f) ≫ (glueData C).ι j := by
    rw [Category.assoc, ← hp, ← Category.assoc, pullback.condition, Category.assoc, hr,
      Category.assoc]
  let l := H.lift (p ≫ pullback.fst (C i).obj.hom f)
    (r ≫ pullback.fst (C j).obj.hom f) hw
  have hl : l ≫ (overlap (C i) (C j)).ι = p ≫ pullback.fst (C i).obj.hom f :=
    H.lift_fst _ _ _
  have hl' : l ≫ transition (C i) (C j) ≫ (overlap (C j) (C i)).ι =
      r ≫ pullback.fst (C j).obj.hom f := H.lift_snd _ _ _
  have hx : p ≫ pullback.snd (C i).obj.hom f =
      r ≫ pullback.snd (C j).obj.hom f := by
    have h := congrArg (fun k ↦ k ≫ pullback.snd (toBase C) f)
      (pullback.condition (f := ki) (g := kj))
    simpa only [Category.assoc, p, r, ki, kj, Over.pullback_map_left, model, Over.mk_hom,
      Over.homMk_left, pullback.lift_snd] using h
  let m : pullback ki kj ⟶ pullback (overlapObj (C i) (C j)).hom f :=
    pullback.lift l (p ≫ pullback.snd (C i).obj.hom f) (by
      change l ≫ (overlap (C i) (C j)).ι ≫ (C i).obj.hom = _
      rw [← Category.assoc, hl, Category.assoc, pullback.condition, Category.assoc])
  have hm : m ≫ ((Over.pullback f).map (overlapInclusion (C i) (C j))).left = p := by
    apply pullback.hom_ext
    · change m ≫ (pullback.lift _ _ _) ≫ pullback.fst (C i).obj.hom f = _
      simpa only [m, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst,
        overlapInclusion, Over.homMk_left] using hl
    · change m ≫ (pullback.lift _ _ _) ≫ pullback.snd (C i).obj.hom f = _
      simp [m]
  have hm' : m ≫ (localTransition (C i) (C j)).left ≫
      ((Over.pullback f).map (overlapInclusion (C j) (C i))).left = r := by
    apply pullback.hom_ext
    · change (m ≫ (localTransition (C i) (C j)).left ≫ pullback.lift _ _ _) ≫
        pullback.fst (C j).obj.hom f = _
      simp only [Category.assoc, pullback.lift_fst, overlapInclusion, Over.homMk_left]
      rw [← transition_fac_assoc]
      simpa only [m, pullback.lift_fst_assoc] using hl'
    · change (m ≫ (localTransition (C i) (C j)).left ≫ pullback.lift _ _ _) ≫
        pullback.snd (C j).obj.hom f = _
      simp only [Category.assoc, pullback.lift_snd]
      have hlocal : (localTransition (C i) (C j)).left ≫
          pullback.snd (overlapObj (C j) (C i)).hom f =
        pullback.snd (overlapObj (C i) (C j)).hom f := Over.w _
      rw [hlocal, pullback.lift_snd]
      exact hx
  calc
    p ≫ (C i).ι = m ≫ overlapι (C i) (C j) := by
      rw [overlapι, ← Category.assoc, hm]
    _ = m ≫ (localTransition (C i) (C j)).left ≫ overlapι (C j) (C i) := by
      rw [localTransition_fac]
    _ = r ≫ (C j).ι := by
      simpa only [overlapι, Category.assoc] using
        congrArg (fun k ↦ k ≫ (C j).ι) hm'

/-- Glue the original chart embeddings on the explicit cover of the pulled-back gluing. -/
def fromGlued : pullback (toBase C) f ⟶ (D.obj PUnit.unit).left :=
  (gluedUpstairsCover C).glueMorphisms (fun i ↦ (C i).ι) (fromGlued_compatible C)

@[reassoc (attr := simp)]
theorem chart_fromGlued (i : J) :
    ((Over.pullback f).map (chart C i)).left ≫ fromGlued C = (C i).ι :=
  (gluedUpstairsCover C).ι_glueMorphisms _ _ i

/-- The reverse comparison lies over `X`. -/
theorem fromGlued_hom :
    fromGlued C ≫ (D.obj PUnit.unit).hom = pullback.snd (toBase C) f := by
  apply (gluedUpstairsCover C).hom_ext
  intro i
  exact (chart_fromGlued_assoc C i _).trans
    ((Over.w ((C i).map.hom PUnit.unit)).trans
      (Over.w ((Over.pullback f).map (chart C i))).symm)

/-- The inverse comparison, explicitly glued from the original chart maps. -/
def comparisonInv : (Over.pullback f).obj (model C) ⟶ D.obj PUnit.unit :=
  Over.homMk (fromGlued C) (fromGlued_hom C)

theorem comparison_hom_inv_id : comparison C hC ≫ comparisonInv C = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply (upstairsCover C hC).hom_ext
  intro i
  have h := congrArg Over.Hom.left (ι_comparison C hC i)
  change (C i).ι ≫ (comparison C hC).left =
    ((Over.pullback f).map (chart C i)).left at h
  change (C i).ι ≫ (comparison C hC).left ≫ fromGlued C = (C i).ι ≫ 𝟙 _
  rw [← Category.assoc, h, chart_fromGlued, Category.comp_id]

theorem comparison_inv_hom_id : comparisonInv C ≫ comparison C hC = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply (gluedUpstairsCover C).hom_ext
  intro i
  change ((Over.pullback f).map (chart C i)).left ≫ fromGlued C ≫
      (comparison C hC).left = ((Over.pullback f).map (chart C i)).left ≫ 𝟙 _
  rw [chart_fromGlued_assoc, Category.comp_id]
  exact congrArg Over.Hom.left (ι_comparison C hC i)

/-- The comparison and its explicitly glued inverse identify the component over `X`. -/
def comparisonIso : D.obj PUnit.unit ≅ (Over.pullback f).obj (model C) where
  hom := comparison C hC
  inv := comparisonInv C
  hom_inv_id := comparison_hom_inv_id C hC
  inv_hom_id := comparison_inv_hom_id C hC

/-- Base change of the original open chart cover, with the specified base-change maps. -/
def baseChangeUpstairsCover {T : Scheme.{u}} (a : T ⟶ X) :
    Scheme.OpenCover (pullback (D.obj PUnit.unit).hom a) where
  I₀ := J
  X i := pullback (pullback.snd (C i).obj.hom f) a
  f i := ((Over.pullback a).map ((C i).map.hom PUnit.unit)).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i ↦ isOpenImmersion_map ((C i).map.hom PUnit.unit)⟩
    intro z
    obtain ⟨i, hi⟩ := hC (pullback.fst (D.obj PUnit.unit).hom a z)
    refine ⟨i, ?_⟩
    change z ∈ Set.range (((Over.pullback a).map ((C i).map.hom PUnit.unit)).left)
    rw [range_map]
    exact hi

/-- Compatibility with every descent comparison is checked on the base-changed
chart cover, where it is exactly the supplied chart morphism's compatibility. -/
theorem comparison_comm {T : Scheme.{u}} (q : T ⟶ S) (a b : T ⟶ X)
    (ha : a ≫ f = q) (hb : b ≫ f = q) :
    (Over.pullback a).map (comparison C hC) ≫
        (DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) (model C)).hom
          q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb =
      D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb ≫
        (Over.pullback b).map (comparison C hC) := by
  apply Over.OverMorphism.ext
  apply (baseChangeUpstairsCover C hC a).hom_ext
  intro i
  let E := DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) (C i).obj
  let F := DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) (model C)
  let α := E.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb
  let β := F.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb
  let δ := D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb
  have hc := (C i).map.comm q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb
  change (Over.pullback a).map ((C i).map.hom PUnit.unit) ≫ δ =
    α ≫ (Over.pullback b).map ((C i).map.hom PUnit.unit) at hc
  have he := ((overPseudofunctor.toDescentData (fun _ : PUnit.{1} ↦ f)).map
    (chart C i)).comm q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb
  change (Over.pullback a).map ((Over.pullback f).map (chart C i)) ≫ β =
    α ≫ (Over.pullback b).map ((Over.pullback f).map (chart C i)) at he
  have h : (Over.pullback a).map ((C i).map.hom PUnit.unit) ≫
        ((Over.pullback a).map (comparison C hC) ≫ β) =
      (Over.pullback a).map ((C i).map.hom PUnit.unit) ≫
        (δ ≫ (Over.pullback b).map (comparison C hC)) := by
    calc
      _ = (Over.pullback a).map ((Over.pullback f).map (chart C i)) ≫ β := by
        rw [← Category.assoc, ← Functor.map_comp, ι_comparison]
        rfl
      _ = α ≫ (Over.pullback b).map ((Over.pullback f).map (chart C i)) := he
      _ = (α ≫ (Over.pullback b).map ((C i).map.hom PUnit.unit)) ≫
          (Over.pullback b).map (comparison C hC) := by
        rw [Category.assoc, ← Functor.map_comp, ι_comparison]
      _ = _ := by rw [← hc, Category.assoc]
  exact congrArg Over.Hom.left h

/-- The glued model recovers the original descent datum, with the preceding local
formula fixing the comparison and the explicit reverse gluing fixing its inverse. -/
def descentIso : D ≅ DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) (model C) :=
  Pseudofunctor.DescentData.isoMk (fun _ ↦ comparisonIso C hC)
    (fun _ q _ _ a b ha hb ↦ comparison_comm C hC q a b ha hb)

end OpenChart

/-- Local effective witnesses are eliminated in `Prop`; the chart uses the
supplied local object and isomorphism, composed with its open inclusion into `D`. -/
theorem exists_openChart_ofLocally (f : X ⟶ S)
    (D : Scheme.DescentData (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f))
    (h : ∀ v : (D.obj PUnit.unit).left,
      ∃ (E : Scheme.DescentData (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f)) (j : E ⟶ D),
        IsOpenImmersion (j.hom PUnit.unit).left ∧
          v ∈ Set.range (j.hom PUnit.unit).left.base ∧ IsEffective E)
    (v : (D.obj PUnit.unit).left) :
    ∃ C : OpenChart f D, v ∈ Set.range C.ι := by
  obtain ⟨E, j, hj, hv, U, ⟨e⟩⟩ := h v
  let eX : (DescentData.ofObj (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) U).obj PUnit.unit ≅
      E.obj PUnit.unit :=
    { hom := e.hom.hom PUnit.unit
      inv := e.inv.hom PUnit.unit
      hom_inv_id := congrArg (fun k ↦ k.hom PUnit.unit) e.hom_inv_id
      inv_hom_id := congrArg (fun k ↦ k.hom PUnit.unit) e.inv_hom_id }
  letI := hj
  letI : IsIso eX.hom.left := ((Over.forget X).mapIso eX).isIso_hom
  let C : OpenChart f D :=
    { obj := U
      map := e.hom ≫ j
      isOpenImmersion := by
        change IsOpenImmersion (eX.hom.left ≫ (j.hom PUnit.unit).left)
        infer_instance }
  refine ⟨C, ?_⟩
  rcases hv with ⟨w, rfl⟩
  refine ⟨eX.inv.left w, ?_⟩
  change (eX.hom.left ≫ (j.hom PUnit.unit).left) (eX.inv.left w) = _
  rw [← Scheme.Hom.comp_apply, ← Category.assoc]
  simp

/-- Assemble a small family only inside an existential proof. The witnesses
are supplied by the hypothesis; no data definition selects effective objects. -/
theorem exists_openChartCover_ofLocally (f : X ⟶ S)
    (D : Scheme.DescentData (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f))
    (h : ∀ v : (D.obj PUnit.unit).left,
      ∃ (E : Scheme.DescentData (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f)) (j : E ⟶ D),
        IsOpenImmersion (j.hom PUnit.unit).left ∧
          v ∈ Set.range (j.hom PUnit.unit).left.base ∧ IsEffective E) :
    ∃ C : (D.obj PUnit.unit).left → OpenChart f D,
      ∀ v, v ∈ Set.range (C v).ι := by
  exact Classical.axiomOfChoice (exists_openChart_ofLocally f D h)

/-- The local-effectivity hypothesis produces the native gluing datum with
its actual chart objects, overlaps and transitions, and a cover of the original
datum upstairs. The concluding global-effectivity argument can use `G.glued`. -/
theorem exists_glueData_ofLocally (f : X ⟶ S) [Surjective f] [QuasiCompact f] [Flat f]
    (D : Scheme.DescentData (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f))
    (h : ∀ v : (D.obj PUnit.unit).left,
      ∃ (E : Scheme.DescentData (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f)) (j : E ⟶ D),
        IsOpenImmersion (j.hom PUnit.unit).left ∧
          v ∈ Set.range (j.hom PUnit.unit).left.base ∧ IsEffective E) :
    ∃ (C : (D.obj PUnit.unit).left → OpenChart f D) (G : Scheme.GlueData.{u}),
      (∀ v, v ∈ Set.range (C v).ι) ∧ G = OpenChart.glueData C := by
  obtain ⟨C, hC⟩ := exists_openChartCover_ofLocally f D h
  exact ⟨C, OpenChart.glueData C, hC, rfl⟩

/-- A descent datum relative to a surjective, quasi-compact, flat morphism is effective
if every point has an effective open subdatum containing it. -/
theorem ofLocally {X S : Scheme.{u}} (f : X ⟶ S) [Surjective f] [QuasiCompact f] [Flat f]
    (D : Scheme.DescentData (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f))
    (h : ∀ v : (D.obj PUnit.unit).left,
      ∃ (E : Scheme.DescentData (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f)) (j : E ⟶ D),
        IsOpenImmersion (j.hom PUnit.unit).left ∧
          v ∈ Set.range (j.hom PUnit.unit).left.base ∧ IsEffective E) :
    IsEffective D := by
  obtain ⟨C, G, hC, hG⟩ := exists_glueData_ofLocally f D h
  subst G
  exact ⟨OpenChart.model C, ⟨(OpenChart.descentIso C (fun v ↦ ⟨v, hC v⟩)).symm⟩⟩

end

end AlgebraicGeometry.Scheme.DescentData.IsEffective
