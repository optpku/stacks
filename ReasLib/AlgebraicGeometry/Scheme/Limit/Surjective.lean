module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.MorphismBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.Limit.FinitePresentation.StageHom
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

@[expose] public section

open CategoryTheory Limits

universe u v

namespace AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange

/-
Joint surjectivity for a finite family with one common target.  This predicate
is stated on the underlying scheme maps, so the source may vary with the
family index; it is strictly weaker than requiring every member to be
surjective.
-/
def JointlySurjective {ι : Type v} {X : ι → Scheme.{u}} {Y : Scheme.{u}}
    (f : ∀ a, X a ⟶ Y) : Prop :=
  ∀ y : Y, ∃ (a : ι) (x : X a), f a x = y

theorem jointlySurjective_of_forall_surjective
    {ι : Type v} [Nonempty ι] {X : ι → Scheme.{u}} {Y : Scheme.{u}}
    (f : ∀ a, X a ⟶ Y) (h : ∀ a, Surjective (f a)) : JointlySurjective f := by
  intro y
  obtain ⟨a⟩ : Nonempty ι := inferInstance
  letI : Surjective (f a) := h a
  obtain ⟨x, hx⟩ := (f a).surjective y
  exact ⟨a, x, hx⟩

theorem jointlySurjective_mono
    {ι : Type v} {X : ι → Scheme.{u}} {Y : Scheme.{u}}
    {f g : ∀ a, X a ⟶ Y}
    (hfg : ∀ a x, f a x = g a x) (hf : JointlySurjective f) :
    JointlySurjective g := by
  intro y
  obtain ⟨a, x, hx⟩ := hf y
  exact ⟨a, x, (hfg a x).symm.trans hx⟩

/-- The image of a base-changed family is exactly the inverse image of its
union of images. The pullback point used in the reverse implication is
provided by the scheme-theoretic pullback, not a set-theoretic pullback. -/
theorem jointlySurjective_pullback_iff
    {ι : Type v} {X : ι → Scheme.{u}} {Y T : Scheme.{u}}
    (f : ∀ a, X a ⟶ Y) (p : T ⟶ Y) :
    JointlySurjective (fun a ↦ pullback.snd (f a) p) ↔
      ∀ z : T, ∃ a, p z ∈ Set.range (f a) := by
  constructor
  · intro h z
    obtain ⟨a, x, rfl⟩ := h z
    refine ⟨a, pullback.fst (f a) p x, ?_⟩
    exact congrArg (fun g ↦ g x) (pullback.condition (f := f a))
  · intro h z
    obtain ⟨a, ha⟩ := h z
    have hz : z ∈ Set.range (pullback.snd (f a) p) := by
      rw [Scheme.Pullback.range_snd]
      exact ha
    obtain ⟨x, hx⟩ := hz
    exact ⟨a, x, hx⟩

section FiniteCover

open AlgebraicGeometry.Scheme.Limit.FinitePresentation

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A constructible subset of a specified stage object which contains the
image of its limit pullback contains the image of a later pullback. The base
schemes need not be quasi-compact or quasi-separated. -/
theorem exists_stage_image_subset_of_isConstructible
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    (D : J ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : J} (f : j ⟶ k), IsAffineHom (D.map f)]
    (i : J) (Y : Over (D.obj i)) [CompactSpace Y.left]
    (E : Set Y.left) (hE : Topology.IsConstructible E)
    (hlimit : ∀ z : pullback (C := Scheme.{u}) (c.π.app i) Y.hom,
      pullback.snd (c.π.app i) Y.hom z ∈ E) :
    ∃ j : Over i, ∀ z : pullback (C := Scheme.{u}) (D.map j.hom) Y.hom,
      pullback.snd (D.map j.hom) Y.hom z ∈ E := by
  let F := baseChangeDiagram D i Y ⋙ Over.forget _
  let e := (Over.forget _).mapCone (baseChangeCone D i Y c)
  have he : IsLimit e := isLimitOfPreserves (Over.forget _)
    (baseChangeConeIsLimit D i Y c hc)
  haveI {j k : Over i} (f : j ⟶ k) : IsAffineHom (F.map f) :=
    baseChangeDiagram_isAffineHom D i Y f
  let t : Over i := Over.mk (𝟙 i)
  haveI : CompactSpace (F.obj t) := baseChangeDiagram_compactSpace_of_source D i Y t
  let p : F.obj t ⟶ Y.left := ((baseChangeDiagram D i Y).obj t).hom
  have H : ∀ z : e.pt, e.π.app t z ∉ p ⁻¹' Eᶜ := by
    intro z hz
    have hw := congrArg (fun f : e.pt ⟶ Y.left ↦ f z)
      (baseChangeCone_π_snd D i Y c t)
    exact hz (hw.symm ▸ hlimit z)
  obtain ⟨j, f, hf⟩ := Scheme.Limit.exists_transition_avoids_of_isConstructible
    F e he t (p ⁻¹' Eᶜ) (p.isConstructible_preimage hE.compl) H
  refine ⟨j, fun z ↦ ?_⟩
  have hw := congrArg (fun g : F.obj j ⟶ Y.left ↦ g z)
    ((baseChangeDiagram D i Y).map f).w
  have hz := hf z
  change ¬ p (F.map f z) ∈ Eᶜ at hz
  exact Classical.not_not.mp (hw ▸ hz)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A finite jointly surjective family descends to one common stage. The
sources may vary, the target and limiting cone are shared, and all base
changes are the specified pullback projections. This includes the empty
family, in which case the conclusion says that the stage target is empty.
Only the stage target is qcqs; the inverse-system bases are arbitrary. -/
theorem exists_jointlySurjective_stage_of_limit
    {J : Type u} [Category.{u} J] [IsCofiltered J]
    (D : J ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : J} (f : j ⟶ k), IsAffineHom (D.map f)]
    (i : J) (Y : Over (D.obj i))
    [CompactSpace Y.left] [QuasiSeparatedSpace Y.left]
    {ι : Type v} [Finite ι] {X : ι → Scheme.{u}}
    (f : ∀ a, X a ⟶ Y.left)
    [∀ a, QuasiCompact (f a)] [∀ a, LocallyOfFinitePresentation (f a)]
    (hlimit : JointlySurjective (fun a ↦
      pullback.snd (f a) (pullback.snd (c.π.app i) Y.hom))) :
    ∃ j : Over i, JointlySurjective (fun a ↦
      pullback.snd (f a) (pullback.snd (D.map j.hom) Y.hom)) := by
  let E : Set Y.left := ⋃ a, Set.range (f a)
  have hE : Topology.IsConstructible E := Topology.IsConstructible.iUnion fun a ↦ by
    simpa only [Set.image_univ] using
      (f a).isConstructible_image Topology.IsConstructible.univ
  have H : ∀ z : pullback (C := Scheme.{u}) (c.π.app i) Y.hom,
      pullback.snd (c.π.app i) Y.hom z ∈ E := by
    intro z
    obtain ⟨a, x, rfl⟩ := hlimit z
    apply Set.mem_iUnion.mpr
    refine ⟨a, pullback.fst (f a) (pullback.snd (c.π.app i) Y.hom) x, ?_⟩
    exact congrArg (fun g ↦ g x) (pullback.condition (f := f a))
  obtain ⟨j, hj⟩ := exists_stage_image_subset_of_isConstructible D c hc i Y E hE H
  refine ⟨j, fun z ↦ ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hj z)
  have hz : z ∈ Set.range (pullback.snd (f a) (pullback.snd (D.map j.hom) Y.hom)) := by
    rw [Scheme.Pullback.range_snd]
    exact ha
  obtain ⟨x, hx⟩ := hz
  exact ⟨a, x, hx⟩

end FiniteCover

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {D : OrderDual I ⥤ Scheme.{u}} {i0 : I} {X0 Y0 : Scheme.{u}}
variable [CompactSpace (D.obj i0)] [QuasiSeparatedSpace (D.obj i0)]
variable [CompactSpace X0] [QuasiSeparatedSpace X0]
variable [CompactSpace Y0] [QuasiSeparatedSpace Y0]
variable [∀ {i i' : I} (h : i ≤ i'), IsAffineHom (D.map (homOfLE h))]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- If a locally finitely presented morphism becomes surjective after base change to the limit
of a directed inverse system, then it becomes surjective after base change to some stage above
the distinguished stage. -/
theorem exists_surjective_stage_of_limitHom
    (s : QcqsMorphismBaseChange D i0 X0 Y0) (h_limit : Surjective s.limitHom)
    (h_finitePresentation : LocallyOfFinitePresentation s.hom) :
    ∃ (i : I) (hi0i : i0 ≤ i), Surjective (s.stageHom i hi0i) := by
  haveI {j k : OrderDual I} (f : j ⟶ k) : IsAffineHom (D.map f) :=
    inferInstanceAs (IsAffineHom (D.map (homOfLE (leOfHom f))))
  letI : LocallyOfFinitePresentation s.hom := h_finitePresentation
  letI : Surjective s.limitHom := h_limit
  letI : ∀ _ : Unit, QuasiCompact s.hom := fun _ ↦ inferInstance
  letI : ∀ _ : Unit, LocallyOfFinitePresentation s.hom := fun _ ↦ h_finitePresentation
  let c := s.limitCone.cone
  let Y : Over (D.obj i0) := Over.mk s.targetMap
  letI : CompactSpace Y.left := inferInstanceAs (CompactSpace Y0)
  letI : QuasiSeparatedSpace Y.left := inferInstanceAs (QuasiSeparatedSpace Y0)
  have H : JointlySurjective (fun _ : Unit ↦
      pullback.snd s.hom (pullback.snd (c.π.app i0) Y.hom)) := by
    apply (jointlySurjective_pullback_iff _ _).mpr
    intro z
    let z' := (pullbackSymmetry (c.π.app i0) s.targetMap).hom z
    obtain ⟨x, hx⟩ := s.limitHom.surjective z'
    refine ⟨(), pullback.fst s.hom (pullback.fst s.targetMap (c.π.app i0)) x, ?_⟩
    have h := congrArg (fun g ↦ g x) (pullback.condition (f := s.hom)
      (g := pullback.fst s.targetMap (c.π.app i0)))
    change _ = pullback.fst s.targetMap (c.π.app i0) (s.limitHom x) at h
    rw [hx] at h
    simpa only [Y, Over.mk_hom, Over.mk_left, z', ← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_fst] using h
  obtain ⟨j, hj⟩ := exists_jointlySurjective_stage_of_limit D c s.limitCone.isLimit
    i0 Y (fun _ : Unit ↦ s.hom) H
  have hstage : Surjective
      (pullback.snd s.hom (pullback.fst s.targetMap (D.map j.hom))) := by
    refine ⟨fun z ↦ ?_⟩
    let z' := (pullbackSymmetry s.targetMap (D.map j.hom)).hom z
    obtain ⟨_, hz⟩ := (jointlySurjective_pullback_iff _ _).mp hj z'
    have hz' : pullback.fst s.targetMap (D.map j.hom) z ∈ Set.range s.hom := by
      simpa only [Y, Over.mk_hom, Over.mk_left, z', ← Scheme.Hom.comp_apply,
        pullbackSymmetry_hom_comp_snd] using hz
    have hz'' : z ∈ Set.range
        (pullback.snd s.hom (pullback.fst s.targetMap (D.map j.hom))) := by
      rw [Scheme.Pullback.range_snd]
      exact hz'
    exact hz''
  refine ⟨j.left, leOfHom j.hom, ?_⟩
  let P : (D.obj j.left ⟶ D.obj i0) → Prop := fun g ↦
    Surjective (pullback.snd s.hom (pullback.fst s.targetMap g))
  have heq := congrArg P (congrArg (fun g ↦ D.map g) (homOfLE_leOfHom j.hom))
  change P (D.map (homOfLE (leOfHom j.hom)))
  exact heq.mpr hstage

/-- Surjectivity persists after passing to a later stage. -/
theorem stageHom_surjective_of_le
    (s : QcqsMorphismBaseChange D i0 X0 Y0)
    {i j : I} (hi : i0 ≤ i) (hij : i ≤ j)
    (hS : Surjective (s.stageHom i hi)) :
    Surjective (s.stageHom j (hi.trans hij)) := by
  let t : s.stageTarget j (hi.trans hij) ⟶ s.stageTarget i hi :=
    pullback.lift
      (pullback.fst s.targetMap (D.map (homOfLE (hi.trans hij))))
      (pullback.snd s.targetMap (D.map (homOfLE (hi.trans hij))) ≫
        D.map (homOfLE hij)) (by
          rw [Category.assoc, ← D.map_comp]
          exact pullback.condition)
  have ht : t ≫ pullback.fst s.targetMap (D.map (homOfLE hi)) =
      pullback.fst s.targetMap (D.map (homOfLE (hi.trans hij))) := by
    exact pullback.lift_fst _ _ _
  have outer : IsPullback
      (pullback.fst s.hom
        (pullback.fst s.targetMap (D.map (homOfLE (hi.trans hij)))))
      (s.stageHom j (hi.trans hij)) s.hom
      (t ≫ pullback.fst s.targetMap (D.map (homOfLE hi))) := by
    rw [ht]
    exact IsPullback.of_hasPullback _ _
  exact MorphismProperty.of_isPullback
    (outer.of_right' (IsPullback.of_hasPullback s.hom
      (pullback.fst s.targetMap (D.map (homOfLE hi))))) hS

/-- Finitely many already established stage certificates can be advanced to
one common stage. This is only a synchronization lemma; it neither proves
property descent from the limit nor asserts joint surjectivity of a cover. -/
theorem exists_common_surjective_stage
    {ι : Type v} [Finite ι]
    (s : ι → QcqsMorphismBaseChange D i0 X0 Y0)
    (h_stage : ∀ a, ∃ (i : I) (hi : i0 ≤ i), Surjective ((s a).stageHom i hi)) :
    ∃ (i : I) (hi0i : i0 ≤ i), ∀ a, Surjective ((s a).stageHom i hi0i) := by
  classical
  letI := Fintype.ofFinite ι
  choose j hj hP using h_stage
  let S : Finset (OrderDual I) :=
    insert (i0 : OrderDual I) (Finset.univ.image (fun a : ι ↦ (j a : OrderDual I)))
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists S
  let kI : I := OrderDual.ofDual k
  have hi0mem : (i0 : OrderDual I) ∈ S := by
    dsimp [S]
    exact Finset.mem_insert_self _ _
  have hik : i0 ≤ kI := leOfHom (hk hi0mem).some
  have hki (a : ι) : j a ≤ kI := by
    apply leOfHom (hk ?_).some
    dsimp [S]
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  refine ⟨kI, hik, fun a ↦ ?_⟩
  simpa only using stageHom_surjective_of_le (s a) (hj a) (hki a) (hP a)

end AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange
