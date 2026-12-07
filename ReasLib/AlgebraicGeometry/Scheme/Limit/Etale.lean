module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.MorphismBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Limit.FinitePresentation
public import ReasLib.RingTheory.Etale.FilteredColimit

@[expose] public section

open CategoryTheory Limits

universe u v

namespace AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {D : OrderDual I ⥤ Scheme.{u}} {i0 : I} {X0 Y0 : Scheme.{u}}
variable [CompactSpace (D.obj i0)] [QuasiSeparatedSpace (D.obj i0)]
variable [CompactSpace X0] [QuasiSeparatedSpace X0]
variable [CompactSpace Y0] [QuasiSeparatedSpace Y0]
variable [∀ {i i' : I} (h : i ≤ i'), IsAffineHom (D.map (homOfLE h))]

/-- Étaleness persists when a descended stage is replaced by a later stage.
The comparison square is the canonical pullback square induced by the
transition map, so this is the form needed by finite-family descent. -/
theorem stageHom_etale_of_le
    (s : QcqsMorphismBaseChange D i0 X0 Y0)
    {i j : I} (hi : i0 ≤ i) (hij : i ≤ j)
    (hE : Etale (s.stageHom i hi)) :
    Etale (s.stageHom j (hi.trans hij)) := by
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
      (pullback.fst s.targetMap (D.map (homOfLE hi))))) hE

/-- Finitely many already established stage certificates can be advanced to
one common stage. This is only a synchronization lemma; it neither proves
property descent from the limit nor asserts joint surjectivity of a cover. -/
theorem exists_common_etale_stage
    {ι : Type v} [Finite ι]
    (s : ι → QcqsMorphismBaseChange D i0 X0 Y0)
    (h_stage : ∀ a, ∃ (i : I) (hi : i0 ≤ i), Etale ((s a).stageHom i hi)) :
    ∃ (i : I) (hi0i : i0 ≤ i), ∀ a, Etale ((s a).stageHom i hi0i) := by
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
  simpa only using stageHom_etale_of_le (s a) (hj a) (hki a) (hP a)

end AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange


namespace AlgebraicGeometry.Scheme.Limit.FinitePresentation

open TopologicalSpace
open scoped TensorProduct

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An affine étale object over an affine inverse limit has an affine étale
stage model. Its algebra is the localized polynomial model from the existing
étale filtered-colimit owner; the comparison is the canonical tensor-product
pullback comparison. -/
theorem exists_etale_stage_of_affine_diagram
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, IsAffine (D.obj i)] (X : Over c.pt) [IsAffine X.left]
    (hX : Etale X.hom) :
    ∃ (i : I) (Xi : Over (D.obj i)), IsAffine Xi.left ∧ Etale Xi.hom ∧
      Nonempty ((Over.pullback (c.π.app i)).obj Xi ≅ X) := by
  classical
  letI : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  letI : Etale X.hom := hX
  let R := Γ(c.pt, ⊤)
  let B := Γ(X.left, ⊤)
  letI : Algebra R B := X.hom.appTop.hom.toAlgebra
  haveI : Algebra.Etale R B :=
    RingHom.etale_algebraMap.mp (HasRingHomProperty.appTop (P := @Etale) X.hom hX)
  let F := D.op ⋙ Scheme.Γ
  let C := Scheme.Γ.mapCocone c.op
  letI : ∀ j : Iᵒᵖ, IsAffine (D.op.obj j).unop :=
    fun j ↦ inferInstanceAs (IsAffine (D.obj j.unop))
  letI : Algebra C.pt B := inferInstanceAs (Algebra R B)
  letI : Algebra.Etale C.pt B := inferInstanceAs (Algebra.Etale R B)
  have hC : IsColimit C := isColimitOfPreserves Scheme.Γ hc.op
  obtain ⟨i, Bi, hBi, hAlg, hEtale, ⟨ei⟩⟩ :=
    CommRingCat.FilteredColimit.Etale.exists_stage F C hC B
  letI := hBi
  letI := hAlg
  let Ri := F.obj i
  letI : Algebra Ri R := CommRingCat.FilteredColimit.stageAlgebra F C i
  letI : Algebra.Etale Ri Bi := hEtale
  let e : R ⊗[Ri] Bi ≃ₐ[R] B := ei.symm
  let k : I := i.unop
  let b : Spec (CommRingCat.of Bi) ⟶ D.obj k :=
    Spec.map (CommRingCat.ofHom (algebraMap Ri Bi)) ≫ (D.obj k).isoSpec.inv
  letI : Etale (Spec.map (CommRingCat.ofHom (algebraMap Ri Bi))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  let Xi : Over (D.obj k) := Over.mk b
  refine ⟨k, Xi, inferInstanceAs (IsAffine (Spec (CommRingCat.of Bi))), ?_, ?_⟩
  · change Etale b
    dsimp only [b]
    infer_instance
  let a : X.left ≅ Spec (CommRingCat.of (R ⊗[Ri] Bi)) :=
    X.left.isoSpec ≪≫ Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  have ha : a.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[Ri] Bi))) =
      X.hom ≫ c.pt.isoSpec.hom := by
    have he : Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[Ri] Bi))) =
        Spec.map X.hom.appTop := by
      rw [← Spec.map_comp]
      congr 1
      ext r
      exact e.commutes r
    change X.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[Ri] Bi))) = _
    rw [he, Scheme.isoSpec_hom_naturality]
  have hp : IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[Ri] Bi))))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : Bi →ₐ[Ri] R ⊗[Ri] Bi).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap Ri R)))
      (Spec.map (CommRingCat.ofHom (algebraMap Ri Bi))) := by
    exact (IsPullback.of_hasPullback _ _).of_iso
      (pullbackSpecIso Ri R Bi) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using (pullbackSpecIso_hom_fst' Ri R Bi).symm)
      (by simpa using (pullbackSpecIso_hom_snd Ri R Bi).symm)
      (by simp) (by simp)
  let g : X.left ⟶ Spec (CommRingCat.of Bi) := a.hom ≫
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : Bi →ₐ[Ri] R ⊗[Ri] Bi).toRingHom)
  have hp' : IsPullback X.hom g (c.π.app k) b :=
    hp.of_iso' a c.pt.isoSpec (Iso.refl _) (D.obj k).isoSpec
      ha (by simp [g])
      (Scheme.isoSpec_hom_naturality (X := c.pt) (Y := D.obj k) (c.π.app k))
      (by simp [b])
  exact ⟨Over.isoMk
    (hp'.flip.isoIsPullback _ _ (IsPullback.of_hasPullback b (c.π.app k))).symm
    (by simp [Xi])⟩


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A finite family of affine étale charts over the inverse images of
specified affine opens has affine étale models at a common stage. -/
theorem exists_etale_models_over_opens_finite
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    {ι : Type v} [Finite ι] (i : I) (U : ι → (D.obj i).Opens)
    (hU : ∀ a, IsAffineOpen (U a))
    (X : ∀ a, Over (opensCone D c i (U a)).pt)
    (hXa : ∀ a, IsAffine (X a).left) (hX : ∀ a, Etale (X a).hom) :
    ∃ (j : Over i) (M : ∀ a, Over ((opensDiagram D i (U a)).obj j)), ∀ a,
      IsAffine (M a).left ∧ Etale (M a).hom ∧
      Nonempty ((Over.pullback ((opensCone D c i (U a)).π.app j)).obj (M a) ≅ X a) := by
  classical
  have H (a : ι) : ∃ (j : Over i) (M : Over ((opensDiagram D i (U a)).obj j)),
      IsAffine M.left ∧ Etale M.hom ∧
      Nonempty ((Over.pullback ((opensCone D c i (U a)).π.app j)).obj M ≅ X a) := by
    letI : IsAffine (X a).left := hXa a
    letI (j : Over i) : IsAffine ((opensDiagram D i (U a)).obj j) := (hU a).preimage _
    exact exists_etale_stage_of_affine_diagram (opensDiagram D i (U a))
      (opensCone D c i (U a)) (isLimitOpensCone D c hc i (U a)) (X a) (hX a)
  choose j M hMa hM e using H
  letI := Fintype.ofFinite ι
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  let f : ∀ a, k ⟶ j a := fun a ↦ (hk (by simp)).some
  let N (a : ι) := (Over.pullback ((opensDiagram D i (U a)).map (f a))).obj (M a)
  refine ⟨k, N, fun a ↦ ?_⟩
  letI : IsAffine (M a).left := hMa a
  letI : IsAffine ((opensDiagram D i (U a)).obj (j a)) := (hU a).preimage _
  letI : IsAffine ((opensDiagram D i (U a)).obj k) := (hU a).preimage _
  letI : Etale (M a).hom := hM a
  refine ⟨?_, ?_, ?_⟩
  · change IsAffine (pullback (M a).hom ((opensDiagram D i (U a)).map (f a)))
    infer_instance
  · change Etale (pullback.snd (M a).hom ((opensDiagram D i (U a)).map (f a)))
    infer_instance
  · exact ⟨((Over.pullbackComp ((opensCone D c i (U a)).π.app k)
        ((opensDiagram D i (U a)).map (f a))).symm.app (M a)) ≪≫
      pullbackCongrIso _ _ ((opensCone D c i (U a)).w (f a)) (M a) ≪≫ (e a).some⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Étale chart models over an arbitrary base, with the specified comparisons
on the whole limit base. Only the source is required to be quasi-compact. -/
theorem exists_finite_etale_chart_models
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    (i : I) (X : Over c.pt) [CompactSpace X.left] (hX : Etale X.hom) :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.left.Opens)
      (j : Over i) (N : ι → Over (D.obj j.left)),
      IsOpenCover U ∧ ∀ a, IsAffineOpen (U a) ∧ IsAffine (N a).left ∧
        Etale (N a).hom ∧ Nonempty ((Over.pullback (c.π.app j.left)).obj (N a) ≅
          Over.mk ((U a).ι ≫ X.hom)) := by
  classical
  letI := hX
  obtain ⟨ι, hι, U, V, hcover, hUV⟩ :=
    exists_finite_adapted_affine_cover (X.hom ≫ c.π.app i)
  letI := hι
  let L (a : ι) := c.π.app i ⁻¹ᵁ V a
  have hUL (a : ι) : U a ≤ X.hom ⁻¹ᵁ L a := by
    simpa only [L, Scheme.Hom.comp_preimage] using (hUV a).2.2
  let A (a : ι) : Over (opensCone D c i (V a)).pt :=
    Over.mk (X.hom.resLE (L a) (U a) (hUL a))
  have hAa (a : ι) : IsAffine (A a).left := (hUV a).1
  have hA (a : ι) : Etale (A a).hom := by dsimp [A]; infer_instance
  obtain ⟨j, M, hM⟩ := exists_etale_models_over_opens_finite D c hc i V
    (fun a ↦ (hUV a).2.1) A hAa hA
  let W (a : ι) := D.map j.hom ⁻¹ᵁ V a
  let N (a : ι) : Over (D.obj j.left) := (Over.map (W a).ι).obj (M a)
  refine ⟨ι, hι, U, j, N, hcover, fun a ↦ ?_⟩
  letI : IsAffine (M a).left := (hM a).1
  letI : Etale (M a).hom := (hM a).2.1
  refine ⟨(hUV a).1, (hM a).1, ?_, ?_⟩
  · dsimp [N]
    infer_instance
  · obtain ⟨e⟩ := (hM a).2.2
    have hp : IsPullback ((opensCone D c i (V a)).π.app j)
        (L a).ι (W a).ι (c.π.app j.left) :=
      IsOpenImmersion.isPullback _ _ _ _ (by simp [L, W])
        (by simp [L, W, ← Scheme.Hom.comp_preimage])
    exact ⟨pullbackOverSquareIso hp (M a) ≪≫ (Over.map (L a).ι).mapIso e ≪≫
      Over.isoMk (Iso.refl _) (by simp [A])⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A qcqs étale object descends over an arbitrary affine-transition system.
The charts come from actual étale algebra models, and their transition maps
and gluing equations descend through the specified cone comparisons. -/
theorem exists_etale_stage_of_qcqs_source
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    (i : I) (X : Over c.pt) [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    (hX : Etale X.hom) :
    ∃ (j : Over i) (M : Over (D.obj j.left)),
      (CompactSpace M.left ∧ QuasiSeparatedSpace M.left ∧
        LocallyOfFinitePresentation M.hom) ∧ Etale M.hom ∧
      Nonempty ((Over.pullback (c.π.app j.left)).obj M ≅ X) := by
  obtain ⟨ι, hι, U, ii, M, hcover, hN⟩ := exists_finite_etale_chart_models D c hc i X hX
  letI := hι
  have hN' (a : ι) : IsAffineOpen (U a) ∧ IsAffine (M a).left ∧
      LocallyOfFinitePresentation (M a).hom ∧
      Nonempty ((Over.pullback (c.π.app ii.left)).obj (M a) ≅
        Over.mk ((U a).ι ≫ X.hom)) := by
    letI : Etale (M a).hom := (hN a).2.2.1
    exact ⟨(hN a).1, (hN a).2.1, inferInstance, (hN a).2.2.2⟩
  obtain ⟨j, N, hN'', hE, e⟩ := exists_stage_from_affine_charts D c hc ii.left M X
    U hcover hN' (@Etale) (fun a ↦ (hN a).2.2.1)
  exact ⟨Over.mk (j.hom ≫ ii.hom), N, hN'', hE, e⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An affine étale object descends to an affine étale object at a stage,
without any quasi-compactness or separation assumption on the bases. Its
structure map need only be locally of finite presentation. -/
theorem exists_affine_etale_stage
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    (i : I) (X : Over c.pt) [IsAffine X.left] (hX : Etale X.hom) :
    ∃ (j : Over i) (M : Over (D.obj j.left)), IsAffine M.left ∧ Etale M.hom ∧
      Nonempty ((Over.pullback (c.π.app j.left)).obj M ≅ X) := by
  obtain ⟨j, M, hM, hE, e⟩ := exists_etale_stage_of_qcqs_source D c hc i X hX
  letI : CompactSpace M.left := hM.1
  letI : QuasiSeparatedSpace M.left := hM.2.1
  obtain ⟨k, N, hN, hNE, eN⟩ := exists_affine_stage_refinement D c hc j.left M X e (@Etale) hE
  exact ⟨Over.mk (k.hom ≫ j.hom), N, hN, hNE, eN⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The affine étale model comparison as an actual map, together with its
equation over the specified cone projection. Its invertibility is proved by
the constructed comparison isomorphism. -/
theorem exists_affine_etale_stage_with_projection
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    (i : I) (X : Over c.pt) [IsAffine X.left] (hX : Etale X.hom) :
    ∃ (j : Over i) (M : Over (D.obj j.left)), IsAffine M.left ∧ Etale M.hom ∧
      ∃ r : pullback M.hom (c.π.app j.left) ⟶ X.left,
        IsIso r ∧ r ≫ X.hom = pullback.snd M.hom (c.π.app j.left) := by
  obtain ⟨j, M, hM, hME, ⟨e⟩⟩ := exists_affine_etale_stage D c hc i X hX
  exact ⟨j, M, hM, hME, e.hom.left, Functor.map_isIso (Over.forget c.pt) e.hom,
    Over.w e.hom⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finitely many affine étale objects have models at one common stage,
including an empty family. All comparisons use the same limiting cone. -/
theorem exists_affine_etale_stage_finite
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    {ι : Type v} [Finite ι] (i : I) (X : ι → Over c.pt)
    [∀ a, IsAffine (X a).left] (hX : ∀ a, Etale (X a).hom) :
    ∃ (j : Over i) (M : ι → Over (D.obj j.left)), ∀ a,
      IsAffine (M a).left ∧ Etale (M a).hom ∧
        Nonempty ((Over.pullback (c.π.app j.left)).obj (M a) ≅ X a) := by
  classical
  choose j M hMa hME e using fun a ↦ exists_affine_etale_stage D c hc i (X a) (hX a)
  letI := Fintype.ofFinite ι
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  let t : ∀ a, k ⟶ j a := fun a ↦ (hk (by simp)).some
  let N (a : ι) := (Over.pullback (D.map (t a).left)).obj (M a)
  refine ⟨k, N, fun a ↦ ?_⟩
  letI : IsAffine (M a).left := hMa a
  letI : Etale (M a).hom := hME a
  refine ⟨?_, ?_, ?_⟩
  · change IsAffine (pullback (M a).hom (D.map (t a).left))
    infer_instance
  · change Etale (pullback.snd (M a).hom (D.map (t a).left))
    infer_instance
  · exact ⟨limitPullbackComparisonIso D c (t a).left (M a) ≪≫ (e a).some⟩

end AlgebraicGeometry.Scheme.Limit.FinitePresentation

namespace AlgebraicGeometry.Scheme.Limit.FinitePresentation

/-- Étaleness of the structure map is preserved by an isomorphism over the base. -/
theorem etale_hom_of_iso {S : Scheme.{u}} {X Y : Over S}
    (e : X ≅ Y) (hY : Etale Y.hom) : Etale X.hom := by
  letI := hY
  haveI : IsIso e.hom.left := Functor.map_isIso (Over.forget S) e.hom
  rw [← Over.w e.hom]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A finitely presented stage object whose specified limit pullback is étale
is étale after a transition. The étale model is descended first; its comparison
with the given model becomes an isomorphism at a later stage. -/
theorem exists_etale_stage_of_pullback
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    (i : I) (X : Over (D.obj i))
    (hX : Scheme.Hom.FinitePresentation X.hom)
    (hE : Etale ((Over.pullback (c.π.app i)).obj X).hom) :
    ∃ (j : I) (f : j ⟶ i), Etale ((Over.pullback (D.map f)).obj X).hom := by
  letI := hX
  letI : IsAffineHom (c.π.app i) := isAffineHom_π_app D c hc i
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  letI : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  let L := (Over.pullback (c.π.app i)).obj X
  haveI : CompactSpace L.left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst X.hom (c.π.app i))
  haveI : QuasiSeparatedSpace L.left :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst X.hom (c.π.app i))
  obtain ⟨j, M, hM, hME, ⟨e⟩⟩ := exists_etale_stage_of_qcqs_source D c hc i L hE
  let A := (Over.pullback (D.map j.hom)).obj X
  haveI : Scheme.Hom.FinitePresentation A.hom := by
    change Scheme.Hom.FinitePresentation (pullback.snd X.hom (D.map j.hom))
    infer_instance
  letI : CompactSpace M.left := hM.1
  letI : QuasiSeparatedSpace M.left := hM.2.1
  letI : LocallyOfFinitePresentation M.hom := hM.2.2
  haveI : Scheme.Hom.FinitePresentation M.hom := by infer_instance
  let α : (Over.pullback (c.π.app j.left)).obj A ≅
      (Over.pullback (c.π.app j.left)).obj M :=
    limitPullbackComparisonIso D c j.hom X ≪≫ e.symm
  obtain ⟨k, f, ψ, hψ⟩ := exists_hom_stage_finite_of_isCofiltered D c hc j.left
    (fun _ : Unit ↦ A) (fun _ : Unit ↦ M) (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) (fun _ ↦ α.hom)
  have hp : IsIso ((Over.pullback (c.π.app k)).map (ψ ())) := by
    have heq : (Over.pullback (c.π.app k)).map (ψ ()) =
        (limitPullbackComparisonIso D c f A).hom ≫ α.hom ≫
          (limitPullbackComparisonIso D c f M).inv := by
      rw [← Category.assoc, ← hψ ()]
      simp
    rw [heq]
    infer_instance
  obtain ⟨l, g, hg⟩ := exists_isIso_stage_of_isIso_pullback D c hc k
    ((Over.pullback (D.map f)).obj A) ((Over.pullback (D.map f)).obj M)
    (by change Scheme.Hom.FinitePresentation (pullback.snd A.hom (D.map f)); infer_instance)
    (by change Scheme.Hom.FinitePresentation (pullback.snd M.hom (D.map f)); infer_instance)
    (ψ ()) hp
  letI := hg
  letI := hME
  have h : Etale ((Over.pullback (D.map g)).obj
      ((Over.pullback (D.map f)).obj A)).hom := by
    apply etale_hom_of_iso (asIso ((Over.pullback (D.map g)).map (ψ ())))
    change Etale (pullback.snd (pullback.snd M.hom (D.map f)) (D.map g))
    infer_instance
  refine ⟨l, g ≫ f ≫ j.hom, ?_⟩
  rw [D.map_comp, D.map_comp]
  apply etale_hom_of_iso ((Over.pullbackComp (D.map g) (D.map f ≫ D.map j.hom)).app X)
  apply etale_hom_of_iso ((Over.pullback (D.map g)).mapIso
    ((Over.pullbackComp (D.map f) (D.map j.hom)).app X))
  exact h

end AlgebraicGeometry.Scheme.Limit.FinitePresentation

namespace AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {D : OrderDual I ⥤ Scheme.{u}} {i0 : I} {X0 Y0 : Scheme.{u}}
variable [CompactSpace (D.obj i0)] [QuasiSeparatedSpace (D.obj i0)]
variable [CompactSpace X0] [QuasiSeparatedSpace X0]
variable [CompactSpace Y0] [QuasiSeparatedSpace Y0]
variable [∀ {i i' : I} (h : i ≤ i'), IsAffineHom (D.map (homOfLE h))]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem etale_pullback_comp {S T R : Scheme.{u}}
    (f : T ⟶ S) (g : R ⟶ T) (X : Over S)
    (h : Etale ((Over.pullback f).obj X).hom) [IsIso g] :
    Etale ((Over.pullback (g ≫ f)).obj X).hom := by
  letI : Etale (pullback.snd X.hom f) := h
  apply FinitePresentation.etale_hom_of_iso ((Over.pullbackComp g f).app X)
  change Etale (pullback.snd (pullback.snd X.hom f) g)
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- If a locally finitely presented morphism becomes étale after base change to the
limit of a directed inverse system, then it becomes étale after base change to some
stage above the distinguished stage. -/
theorem exists_etale_stage_of_limitHom
    (s : QcqsMorphismBaseChange D i0 X0 Y0) (h_limit : Etale s.limitHom)
    (h_finitePresentation : LocallyOfFinitePresentation s.hom) :
    ∃ (i : I) (hi0i : i0 ≤ i), Etale (s.stageHom i hi0i) := by
  letI : LocallyOfFinitePresentation s.hom := h_finitePresentation
  haveI {j k : OrderDual I} (f : j ⟶ k) : IsAffineHom (D.map f) :=
    inferInstanceAs (IsAffineHom (D.map (homOfLE (leOfHom f))))
  let B : Over (D.obj i0) := Over.mk s.targetMap
  let O : Over Y0 := Over.mk s.hom
  let E : Over (OrderDual.toDual i0) ⥤ Over Y0 :=
    FinitePresentation.baseChangeDiagram D i0 B
  let d : Cone (E ⋙ Over.forget Y0) := (Over.forget Y0).mapCone
    (FinitePresentation.baseChangeCone D i0 B s.limitCone.cone)
  have hd : IsLimit d :=
    isLimitOfPreserves (Over.forget Y0)
      (FinitePresentation.baseChangeConeIsLimit D i0 B s.limitCone.cone s.limitCone.isLimit)
  haveI {j k : Over (show OrderDual I from i0)} (f : j ⟶ k) :
      IsAffineHom ((E ⋙ Over.forget Y0).map f) :=
    FinitePresentation.baseChangeDiagram_isAffineHom D i0 B f
  haveI (j : Over (OrderDual.toDual i0)) :
      CompactSpace ((E ⋙ Over.forget Y0).obj j) := by
    change CompactSpace ↥(pullback (C := Scheme.{u}) (D.map j.hom) s.targetMap)
    haveI : QuasiCompact (pullback.snd (D.map j.hom) s.targetMap) :=
      MorphismProperty.pullback_snd _ _ inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace
      (Y := Y0) (pullback.snd (D.map j.hom) s.targetMap)
  haveI (j : Over (OrderDual.toDual i0)) :
      QuasiSeparatedSpace ((E ⋙ Over.forget Y0).obj j) := by
    exact quasiSeparatedSpace_of_quasiSeparated
      (pullback.snd (D.map j.hom) s.targetMap)
  haveI : Scheme.Hom.FinitePresentation O.hom := by
    change Scheme.Hom.FinitePresentation s.hom
    infer_instance
  let r : Over (show OrderDual I from i0) := Over.mk (𝟙 _)
  let X := (Over.pullback (E.obj r).hom).obj O
  haveI : Scheme.Hom.FinitePresentation X.hom := by
    change Scheme.Hom.FinitePresentation (pullback.snd O.hom (E.obj r).hom)
    infer_instance
  have hopen : Etale
      ((Over.pullback (pullback.snd (s.limitCone.cone.π.app i0) s.targetMap)).obj O).hom := by
    have h := etale_pullback_comp
      (pullback.fst s.targetMap (s.limitCone.cone.π.app i0))
      (pullbackSymmetry (s.limitCone.cone.π.app i0) s.targetMap).hom O h_limit
    exact FinitePresentation.etale_hom_of_iso
      (FinitePresentation.pullbackCongrIso _ _
        (pullbackSymmetry_hom_comp_fst (s.limitCone.cone.π.app i0) s.targetMap) O).symm h
  have hec : d.π.app r ≫ (E.obj r).hom =
      pullback.snd (s.limitCone.cone.π.app i0) s.targetMap :=
    Over.w ((FinitePresentation.baseChangeCone D i0 B s.limitCone.cone).π.app r)
  have hlim : Etale ((Over.pullback (d.π.app r)).obj X).hom := by
    apply FinitePresentation.etale_hom_of_iso
      ((Over.pullbackComp (d.π.app r) (E.obj r).hom).symm.app O)
    exact FinitePresentation.etale_hom_of_iso
      (FinitePresentation.pullbackCongrIso _ _ hec O) hopen
  obtain ⟨j, f, hj⟩ := FinitePresentation.exists_etale_stage_of_pullback
    (E ⋙ Over.forget Y0) d hd r X inferInstance hlim
  have hstage : Etale
      ((Over.pullback ((E.obj j).hom)).obj O).hom := by
    have h := FinitePresentation.etale_hom_of_iso
      ((Over.pullbackComp ((E.map f).left) (E.obj r).hom).app O) hj
    exact FinitePresentation.etale_hom_of_iso
      (FinitePresentation.pullbackCongrIso _ _ (Over.w (E.map f)) O).symm h
  refine ⟨OrderDual.ofDual j.left, leOfHom j.hom, ?_⟩
  change Etale
    (pullback.snd s.hom (pullback.fst s.targetMap (D.map j.hom)))
  have h := etale_pullback_comp
    (E.obj j).hom (pullbackSymmetry (D.map j.hom) s.targetMap).inv O hstage
  exact FinitePresentation.etale_hom_of_iso
    (FinitePresentation.pullbackCongrIso _ _
      (pullbackSymmetry_inv_comp_snd (D.map j.hom) s.targetMap) O).symm h


end AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange
