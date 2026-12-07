module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FinitePresentation.StageHom
public import Mathlib.RingTheory.Extension.Presentation.Core

/-!
# Finite affine chart models over a general base

The polynomial quotient model is applied to the inverse-image diagrams of
base affine opens. Finite families are transported by actual transition maps
to a common stage. This file is independent of general object descent and of
any gluing of the source charts.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Limit.FinitePresentation

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The affine case of object descent. The stage algebra is the polynomial quotient obtained
by lifting the finitely many coefficients of a finite presentation. No stage model is selected
from the general object-descent theorem. -/
theorem exists_stage_of_isAffine
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, IsAffine (D.obj i)] (X : Over c.pt) [IsAffine X.left]
    (hX : LocallyOfFinitePresentation X.hom) :
    ∃ (i : I) (Xi : Over (D.obj i)), IsAffine Xi.left ∧
      Scheme.Hom.FinitePresentation Xi.hom ∧
        Nonempty ((Over.pullback (c.π.app i)).obj Xi ≅ X) := by
  classical
  letI : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  letI : LocallyOfFinitePresentation X.hom := hX
  let R := Γ(c.pt, ⊤)
  let B := Γ(X.left, ⊤)
  letI : Algebra R B := X.hom.appTop.hom.toAlgebra
  haveI : Algebra.FinitePresentation R B :=
    (RingHom.finitePresentation_algebraMap).mp X.hom.finitePresentation_appTop
  let P := Algebra.Presentation.ofFinitePresentation R B
  let F := D.op ⋙ Scheme.Γ
  let C := Scheme.Γ.mapCocone c.op
  letI : ∀ i : Iᵒᵖ, IsAffine (D.op.obj i).unop :=
    fun i ↦ inferInstanceAs (IsAffine (D.obj i.unop))
  have hC := isColimitOfPreserves (Scheme.Γ ⋙ CategoryTheory.forget CommRingCat) hc.op
  letI : Fintype P.coeffs := P.finite_coeffs.fintype
  choose j y hy using fun a : P.coeffs ↦
    Types.jointly_surjective_of_isColimit hC (a : R)
  obtain ⟨i, hi⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  replace hi : ∀ a : P.coeffs, Nonempty (j a ⟶ i) := fun a ↦ hi (by simp)
  let f : ∀ a : P.coeffs, j a ⟶ i := fun a ↦ Classical.choice (hi a)
  let Ri := F.obj i
  letI : Algebra Ri R := (C.ι.app i).hom.toAlgebra
  letI : Algebra Ri B :=
    ((algebraMap R B).comp (C.ι.app i).hom).toAlgebra
  letI : IsScalarTower Ri R B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : P.HasCoeffs Ri := ⟨fun a ha ↦ ⟨F.map (f ⟨a, ha⟩) (y ⟨a, ha⟩), by
    change (C.ι.app i) (F.map (f ⟨a, ha⟩) (y ⟨a, ha⟩)) = a
    exact (congrArg (fun g : F.obj (j ⟨a, ha⟩) ⟶ C.pt ↦ g (y ⟨a, ha⟩))
      (C.w (f ⟨a, ha⟩))).trans (hy ⟨a, ha⟩)⟩⟩
  let Bi := P.ModelOfHasCoeffs Ri
  let e := P.tensorModelOfHasCoeffsEquiv Ri
  let k : I := i.unop
  let b : Spec (CommRingCat.of Bi) ⟶ D.obj k :=
    Spec.map (CommRingCat.ofHom (algebraMap Ri Bi)) ≫ (D.obj k).isoSpec.inv
  letI : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap Ri Bi))) :=
    (LocallyOfFinitePresentation.SpecMap_iff _).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let Xi : Over (D.obj k) := Over.mk b
  refine ⟨k, Xi, ?_, ?_, ?_⟩
  · change IsAffine (Spec (CommRingCat.of Bi))
    infer_instance
  · change Scheme.Hom.FinitePresentation b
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

/-
The same affine chart construction, retaining the weakest useful output for a
general base.  The morphism on the affine chart is locally of finite
presentation; callers must not infer finite presentation after composing with
an arbitrary open immersion of the base.
-/
theorem exists_stage_of_isAffine_lfp
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, IsAffine (D.obj i)] (X : Over c.pt) [IsAffine X.left]
    (hX : LocallyOfFinitePresentation X.hom) :
    ∃ (i : I) (Xi : Over (D.obj i)), IsAffine Xi.left ∧
      LocallyOfFinitePresentation Xi.hom ∧
        Nonempty ((Over.pullback (c.π.app i)).obj Xi ≅ X) := by
  obtain ⟨i, Xi, hXi, hfp, e⟩ := exists_stage_of_isAffine D c hc X hX
  exact ⟨i, Xi, hXi, inferInstance, e⟩

/-- A quasi-compact source admits finitely many affine open charts, each
mapping into a specified affine open of the target. This is independent of
finite presentation and of limit descent. -/
theorem exists_finite_adapted_affine_cover {T S : Scheme.{u}} (f : T ⟶ S)
    [CompactSpace T] :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → T.Opens) (V : ι → S.Opens),
      IsOpenCover U ∧ ∀ a,
        IsAffineOpen (U a) ∧ IsAffineOpen (V a) ∧ U a ≤ f ⁻¹ᵁ V a := by
  classical
  have H (x : T) : ∃ (U : T.Opens) (V : S.Opens),
      IsAffineOpen U ∧ IsAffineOpen V ∧ x ∈ U ∧ U ≤ f ⁻¹ᵁ V := by
    obtain ⟨V, hV, hxV, _⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens)
        (show f x ∈ (⊤ : S.Opens) from trivial)
    obtain ⟨U, hU, hxU, hUV⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens)
        (show x ∈ f ⁻¹ᵁ V from hxV)
    exact ⟨U, V, hU, hV, hxU, hUV⟩
  choose U V hU hV hx hUV using H
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ (U x : Set T)) (fun x ↦ (U x).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨t, inferInstance, fun a ↦ U a, fun a ↦ V a, ?_,
    fun a ↦ ⟨hU a, hV a, hUV a⟩⟩
  apply IsOpenCover.mk
  apply top_le_iff.mp
  intro x _
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hxa⟩

section OpenModels

variable {I : Type u} [Category.{u} I] [IsCofiltered I]
variable (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
variable [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]

include hc

/-- Apply the polynomial quotient construction to a descended affine base
open. The comparison lives over the inverse-image open in the limit. -/
theorem exists_affine_stage_over_open (i : I) (U : (D.obj i).Opens)
    (hU : IsAffineOpen U) (X : Over (opensCone D c i U).pt) [IsAffine X.left]
    (hX : LocallyOfFinitePresentation X.hom) :
    ∃ (j : Over i) (M : Over ((opensDiagram D i U).obj j)),
      IsAffine M.left ∧ Scheme.Hom.FinitePresentation M.hom ∧
        Nonempty ((Over.pullback ((opensCone D c i U).π.app j)).obj M ≅ X) := by
  letI (j : Over i) : IsAffine ((opensDiagram D i U).obj j) := hU.preimage _
  exact exists_stage_of_isAffine (opensDiagram D i U) (opensCone D c i U)
    (isLimitOpensCone D c hc i U) X hX

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A finite family over affine opens of one stage has polynomial quotient
models at a common later stage of the inverse-image open diagrams. -/
theorem exists_affine_stage_over_open_finite
    {ι : Type v} [Finite ι] (i : I) (U : ι → (D.obj i).Opens)
    (hU : ∀ a, IsAffineOpen (U a))
    (X : ∀ a, Over (opensCone D c i (U a)).pt)
    (hXa : ∀ a, IsAffine (X a).left)
    (hX : ∀ a, LocallyOfFinitePresentation (X a).hom) :
    ∃ (j : Over i) (M : ∀ a, Over ((opensDiagram D i (U a)).obj j)), ∀ a,
      IsAffine (M a).left ∧ Scheme.Hom.FinitePresentation (M a).hom ∧
        Nonempty ((Over.pullback ((opensCone D c i (U a)).π.app j)).obj (M a) ≅ X a) := by
  classical
  letI (a : ι) : IsAffine (X a).left := hXa a
  choose j M hMa hM e using fun a ↦
    exists_affine_stage_over_open D c hc i (U a) (hU a) (X a) (hX a)
  letI := Fintype.ofFinite ι
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  let f : ∀ a, k ⟶ j a := fun a ↦ (hk (by simp)).some
  let N (a : ι) := (Over.pullback ((opensDiagram D i (U a)).map (f a))).obj (M a)
  refine ⟨k, N, fun a ↦ ?_⟩
  letI : IsAffine (M a).left := hMa a
  letI : IsAffine ((opensDiagram D i (U a)).obj (j a)) := (hU a).preimage _
  letI : IsAffine ((opensDiagram D i (U a)).obj k) := (hU a).preimage _
  letI : Scheme.Hom.FinitePresentation (M a).hom := hM a
  refine ⟨?_, ?_, ?_⟩
  · change IsAffine (pullback (M a).hom ((opensDiagram D i (U a)).map (f a)))
    infer_instance
  · dsimp [N]
    infer_instance
  · exact ⟨((Over.pullbackComp ((opensCone D c i (U a)).π.app k)
        ((opensDiagram D i (U a)).map (f a))).symm.app (M a)) ≪≫
      pullbackCongrIso _ _ ((opensCone D c i (U a)).w (f a)) (M a) ≪≫
      (e a).some⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finitely many affine opens of a general limit descend to affine opens of
one stage. No quasi-compactness assumption on the stages is needed here. -/
theorem exists_affineOpens_stage_finite
    [∀ i, QuasiSeparatedSpace (D.obj i)]
    {ι : Type v} [Finite ι] (U : ι → c.pt.Opens)
    (hU : ∀ a, IsAffineOpen (U a)) :
    ∃ (i : I) (V : ι → (D.obj i).Opens), ∀ a,
      IsAffineOpen (V a) ∧ c.π.app i ⁻¹ᵁ V a = U a := by
  classical
  choose j V hV hVU using fun a ↦ exists_isAffineOpen_preimage_eq D c hc (U a) (hU a)
  letI := Fintype.ofFinite ι
  obtain ⟨i, hi⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  let f : ∀ a, i ⟶ j a := fun a ↦ (hi (by simp)).some
  refine ⟨i, fun a ↦ D.map (f a) ⁻¹ᵁ V a, fun a ↦ ⟨(hV a).preimage _, ?_⟩⟩
  rw [← Scheme.Hom.comp_preimage, c.w, hVU]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An affine source chart mapping into an affine open of the general base
has an affine stage model over a descended base open. Both the base open and
the chart have their specified base-change comparisons. -/
theorem exists_affine_model_of_chart
    [∀ i, QuasiSeparatedSpace (D.obj i)]
    (X : Over c.pt) (hX : LocallyOfFinitePresentation X.hom)
    (U : X.left.Opens) (V : c.pt.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ≤ X.hom ⁻¹ᵁ V) :
    ∃ (i : I) (W : (D.obj i).Opens) (M : Over W.toScheme),
      IsAffineOpen W ∧ c.π.app i ⁻¹ᵁ W = V ∧
      IsAffine M.left ∧ Scheme.Hom.FinitePresentation M.hom ∧
      Scheme.Hom.FinitePresentation ((Over.map W.ι).obj M).hom ∧
      Nonempty ((Over.pullback (c.π.app i)).obj ((Over.map W.ι).obj M) ≅
        Over.mk (U.ι ≫ X.hom)) := by
  letI := hX
  obtain ⟨i, W, hW, hWV⟩ := exists_isAffineOpen_preimage_eq D c hc V hV
  let L := c.π.app i ⁻¹ᵁ W
  have hUL : U ≤ X.hom ⁻¹ᵁ L := by simpa [L, hWV] using hUV
  let Y : Over L.toScheme := Over.mk (X.hom.resLE L U hUL)
  letI : IsAffine Y.left := hU
  obtain ⟨j, M, hMa, hM, ⟨e⟩⟩ := exists_affine_stage_over_open D c hc i W hW Y
    (by dsimp [Y]; infer_instance)
  let Wj := D.map j.hom ⁻¹ᵁ W
  letI : IsAffine M.left := hMa
  letI : Scheme.Hom.FinitePresentation M.hom := hM
  refine ⟨j.left, Wj, M, hW.preimage _, ?_, hMa, hM, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_preimage, c.w, hWV]
  · dsimp
    infer_instance
  · have hp : IsPullback ((opensCone D c i W).π.app j) L.ι Wj.ι
        (c.π.app j.left) :=
      IsOpenImmersion.isPullback _ _ _ _ (by simp [L, Wj])
        (by simp [L, Wj, ← Scheme.Hom.comp_preimage])
    exact ⟨pullbackOverSquareIso hp M ≪≫ (Over.map L.ι).mapIso e ≪≫
      Over.isoMk (Iso.refl _) (by simp [Y])⟩

/-
A weakening of `exists_affine_model_of_chart` to locally finite presentation.
The retained quasi-separatedness assumptions on the stages ensure that the
affine open immersion is quasi-compact, so the original finite presentation
conclusion also applies here. This does not remove those stage assumptions.
-/
theorem exists_affine_model_of_chart_lfp
    [∀ i, QuasiSeparatedSpace (D.obj i)]
    (X : Over c.pt) (hX : LocallyOfFinitePresentation X.hom)
    (U : X.left.Opens) (V : c.pt.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ≤ X.hom ⁻¹ᵁ V) :
    ∃ (i : I) (W : (D.obj i).Opens) (M : Over W.toScheme),
      IsAffineOpen W ∧ c.π.app i ⁻¹ᵁ W = V ∧
      IsAffine (M.left) ∧ LocallyOfFinitePresentation M.hom ∧
      LocallyOfFinitePresentation ((Over.map W.ι).obj M).hom ∧
      Nonempty ((Over.pullback (c.π.app i)).obj ((Over.map W.ι).obj M) ≅
        Over.mk (U.ι ≫ X.hom)) := by
  obtain ⟨i, W, M, hW, hWV, hMa, hM, hMG, e⟩ :=
    exists_affine_model_of_chart D c hc X hX U V hU hV hUV
  exact ⟨i, W, M, hW, hWV, hMa, inferInstance, inferInstance, e⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A finite adapted family of affine charts over a general base has affine
models over affine opens of one common stage. The comparisons are over the
whole limit base, and the base opens pull back to the originally given opens.
The source family may in particular be a finite affine open covering. -/
theorem exists_affine_models_of_finite_charts
    [∀ i, QuasiSeparatedSpace (D.obj i)]
    (X : Over c.pt) (hX : LocallyOfFinitePresentation X.hom)
    {ι : Type v} [Finite ι] (U : ι → X.left.Opens) (V : ι → c.pt.Opens)
    (hU : ∀ a, IsAffineOpen (U a)) (hV : ∀ a, IsAffineOpen (V a))
    (hUV : ∀ a, U a ≤ X.hom ⁻¹ᵁ V a) :
    ∃ (i : I) (W : ι → (D.obj i).Opens) (M : ∀ a, Over (W a).toScheme), ∀ a,
      IsAffineOpen (W a) ∧ c.π.app i ⁻¹ᵁ W a = V a ∧
      IsAffine (M a).left ∧ Scheme.Hom.FinitePresentation (M a).hom ∧
      Scheme.Hom.FinitePresentation ((Over.map (W a).ι).obj (M a)).hom ∧
      Nonempty ((Over.pullback (c.π.app i)).obj ((Over.map (W a).ι).obj (M a)) ≅
        Over.mk ((U a).ι ≫ X.hom)) := by
  classical
  choose j W M hW hWV hMa hM hMG e using fun a ↦
    exists_affine_model_of_chart D c hc X hX (U a) (V a) (hU a) (hV a) (hUV a)
  letI := Fintype.ofFinite ι
  obtain ⟨i, hi⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  let f : ∀ a, i ⟶ j a := fun a ↦ (hi (by simp)).some
  let W' (a : ι) := D.map (f a) ⁻¹ᵁ W a
  let N (a : ι) := (Over.pullback (D.map (f a) ∣_ W a)).obj (M a)
  refine ⟨i, W', N, fun a ↦ ⟨(hW a).preimage _, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← Scheme.Hom.comp_preimage, c.w, hWV]
  · letI : IsAffine (M a).left := hMa a
    letI : IsAffine (W a).toScheme := hW a
    letI : IsAffine (W' a).toScheme := (hW a).preimage _
    dsimp [N]
    infer_instance
  · letI : Scheme.Hom.FinitePresentation (M a).hom := hM a
    dsimp [N]
    infer_instance
  · letI : Scheme.Hom.FinitePresentation (M a).hom := hM a
    letI : IsAffine (W' a).toScheme := (hW a).preimage _
    dsimp [N]
    infer_instance
  · exact ⟨(Over.pullback (c.π.app i)).mapIso
        (pullbackOverOpenIso (D.map (f a)) (W a) (M a)).symm ≪≫
      (Over.pullbackComp (c.π.app i) (D.map (f a))).symm.app
        ((Over.map (W a).ι).obj (M a)) ≪≫
      pullbackCongrIso _ _ (c.w (f a)) ((Over.map (W a).ι).obj (M a)) ≪≫
      (e a).some⟩

/-
A locally finitely presented weakening of finite chart descent. Under the
retained quasi-separatedness assumptions on the stages, the original stronger
finite presentation conclusions also hold.
-/
theorem exists_affine_models_of_finite_charts_lfp
    [∀ i, QuasiSeparatedSpace (D.obj i)]
    (X : Over c.pt) (hX : LocallyOfFinitePresentation X.hom)
    {ι : Type v} [Finite ι] (U : ι → X.left.Opens) (V : ι → c.pt.Opens)
    (hU : ∀ a, IsAffineOpen (U a)) (hV : ∀ a, IsAffineOpen (V a))
    (hUV : ∀ a, U a ≤ X.hom ⁻¹ᵁ V a) :
    ∃ (i : I) (W : ι → (D.obj i).Opens) (M : ∀ a, Over (W a).toScheme), ∀ a,
      IsAffineOpen (W a) ∧ c.π.app i ⁻¹ᵁ W a = V a ∧
      IsAffine (M a).left ∧ LocallyOfFinitePresentation (M a).hom ∧
      LocallyOfFinitePresentation ((Over.map (W a).ι).obj (M a)).hom ∧
      Nonempty ((Over.pullback (c.π.app i)).obj ((Over.map (W a).ι).obj (M a)) ≅
        Over.mk ((U a).ι ≫ X.hom)) := by
  obtain ⟨i, W, M, hM⟩ := exists_affine_models_of_finite_charts D c hc X hX U V
    hU hV hUV
  exact ⟨i, W, M, fun a ↦ by
    letI : Scheme.Hom.FinitePresentation (M a).hom := (hM a).2.2.2.1
    letI : Scheme.Hom.FinitePresentation ((Over.map (W a).ι).obj (M a)).hom :=
      (hM a).2.2.2.2.1
    exact ⟨(hM a).1, (hM a).2.1, (hM a).2.2.1, inferInstance,
      inferInstance, (hM a).2.2.2.2.2⟩⟩

/-- The finite affine model family needed before gluing a finitely
presented scheme over a general qcqs affine limit. The affine opens cover the
original source, their base opens descend to one common stage, and every
model comes with an isomorphism over the whole limit base. This does not use
`exists_stage` and does not assert that the models have already been glued. -/
theorem exists_finite_affine_chart_models
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (X : Over c.pt) (hX : Scheme.Hom.FinitePresentation X.hom) :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.left.Opens) (V : ι → c.pt.Opens)
      (i : I) (W : ι → (D.obj i).Opens) (M : ∀ a, Over (W a).toScheme),
      IsOpenCover U ∧ ∀ a,
        IsAffineOpen (U a) ∧ IsAffineOpen (V a) ∧ U a ≤ X.hom ⁻¹ᵁ V a ∧
        IsAffineOpen (W a) ∧ c.π.app i ⁻¹ᵁ W a = V a ∧
        IsAffine (M a).left ∧ Scheme.Hom.FinitePresentation (M a).hom ∧
        Scheme.Hom.FinitePresentation ((Over.map (W a).ι).obj (M a)).hom ∧
        Nonempty ((Over.pullback (c.π.app i)).obj ((Over.map (W a).ι).obj (M a)) ≅
          Over.mk ((U a).ι ≫ X.hom)) := by
  letI := hX
  letI : CompactSpace c.pt := Scheme.compactSpace_of_isLimit D c hc
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨ι, hι, U, V, hcov, hUV⟩ := exists_finite_adapted_affine_cover X.hom
  letI := hι
  obtain ⟨i, W, M, hM⟩ := exists_affine_models_of_finite_charts D c hc X inferInstance U V
    (fun a ↦ (hUV a).1) (fun a ↦ (hUV a).2.1) (fun a ↦ (hUV a).2.2)
  exact ⟨ι, hι, U, V, i, W, M, hcov,
    fun a ↦ ⟨(hUV a).1, (hUV a).2.1, (hUV a).2.2, hM a⟩⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite affine chart models for a quasi-compact source with a locally
finitely presented structure map over an arbitrary base. Start with affine
opens of one fixed stage, rather than descending arbitrary limit base opens.
The resulting chart maps to the whole stage are only asserted to be locally
of finite presentation; no quasi-separatedness of the base is needed. -/
theorem exists_finite_affine_chart_models_of_qc_source
    (i : I) (X : Over c.pt) [CompactSpace X.left]
    (hX : LocallyOfFinitePresentation X.hom) :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.left.Opens)
      (j : Over i) (N : ι → Over (D.obj j.left)),
      IsOpenCover U ∧ ∀ a,
        IsAffineOpen (U a) ∧ IsAffine (N a).left ∧
        LocallyOfFinitePresentation (N a).hom ∧
        Nonempty ((Over.pullback (c.π.app j.left)).obj (N a) ≅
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
  have hA (a : ι) : LocallyOfFinitePresentation (A a).hom := by
    dsimp [A]
    infer_instance
  obtain ⟨j, M, hM⟩ := exists_affine_stage_over_open_finite D c hc i V
    (fun a ↦ (hUV a).2.1) A hAa hA
  let W (a : ι) := D.map j.hom ⁻¹ᵁ V a
  let N (a : ι) : Over (D.obj j.left) := (Over.map (W a).ι).obj (M a)
  refine ⟨ι, hι, U, j, N, hcover, fun a ↦ ?_⟩
  letI : IsAffine (M a).left := (hM a).1
  letI : Scheme.Hom.FinitePresentation (M a).hom := (hM a).2.1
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

end OpenModels

end AlgebraicGeometry.Scheme.Limit.FinitePresentation
