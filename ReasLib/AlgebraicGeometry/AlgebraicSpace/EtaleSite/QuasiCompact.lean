module

public import Mathlib.CategoryTheory.Sites.LeftExact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.AffineEtale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.QuasiCompactPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesTopos
public import ReasLib.CategoryTheory.Sites.QuasiCompact.TestSet

/-!
# Quasi-compact test sets on the small etale site

On a quasi-compact and absolutely quasi-separated algebraic space, affine objects
of the small etale site form a refining basis and yield a quasi-compact test set.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.QuasiCompact
open CategoryTheory.GrothendieckTopology.QuasiCompact.TestSet

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

-- Fix the colimit size before elaborating the concrete sheaf coproduct maps.
-- This is Mathlib's colimit existence instance, local to this file.
local instance (priority := 2000) smallEtaleSheaves_hasColimits {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    HasColimitsOfSize.{u + 1, u + 1} (Sheaf (smallEtaleTopology X) (Type (u + 1))) := by
  letI : HasWeakSheafify (smallEtaleTopology X) (Type (u + 1)) :=
    hasWeakSheafify_smallEtaleTopology X
  exact Sheaf.instHasColimitsOfSize (J := smallEtaleTopology X) (D := Type (u + 1))

namespace affineEtaleObjects

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Refine a small étale covering at a point after arbitrary base change to an affine chart. -/
private theorem precoverage_point {S : Scheme.{u}} {X : AlgebraicSpace S}
    {T : smallEtaleSite X} {R : Presieve T} (hR : R ∈ smallEtalePrecoverage X T)
    (U : affineEtaleSite X) (q : U.obj ⟶ T) (x : U.obj.left.left) :
    ∃ (V : affineEtaleSite X) (f : V ⟶ U),
      AlgebraicGeometry.Etale f.hom.left.left ∧
        (Sieve.generate R) (f.hom ≫ q) ∧
          ∃ y : V.obj.left.left, f.hom.left.left y = x := by
  have lift {W : Over S} (k : W ⟶ T.left)
      (hk : R.map (smallEtaleToOver X) k) (he : AlgebraicGeometry.Etale k.left) (z : W.left) :
      ∃ (V : smallEtaleSite X) (g : V ⟶ T), R g ∧ AlgebraicGeometry.Etale g.left.left ∧
        ∃ y : V.left.left, g.left.left y = k.left z := by
    obtain ⟨V, hV, g, hg, hg'⟩ := Presieve.map_iff.mp hk
    subst W
    simp only [eqToHom_refl, Category.id_comp] at hg'
    rw [← hg'] at he
    exact ⟨V, g, hg, he, z, congrArg (fun t : V.left ⟶ T.left ↦ t.left z) hg'⟩
  obtain ⟨cover, coverOver, coverEquality⟩ := hR
  letI := coverOver
  obtain ⟨i, z, hz⟩ := cover.exists_eq (q.left.left x)
  have mem : R.map (smallEtaleToOver X) ((cover.f i).asOver S) := by
    rw [coverEquality]
    exact ⟨i⟩
  obtain ⟨V, g, hg, he, y, hy⟩ := lift _ mem (cover.map_prop i) z
  let P := pullback q.left g.left
  let p₁ := pullback.fst q.left g.left
  let p₂ := pullback.snd q.left g.left
  have square := (IsPullback.of_hasPullback q.left g.left).map (Over.forget S)
  letI : AlgebraicGeometry.Etale p₁.left :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) square.flip he
  obtain ⟨p, hp₁, hp₂⟩ := Scheme.exists_preimage_of_isPullback square x y (hy.trans hz).symm
  obtain ⟨A, a, ha, w, hw⟩ := Scheme.exists_Spec_apply_eq p
  letI : AlgebraicGeometry.IsOpenImmersion a := ha
  letI : AlgebraicGeometry.Etale a := inferInstance
  let W : Over S := Over.mk (a ≫ P.hom)
  let k : W ⟶ P := Over.homMk a rfl
  let f₀ : W ⟶ U.obj.left := k ≫ p₁
  let b₀ : W ⟶ V.left := k ≫ p₂
  letI : AlgebraicGeometry.Etale f₀.left :=
    inferInstanceAs (AlgebraicGeometry.Etale (a ≫ p₁.left))
  letI : IsAffine W.left := inferInstanceAs (IsAffine (Scheme.Spec.obj (Opposite.op A)))
  letI : AlgebraicSpace.Etale U.obj.hom := U.obj.prop
  letI : AlgebraicSpace.Etale ((ofOverFunctor S).map f₀ ≫ U.obj.hom) :=
    smallEtaleSite.etale_precomp f₀ U.obj.hom
  let chart : affineEtaleSite X :=
    affineEtaleSite.mk ((ofOverFunctor S).map f₀ ≫ U.obj.hom)
  let f : chart ⟶ U := ObjectProperty.homMk
    (MorphismProperty.CostructuredArrow.homMk f₀ trivial rfl)
  have eq₀ : b₀ ≫ g.left = f₀ ≫ q.left := by
    dsimp [b₀, f₀]
    rw [Category.assoc, Category.assoc, pullback.condition]
  have gw : yoneda.map g.left ≫ T.hom = V.hom := by
    have h := g.w
    change yoneda.map g.left ≫ T.hom = V.hom ≫ 𝟙 _ at h
    simpa only [Category.comp_id] using h
  have qw : yoneda.map q.left ≫ T.hom = U.obj.hom := by
    have h := q.w
    change yoneda.map q.left ≫ T.hom = U.obj.hom ≫ 𝟙 _ at h
    simpa only [Category.comp_id] using h
  let b : chart.obj ⟶ V := MorphismProperty.CostructuredArrow.homMk b₀ trivial (by
    change yoneda.map b₀ ≫ V.hom = yoneda.map f₀ ≫ U.obj.hom
    rw [← gw, ← qw, ← Category.assoc, ← Category.assoc,
      ← yoneda.map_comp, ← yoneda.map_comp, eq₀])
  have fac : f.hom ≫ q = b ≫ g :=
    MorphismProperty.CostructuredArrow.Hom.ext eq₀.symm
  refine ⟨chart, f, inferInstanceAs (AlgebraicGeometry.Etale f₀.left), ?_, w, ?_⟩
  · rw [fac]
    exact (Sieve.generate R).downward_closed (Sieve.le_generate _ _ _ hg) b
  · change p₁.left (a w) = x
    rw [hw]
    exact hp₁

/-- A sieve containing scheme étale arrows through every point is covering for
the original presentation topology. All selections here are inside a Prop proof. -/
private theorem covering_of_points {S : Scheme.{u}} {X : AlgebraicSpace S}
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
/-- A covering sieve has affine étale arrows through every point after affine base change. -/
private theorem pointwise {S : Scheme.{u}} {X : AlgebraicSpace S}
    {T : smallEtaleSite X} {R : Sieve T} (hR : R ∈ smallEtaleTopology X T) :
    ∀ (U : affineEtaleSite X) (q : U.obj ⟶ T) (x : U.obj.left.left),
      ∃ (V : affineEtaleSite X) (f : V ⟶ U),
        AlgebraicGeometry.Etale f.hom.left.left ∧ R (f.hom ≫ q) ∧
          ∃ y : V.obj.left.left, f.hom.left.left y = x := by
  induction hR with
  | of T R hR =>
    exact precoverage_point hR
  | top T =>
    intro U q x
    exact ⟨U, 𝟙 U, inferInstanceAs (AlgebraicGeometry.Etale (𝟙 U.obj.left.left)),
      trivial, x, rfl⟩
  | pullback T R hR T' a ih =>
    intro U q x
    simpa only [Sieve.pullback_apply, Category.assoc] using ih U (q ≫ a) x
  | transitive T R Q hR hQ ihR ihQ =>
    intro U q x
    obtain ⟨V, f, hf, hRf, y, hy⟩ := ihR U q x
    obtain ⟨W, g, hg, hQg, z, hz⟩ := ihQ hRf V (𝟙 V.obj) y
    letI := hf
    letI := hg
    refine ⟨W, g ≫ f, ?_, ?_, z, ?_⟩
    · exact inferInstanceAs (AlgebraicGeometry.Etale (g.hom.left.left ≫ f.hom.left.left))
    · simpa only [Sieve.pullback_apply, Category.comp_id, ObjectProperty.FullSubcategory.comp_hom,
        Category.assoc] using hQg
    · change f.hom.left.left (g.hom.left.left z) = x
      rw [hz, hy]

set_option backward.isDefEq.respectTransparency false in
/-- Every covering family of an affine chart has a finite affine refinement; no global condition on the algebraic space is needed. -/
theorem finite_refinement {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U : smallEtaleSite X} (hU : affineEtaleObjects X U)
    (𝒰 : SemiRepresentableFamily.Over.{u + 1} U)
    (h𝒰 : 𝒰.toSieve ∈ smallEtaleTopology X U) :
    ∃ 𝒱 : SemiRepresentableFamily.Over.{u + 1} U, ∃ _ : Finite 𝒱.index,
      ∃ _ : 𝒱 ⟶ 𝒰, 𝒱.toSieve ∈ smallEtaleTopology X U ∧
        ∀ j : 𝒱.index, affineEtaleObjects X (𝒱.obj j).left := by
  classical
  letI : IsAffine U.left.left := hU
  let I := Σ j : 𝒰.index, Σ W : affineEtaleSite X,
    {a : W.obj ⟶ (𝒰.obj j).left //
      AlgebraicGeometry.Etale (a ≫ (𝒰.obj j).hom).left.left}
  let W (i : I) : smallEtaleSite X := i.2.1.obj
  let f (i : I) : W i ⟶ U := i.2.2.val ≫ (𝒰.obj i.1).hom
  have he (i : I) : AlgebraicGeometry.Etale (f i).left.left := i.2.2.property
  have hits (x : U.left.left) : ∃ i : I, x ∈ Set.range (f i).left.left := by
    obtain ⟨V, a, ha, hRa, y, hy⟩ := pointwise h𝒰 (⟨U, hU⟩ : affineEtaleSite X) (𝟙 U) x
    simp only [Category.comp_id] at hRa
    obtain ⟨Z, b, c, ⟨j⟩, hbc⟩ := hRa
    have he' : AlgebraicGeometry.Etale (b ≫ (𝒰.obj j).hom).left.left := by
      rw [hbc]
      exact ha
    exact ⟨⟨j, V, b, he'⟩, y, by simpa only [f, hbc] using hy⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i : I ↦ Set.range (f i).left.left)
    (fun i ↦ by
      letI := he i
      exact (Scheme.Hom.isOpenMap (f i).left.left).isOpen_range)
    (by intro x _; simpa only [Set.mem_iUnion] using hits x)
  let 𝒱 : SemiRepresentableFamily.Over.{u + 1} U :=
    SemiRepresentableFamily.Over.ofArrows (fun i : s ↦ W i.val) (fun i ↦ f i.val)
  let φ : 𝒱 ⟶ 𝒰 := {
    f := fun i ↦ i.val.1
    φ := fun i ↦ Over.homMk i.val.2.2.val rfl }
  refine ⟨𝒱, inferInstanceAs (Finite s), φ, ?_, ?_⟩
  · apply covering_of_points
    intro x
    have hx := hs (Set.mem_univ x)
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨i, hi, y, hy⟩ := hx
    exact ⟨W i, f i, he i,
      Sieve.le_generate _ _ _ (Presieve.ofArrows.mk (⟨i, hi⟩ : s)), y, hy⟩
  · intro i
    exact i.val.2.1.property

/-- Every covering of an affine small étale chart admits a finite affine refinement.
This is the covering-family clause of the refining-basis interface. -/
theorem cover_refinement {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U : smallEtaleSite X} (hU : affineEtaleObjects X U)
    (𝒰 : SemiRepresentableFamily.Over.{u + 1} U)
    (h𝒰 : 𝒰.toSieve ∈ smallEtaleTopology X U) :
    ∃ 𝒱 : SemiRepresentableFamily.Over.{u + 1} U, ∃ _ : Finite 𝒱.index,
      ∃ _ : 𝒱 ⟶ 𝒰, 𝒱.toSieve ∈ smallEtaleTopology X U ∧
        ∀ j, affineEtaleObjects X (𝒱.obj j).left :=
  finite_refinement hU 𝒰 h𝒰

set_option backward.isDefEq.respectTransparency false in
/-- A locally surjective scheme atlas lifts the points of every étale chart locally. -/
private theorem atlas_pointwise {S : Scheme.{u}} {X : AlgebraicSpace S}
    (A U : smallEtaleSite X)
    (hA : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) A.hom)
    (x : U.left.left) :
    ∃ (W : smallEtaleSite X) (f : W ⟶ U), AlgebraicGeometry.Etale f.left.left ∧
      Nonempty (W ⟶ A) ∧ ∃ y : W.left.left, f.left.left y = x := by
  letI := hA
  have hcover := Presheaf.imageSieve_mem (Scheme.etaleTopology.over S) A.hom
    (yonedaEquiv U.hom)
  obtain ⟨c, hcOver, hc⟩ :=
    (Scheme.mem_overGrothendieckTopology (P := @AlgebraicGeometry.Etale)
      U.left (Presheaf.imageSieve A.hom (yonedaEquiv U.hom))).mp hcover
  letI := hcOver
  obtain ⟨i, y, hy⟩ := c.exists_eq x
  obtain ⟨a, ha⟩ := hc _ ((c.f i).asOver S) ⟨i⟩
  have eqn : yoneda.map a ≫ A.hom = yoneda.map ((c.f i).asOver S) ≫ U.hom := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, ← yonedaEquiv_naturality]
    exact ha
  letI : AlgebraicSpace.Etale U.hom := U.prop
  letI : AlgebraicGeometry.Etale ((c.f i).asOver S).left := c.map_prop i
  let W := smallEtaleSite.mk ((ofOverFunctor S).map ((c.f i).asOver S) ≫ U.hom)
    (smallEtaleSite.etale_precomp _ U.hom)
  let f : W ⟶ U := MorphismProperty.CostructuredArrow.homMk ((c.f i).asOver S) trivial rfl
  let g : W ⟶ A := MorphismProperty.CostructuredArrow.homMk a trivial eqn
  exact ⟨W, f, c.map_prop i, ⟨g⟩, y, hy⟩

set_option backward.isDefEq.respectTransparency false in
/-- A locally surjective scheme atlas covers the terminal sheaf on the small étale site. -/
theorem atlas_terminal {S : Scheme.{u}} {X : AlgebraicSpace S}
    (A : smallEtaleSite X)
    (hA : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) A.hom) :
    Sheaf.IsLocallySurjective (terminal.from ((smallEtaleTopology X).sheafifiedRepresentable A)) := by
  let J := smallEtaleTopology X
  constructor
  intro U t
  apply covering_of_points
  intro x
  obtain ⟨W, f, hf, ⟨g⟩, y, hy⟩ := atlas_pointwise A U hA x
  refine ⟨W, f, hf, ?_, y, hy⟩
  refine ⟨(toSheafify J (uliftYoneda.{u + 1}.obj A)).app (op W) (ULift.up g), ?_⟩
  apply (J.sheafifiedRepresentableHomEquiv _ W).symm.injective
  exact terminal.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
/-- Quasi-compactness supplies a finite affine representable cover of the terminal sheaf.
A finite affine refinement of the quasi-compact scheme atlas is used only inside
this existence proof, never as selected global data. -/
theorem terminal_surjection {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] :
    ∃ 𝒰 : FormalCoproduct.{u + 1} (smallEtaleSite X), ∃ _ : Finite 𝒰.index,
      (∀ i : 𝒰.index, affineEtaleObjects X (𝒰.obj i)) ∧
        Sheaf.IsLocallySurjective
          (terminal.from ((smallEtaleTopology X).sheafifiedRepresentableCoproduct 𝒰)) := by
  obtain ⟨U, a, ha, hsurj, hcompact⟩ :=
    IsQuasiCompact.exists_compact_etaleCover (X := X)
  letI := hcompact
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) :
      MorphismProperty (Over S)).IsStableUnderComposition := by
    rw [MorphismProperty.over_eq_inverseImage]
    infer_instance
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) :
      MorphismProperty (Over S)).IsStableUnderBaseChange :=
    ⟨fun square etaleMap ↦ MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      (square.map (Over.forget S)) etaleMap⟩
  let A : smallEtaleSite X := smallEtaleSite.mk a
    ⟨fun φ hφ ↦ (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf.comp_mem
      φ a hφ ha⟩
  let cover : Scheme.Cover.{u} (Scheme.precoverage (@AlgebraicGeometry.Etale)) U.left :=
    U.left.affineCover.changeProp (fun i ↦ inferInstance)
  letI : QuasiCompactCover cover.toPreZeroHypercover :=
    QuasiCompactCover.of_isOpenMap (fun i ↦ by
      change IsOpenMap (U.left.affineCover.f i)
      exact (U.left.affineCover.f i).isOpenEmbedding.isOpenMap)
  obtain ⟨finiteCover, refinement, hfinite, hopen⟩ :=
    (show ∃ (𝒱 : Scheme.AffineCover.{u} (@AlgebraicGeometry.Etale) U.left)
      (f : 𝒱.cover ⟶ cover), Finite 𝒱.I₀ ∧ ∀ j, AlgebraicGeometry.IsOpenImmersion (f.h₀ j) from
        QuasiCompactCover.exists_hom cover)
  letI := hfinite
  let W (i : finiteCover.I₀) : Over S := Over.mk (finiteCover.cover.f i ≫ U.hom)
  let g (i : finiteCover.I₀) : W i ⟶ U := Over.homMk (finiteCover.cover.f i) rfl
  letI (i : finiteCover.I₀) : AlgebraicGeometry.Etale (g i).left :=
    finiteCover.cover.map_prop i
  let chart (i : finiteCover.I₀) : smallEtaleSite X :=
    smallEtaleSite.mk ((ofOverFunctor S).map (g i) ≫ A.hom)
      (smallEtaleSite.etale_precomp (g i) A.hom)
  let arrow (i : finiteCover.I₀) : chart i ⟶ A :=
    MorphismProperty.CostructuredArrow.homMk (g i) trivial rfl
  let 𝒰 : FormalCoproduct.{u + 1} (smallEtaleSite X) :=
    ⟨ULift.{u + 1} finiteCover.I₀, fun i ↦ chart i.down⟩
  refine ⟨𝒰, inferInstanceAs (Finite (ULift.{u + 1} finiteCover.I₀)), ?_, ?_⟩
  · intro i
    exact inferInstanceAs (IsAffine (Scheme.Spec.obj (op (finiteCover.X i.down))))
  · let J := smallEtaleTopology X
    let k : J.sheafifiedRepresentableCoproduct 𝒰 ⟶ J.sheafifiedRepresentable A :=
      Sigma.desc (fun i : 𝒰.index ↦ J.sheafifiedRepresentableMap (arrow i.down))
    letI : U.left.Over S := ⟨U.hom⟩
    letI (i : finiteCover.cover.I₀) : (finiteCover.cover.X i).Over S :=
      ⟨finiteCover.cover.f i ≫ U.hom⟩
    letI (i : finiteCover.cover.I₀) : (finiteCover.cover.f i).IsOver S := ⟨rfl⟩
    letI : finiteCover.cover.Over S := {
      over := fun i ↦ inferInstanceAs ((finiteCover.cover.X i).Over S)
      isOver_map := fun i ↦ inferInstanceAs ((finiteCover.cover.f i).IsOver S) }
    have mem : Presieve.ofArrows chart arrow ∈ smallEtalePrecoverage X A := by
      refine ⟨finiteCover.cover, inferInstance, ?_⟩
      rw [Presieve.map_ofArrows]
      rfl
    have hEq : Presieve.ofArrows (fun i : 𝒰.index ↦ 𝒰.obj i)
        (fun i ↦ arrow i.down) = Presieve.ofArrows chart arrow :=
      Presieve.ofArrows_comp_eq_of_surjective arrow (fun i ↦ ⟨ULift.up i, rfl⟩)
    have hcov : Sieve.ofArrows (fun i : 𝒰.index ↦ 𝒰.obj i)
        (fun i ↦ arrow i.down) ∈ J A := by
      change Sieve.generate _ ∈ J A
      rw [hEq]
      exact Precoverage.generate_mem_toGrothendieck mem
    letI : Sheaf.IsLocallySurjective k :=
      (J.isLocallySurjective_sigmaDesc_sheafifiedRepresentableMap_iff
        (fun i : 𝒰.index ↦ 𝒰.obj i) (fun i ↦ arrow i.down)).mpr
        ((J.ofArrows_mem_iff_isLocallySurjective_sigmaDesc_uliftYoneda_map
          (fun i : 𝒰.index ↦ arrow i.down)).mp hcov)
    letI := atlas_terminal A hsurj
    have fac : k ≫ terminal.from (J.sheafifiedRepresentable A) =
        terminal.from (J.sheafifiedRepresentableCoproduct 𝒰) := terminal.hom_ext _ _
    rw [← fac]
    infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An atlas of the actual fibre product locally covers the product presheaf, using its prescribed projections. -/
theorem raw_product_surjective {S : Scheme.{u}} {X : AlgebraicSpace S}
    {A U V : smallEtaleSite X}
    (q : ofOver A.left ⟶ pullback U.hom V.hom)
    (hq : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) q)
    (f : A ⟶ U) (g : A ⟶ V)
    (hf : ofOverMap f.left = q ≫ pullback.fst U.hom V.hom)
    (hg : ofOverMap g.left = q ≫ pullback.snd U.hom V.hom) :
    Presheaf.IsLocallySurjective (smallEtaleTopology X)
      (prod.lift (uliftYoneda.{u + 1}.map f) (uliftYoneda.{u + 1}.map g)) := by
  let F := uliftYoneda.{u + 1}.obj U
  let G := uliftYoneda.{u + 1}.obj V
  let σ := prod.lift (uliftYoneda.{u + 1}.map f) (uliftYoneda.{u + 1}.map g)
  constructor
  intro T t
  let τ : uliftYoneda.{u + 1}.obj T ⟶ F ⨯ G := uliftYonedaEquiv.symm t
  let a : T ⟶ U := (uliftYonedaEquiv (τ ≫ prod.fst)).down
  let b : T ⟶ V := (uliftYonedaEquiv (τ ≫ prod.snd)).down
  have hτ₁ : τ ≫ prod.fst = uliftYoneda.{u + 1}.map a := by
    apply uliftYonedaEquiv.injective
    rw [uliftYonedaEquiv_uliftYoneda_map]
  have hτ₂ : τ ≫ prod.snd = uliftYoneda.{u + 1}.map b := by
    apply uliftYonedaEquiv.injective
    rw [uliftYonedaEquiv_uliftYoneda_map]
  have hab : ofOverMap a.left ≫ U.hom = ofOverMap b.left ≫ V.hom :=
    (smallEtaleSite.w a).trans (smallEtaleSite.w b).symm
  let l : ofOver T.left ⟶ pullback U.hom V.hom :=
    pullback.lift (ofOverMap a.left) (ofOverMap b.left) hab
  letI := hq
  have hcover := Presheaf.imageSieve_mem (Scheme.etaleTopology.over S) q (yonedaEquiv l)
  obtain ⟨c, hcOver, hc⟩ :=
    (Scheme.mem_overGrothendieckTopology (P := @AlgebraicGeometry.Etale)
      T.left (Presheaf.imageSieve q (yonedaEquiv l))).mp hcover
  letI := hcOver
  apply covering_of_points
  intro x
  obtain ⟨i, y, hy⟩ := c.exists_eq x
  obtain ⟨d, hd⟩ := hc _ ((c.f i).asOver S) ⟨i⟩
  have hdq : yoneda.map d ≫ q = yoneda.map ((c.f i).asOver S) ≫ l := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, ← yonedaEquiv_naturality]
    exact hd
  letI : AlgebraicSpace.Etale T.hom := T.prop
  letI : AlgebraicGeometry.Etale ((c.f i).asOver S).left := c.map_prop i
  let W : smallEtaleSite X := smallEtaleSite.mk ((ofOverFunctor S).map ((c.f i).asOver S) ≫ T.hom)
    (smallEtaleSite.etale_precomp _ T.hom)
  let k : W ⟶ T := MorphismProperty.CostructuredArrow.homMk ((c.f i).asOver S) trivial rfl
  have he₁ : yoneda.map d ≫ ofOverMap f.left =
      yoneda.map ((c.f i).asOver S) ≫ ofOverMap a.left := by
    calc
      _ = (yoneda.map d ≫ q) ≫ pullback.fst U.hom V.hom :=
        (congrArg (fun z ↦ yoneda.map d ≫ z) hf).trans (Category.assoc _ _ _).symm
      _ = (yoneda.map ((c.f i).asOver S) ≫ l) ≫ pullback.fst U.hom V.hom :=
        congrArg (fun z : ofOver ((c.X i).asOver S) ⟶ pullback U.hom V.hom ↦
          z ≫ pullback.fst U.hom V.hom) hdq
      _ = _ := (Category.assoc _ _ _).trans
        (congrArg (fun z ↦ yoneda.map ((c.f i).asOver S) ≫ z)
          (pullback.lift_fst _ _ hab))
  have he₂ : yoneda.map d ≫ ofOverMap g.left =
      yoneda.map ((c.f i).asOver S) ≫ ofOverMap b.left := by
    calc
      _ = (yoneda.map d ≫ q) ≫ pullback.snd U.hom V.hom :=
        (congrArg (fun z ↦ yoneda.map d ≫ z) hg).trans (Category.assoc _ _ _).symm
      _ = (yoneda.map ((c.f i).asOver S) ≫ l) ≫ pullback.snd U.hom V.hom :=
        congrArg (fun z : ofOver ((c.X i).asOver S) ⟶ pullback U.hom V.hom ↦
          z ≫ pullback.snd U.hom V.hom) hdq
      _ = _ := (Category.assoc _ _ _).trans
        (congrArg (fun z ↦ yoneda.map ((c.f i).asOver S) ≫ z)
          (pullback.lift_snd _ _ hab))
  have hAw : yoneda.map d ≫ A.hom = yoneda.map ((c.f i).asOver S) ≫ T.hom := by
    calc
      _ = (yoneda.map d ≫ ofOverMap f.left) ≫ U.hom :=
        (congrArg (fun z ↦ yoneda.map d ≫ z) (smallEtaleSite.w f).symm).trans
          (Category.assoc _ _ _).symm
      _ = (yoneda.map ((c.f i).asOver S) ≫ ofOverMap a.left) ≫ U.hom :=
        congrArg (fun z : ofOver ((c.X i).asOver S) ⟶ ofOver U.left ↦ z ≫ U.hom) he₁
      _ = _ := (Category.assoc _ _ _).trans
        (congrArg (fun z ↦ yoneda.map ((c.f i).asOver S) ≫ z) (smallEtaleSite.w a))
  let e : W ⟶ A := MorphismProperty.CostructuredArrow.homMk d trivial hAw
  have hef : e ≫ f = k ≫ a := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply yoneda.map_injective
    change yoneda.map (d ≫ f.left) = yoneda.map (((c.f i).asOver S) ≫ a.left)
    exact (yoneda.map_comp _ _).trans (he₁.trans (yoneda.map_comp _ _).symm)
  have heg : e ≫ g = k ≫ b := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply yoneda.map_injective
    change yoneda.map (d ≫ g.left) = yoneda.map (((c.f i).asOver S) ≫ b.left)
    exact (yoneda.map_comp _ _).trans (he₂.trans (yoneda.map_comp _ _).symm)
  have hfac : uliftYoneda.{u + 1}.map e ≫ σ = uliftYoneda.{u + 1}.map k ≫ τ := by
    apply prod.hom_ext
    · calc
        _ = uliftYoneda.map e ≫ uliftYoneda.map f :=
          (Category.assoc _ _ _).trans
            (congrArg (fun z ↦ uliftYoneda.map e ≫ z) (prod.lift_fst _ _))
        _ = uliftYoneda.map (e ≫ f) := (uliftYoneda.map_comp _ _).symm
        _ = uliftYoneda.map (k ≫ a) := congrArg (fun z ↦ uliftYoneda.map z) hef
        _ = uliftYoneda.map k ≫ uliftYoneda.map a := uliftYoneda.map_comp _ _
        _ = _ := (congrArg (fun z ↦ uliftYoneda.map k ≫ z) hτ₁.symm).trans
          (Category.assoc _ _ _).symm
    · calc
        _ = uliftYoneda.map e ≫ uliftYoneda.map g :=
          (Category.assoc _ _ _).trans
            (congrArg (fun z ↦ uliftYoneda.map e ≫ z) (prod.lift_snd _ _))
        _ = uliftYoneda.map (e ≫ g) := (uliftYoneda.map_comp _ _).symm
        _ = uliftYoneda.map (k ≫ b) := congrArg (fun z ↦ uliftYoneda.map z) heg
        _ = uliftYoneda.map k ≫ uliftYoneda.map b := uliftYoneda.map_comp _ _
        _ = _ := (congrArg (fun z ↦ uliftYoneda.map k ≫ z) hτ₂.symm).trans
          (Category.assoc _ _ _).symm
  refine ⟨W, k, c.map_prop i, ⟨ULift.up e, ?_⟩, y, hy⟩
  have ht := congrArg (fun m : uliftYoneda.{u + 1}.obj W ⟶ F ⨯ G ↦ uliftYonedaEquiv m) hfac
  simp only [uliftYonedaEquiv_comp, uliftYonedaEquiv_uliftYoneda_map] at ht
  change σ.app (op W) (ULift.up e) = (F ⨯ G).map k.op t at ht
  exact ht

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Sheafification carries the prescribed atlas projections to a locally surjective product map. The comparison is the canonical product comparison of the sheafification functor. -/
theorem sheaf_product_surjective {S : Scheme.{u}} {X : AlgebraicSpace S}
    {A U V : smallEtaleSite X}
    (q : ofOver A.left ⟶ pullback U.hom V.hom)
    (hq : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) q)
    (f : A ⟶ U) (g : A ⟶ V)
    (hf : ofOverMap f.left = q ≫ pullback.fst U.hom V.hom)
    (hg : ofOverMap g.left = q ≫ pullback.snd U.hom V.hom) :
    Sheaf.IsLocallySurjective
      (prod.lift ((smallEtaleTopology X).sheafifiedRepresentableMap f)
        ((smallEtaleTopology X).sheafifiedRepresentableMap g)) := by
  let J := smallEtaleTopology X
  let L := presheafToSheaf J (Type (u + 1))
  let F := uliftYoneda.{u + 1}.obj U
  let G := uliftYoneda.{u + 1}.obj V
  let σ := prod.lift (uliftYoneda.{u + 1}.map f) (uliftYoneda.{u + 1}.map g)
  have hs := raw_product_surjective q hq f g hf hg
  letI : Sheaf.IsLocallySurjective (L.map σ) :=
    (Presheaf.isLocallySurjective_presheafToSheaf_map_iff J σ).mpr hs
  have hc : L.map σ ≫ prodComparison L F G =
      prod.lift (J.sheafifiedRepresentableMap f) (J.sheafifiedRepresentableMap g) := by
    apply prod.hom_ext
    · calc
        _ = L.map σ ≫ L.map prod.fst :=
          (Category.assoc _ _ _).trans
            (congrArg (fun z ↦ L.map σ ≫ z) (prodComparison_fst L F G))
        _ = L.map (σ ≫ prod.fst) := (L.map_comp _ _).symm
        _ = L.map (uliftYoneda.map f) := congrArg (fun z ↦ L.map z) (prod.lift_fst _ _)
        _ = _ := (prod.lift_fst _ _).symm
    · calc
        _ = L.map σ ≫ L.map prod.snd :=
          (Category.assoc _ _ _).trans
            (congrArg (fun z ↦ L.map σ ≫ z) (prodComparison_snd L F G))
        _ = L.map (σ ≫ prod.snd) := (L.map_comp _ _).symm
        _ = L.map (uliftYoneda.map g) := congrArg (fun z ↦ L.map z) (prod.lift_snd _ _)
        _ = _ := (prod.lift_snd _ _).symm
  rw [← hc]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An affine atlas of the fibre product covers the product of two affine chart sheaves. Only absolute quasi-separatedness of the base space is needed. -/
theorem affine_product_cover {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsAbsolutelyQuasiSeparated X]
    {U V : smallEtaleSite X} (hU : affineEtaleObjects X U) (hV : affineEtaleObjects X V) :
    ∃ (A : smallEtaleSite X) (f : A ⟶ U) (g : A ⟶ V),
      affineEtaleObjects X A ∧
        Sheaf.IsLocallySurjective
          (prod.lift ((smallEtaleTopology X).sheafifiedRepresentableMap f)
            ((smallEtaleTopology X).sheafifiedRepresentableMap g)) := by
  letI : IsAffine U.left.left := hU
  letI : IsAffine V.left.left := hV
  letI : IsQuasiCompact (pullback U.hom V.hom) :=
    (IsAbsolutelyQuasiSeparated.iff_forallAffineQuasiCompactPullback X).mp
      inferInstance U.left V.left U.hom V.hom
  obtain ⟨W, q, hq, hs, hW⟩ := exists_affineEtale_of_isQuasiCompact (pullback U.hom V.hom)
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) :
      MorphismProperty (Over S)).IsStableUnderComposition := by
    rw [MorphismProperty.over_eq_inverseImage]
    infer_instance
  letI : AlgebraicSpace.Etale q := ⟨fun φ hφ ↦
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf.comp_mem _ _ hφ hq⟩
  letI : AlgebraicSpace.Etale U.hom := U.prop
  letI : AlgebraicSpace.Etale V.hom := V.prop
  let A : smallEtaleSite X := smallEtaleSite.mk (q ≫ pullback.fst U.hom V.hom ≫ U.hom)
  let f : A ⟶ U := MorphismProperty.CostructuredArrow.homMk
    (yoneda.preimage (q ≫ pullback.fst U.hom V.hom)) trivial (by
      change yoneda.map (yoneda.preimage (q ≫ pullback.fst U.hom V.hom)) ≫ U.hom =
        q ≫ pullback.fst U.hom V.hom ≫ U.hom
      exact (congrArg (fun z : ofOver W ⟶ ofOver U.left ↦ z ≫ U.hom)
        (yoneda.map_preimage _)).trans (Category.assoc _ _ _))
  let g : A ⟶ V := MorphismProperty.CostructuredArrow.homMk
    (yoneda.preimage (q ≫ pullback.snd U.hom V.hom)) trivial (by
      change yoneda.map (yoneda.preimage (q ≫ pullback.snd U.hom V.hom)) ≫ V.hom =
        q ≫ pullback.fst U.hom V.hom ≫ U.hom
      exact (congrArg (fun z : ofOver W ⟶ ofOver V.left ↦ z ≫ V.hom)
        (yoneda.map_preimage _)).trans ((Category.assoc _ _ _).trans
          (congrArg (fun z : pullback U.hom V.hom ⟶ X ↦ q ≫ z)
            (pullback.condition (f := U.hom) (g := V.hom)).symm)))
  have hf : ofOverMap f.left = q ≫ pullback.fst U.hom V.hom := by
    change yoneda.map (yoneda.preimage _) = _
    exact yoneda.map_preimage _
  have hg : ofOverMap g.left = q ≫ pullback.snd U.hom V.hom := by
    change yoneda.map (yoneda.preimage _) = _
    exact yoneda.map_preimage _
  exact ⟨A, f, g, hW, sheaf_product_surjective q hs f g hf hg⟩

end affineEtaleObjects

set_option backward.isDefEq.respectTransparency false in
/-- Affine objects of the small etale site form a refining basis under qcqs hypotheses. -/
instance affineEtaleObjects.instRefiningBasis {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X] :
    RefiningBasis (smallEtaleTopology X) (affineEtaleObjects X) where
  terminal_surjection := affineEtaleObjects.terminal_surjection X
  cover_refinement := affineEtaleObjects.cover_refinement
  product_surjection hU hV := by
    obtain ⟨A, f, g, hA, hs⟩ := affineEtaleObjects.affine_product_cover X hU hV
    let J := smallEtaleTopology X
    let 𝒱 : FormalCoproduct.{u + 1} (smallEtaleSite X) :=
      ⟨ULift.{u + 1} Unit, fun _ ↦ A⟩
    refine ⟨𝒱, inferInstanceAs (Finite (ULift.{u + 1} Unit)),
      (fun _ ↦ f), (fun _ ↦ g), (fun _ ↦ hA), ?_⟩
    let a : J.sheafifiedRepresentable A ⟶ J.sheafifiedRepresentableCoproduct 𝒱 :=
      Sigma.ι (fun _ : ULift.{u + 1} Unit ↦ J.sheafifiedRepresentable A) (ULift.up ())
    let k : J.sheafifiedRepresentableCoproduct 𝒱 ⟶
        J.sheafifiedRepresentable _ ⨯ J.sheafifiedRepresentable _ :=
      prod.lift (Sigma.desc (fun _ : ULift.{u + 1} Unit ↦ J.sheafifiedRepresentableMap f))
        (Sigma.desc (fun _ : ULift.{u + 1} Unit ↦ J.sheafifiedRepresentableMap g))
    have fac : a ≫ k = prod.lift (J.sheafifiedRepresentableMap f)
        (J.sheafifiedRepresentableMap g) := by
      apply prod.hom_ext
      · dsimp only [a, k]
        simp only [Category.assoc, prod.lift_fst]
        exact Sigma.ι_desc
          (fun _ : ULift.{u + 1} Unit ↦ J.sheafifiedRepresentableMap f) (ULift.up ())
      · dsimp only [a, k]
        simp only [Category.assoc, prod.lift_snd]
        exact Sigma.ι_desc
          (fun _ : ULift.{u + 1} Unit ↦ J.sheafifiedRepresentableMap g) (ULift.up ())
    letI := (Sheaf.isLocallySurjective_iff_epi _).mp hs
    haveI : Epi (a ≫ k) := by
      rw [fac]
      infer_instance
    apply (Sheaf.isLocallySurjective_iff_epi _).mpr
    exact epi_of_epi a k

/-- A qcqs algebraic space has a quasi-compact test set on its small etale topology. -/
instance smallEtaleTopology.instHasTestSet {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X] :
    HasTestSet (smallEtaleTopology X) :=
  ⟨⟨finiteRepresentableCoproducts (smallEtaleTopology X) (affineEtaleObjects X),
    RefiningBasis.isQuasiCompactTestSet _ _⟩⟩

end AlgebraicGeometry.AlgebraicSpace
