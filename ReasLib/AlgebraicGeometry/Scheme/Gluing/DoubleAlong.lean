module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.CategoryTheory.GlueData
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Separated.OpenCover
import ReasLib.AlgebraicGeometry.Scheme.Opens.IntersectionProduct
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Tactic.CrossRefAttribute

/-!
# Doubling a scheme along an open subscheme

This file owns the explicit gluing construction, its two canonical charts,
the overlap, the descent interface, and the fold morphism.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace DoubleAlong

variable {X : Scheme.{u}} (U : X.Opens)

namespace Impl

/-- The universe-lifted two-element index of the gluing presentation. -/
abbrev ChartIndex : Type u := ULift.{u} (Fin 2)

/-- The two copies of the ambient scheme in the gluing construction. -/
abbrev glueU (_ : ChartIndex) : Scheme.{u} := X

/-- The common open subscheme used as every off-diagonal overlap. -/
abbrev glueV (i j : ChartIndex) (_ : i ≠ j) : Scheme.{u} := U.toScheme

/-- The inclusion of an off-diagonal overlap into its source chart. -/
abbrev glueF (i j : ChartIndex) (hij : i ≠ j) : glueV U i j hij ⟶ X := U.ι

/-- The identity transition between the two presentations of the common overlap. -/
abbrev glueT (i j : ChartIndex) (hij : i ≠ j) :
    glueV U i j hij ⟶ glueV U j i hij.symm :=
  𝟙 _

/-- The identity comparison on intersections of off-diagonal overlaps. -/
noncomputable def glueT' (i j l : ChartIndex) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    pullback (glueF U i j hij) (glueF U i l hil) ⟶
      pullback (glueF U j l hjl) (glueF U j i hij.symm) :=
  𝟙 _

/-- The intersection comparison is compatible with the transition maps. -/
theorem glueT'_fac (i j l : ChartIndex) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    glueT' U i j l hij hil hjl ≫
        pullback.snd (glueF U j l hjl) (glueF U j i hij.symm) =
      pullback.fst (glueF U i j hij) (glueF U i l hil) ≫
        glueT U i j hij := by
  change 𝟙 _ ≫ pullback.snd U.ι U.ι = pullback.fst U.ι U.ι ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  exact (cancel_mono U.ι).mp pullback.condition.symm

/-- Opposite overlap transitions are inverse to one another. -/
theorem glueT_inv (i j : ChartIndex) (hij : i ≠ j) :
    glueT U i j hij ≫ glueT U j i hij.symm = 𝟙 _ := by
  exact Category.id_comp _

/-- The identity overlap transitions satisfy the gluing cocycle condition. -/
theorem glueT'_cocycle (i j l : ChartIndex) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    glueT' U i j l hij hil hjl ≫
        glueT' U j l i hjl hij.symm hil.symm ≫
        glueT' U l i j hil.symm hjl.symm hij =
      𝟙 _ := by
  exact Category.id_comp _

/-- Off-diagonal gluing data for two copies of `X` identified along `U`. -/
noncomputable def glueData' : CategoryTheory.GlueData' Scheme.{u} where
  J := ChartIndex
  U := glueU (X := X)
  V := glueV U
  f := glueF U
  f_mono := inferInstance
  t := glueT U
  t' := glueT' U
  t_fac := glueT'_fac U
  t_inv := glueT_inv U
  cocycle := glueT'_cocycle U

/-- Every chart map in the completed gluing data is an open immersion. -/
theorem glueData_f_open (i j) :
    IsOpenImmersion
      ((CategoryTheory.GlueData.ofGlueData' (glueData' U)).f i j) := by
  classical
  dsimp only [CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f']
  split_ifs
  · infer_instance
  · change IsOpenImmersion (eqToHom _ ≫ U.ι)
    infer_instance

/-- Scheme gluing data for two copies of `X` identified along `U`. -/
noncomputable def glueData : Scheme.GlueData.{u} where
  toGlueData := CategoryTheory.GlueData.ofGlueData' (glueData' U)
  f_open := glueData_f_open U

end Impl

/-- The gluing datum for two copies of `X` identified along `U`. -/
@[stacks 01KL "doubled-scheme gluing datum"]
noncomputable abbrev glueData : Scheme.GlueData.{u} :=
  Impl.glueData U

end DoubleAlong

/-- The scheme obtained by gluing two copies of `X` along `U` by the identity. -/
@[stacks 01KL]
noncomputable def doubleAlong {X : Scheme.{u}} (U : X.Opens) : Scheme.{u} :=
  (DoubleAlong.glueData U).glued

namespace DoubleAlong

variable {X : Scheme.{u}} (U : X.Opens)

namespace Impl

/-- The implementation compatibility bridge used by the public descent map. -/
theorem compatible {Y : Scheme.{u}} (f : Fin 2 → (X ⟶ Y))
    (hf : U.ι ≫ f 0 = U.ι ≫ f 1) (i j : ChartIndex) :
    (glueData U).f i j ≫ f i.down =
      ((glueData U).t i j ≫ (glueData U).f j i) ≫ f j.down := by
  classical
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  fin_cases i <;> fin_cases j <;>
    simp [glueData, CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
      glueData', glueT, glueF, Category.assoc]
  · exact congrArg (fun g ↦ eqToHom _ ≫ g) hf
  · exact congrArg (fun g ↦ eqToHom _ ≫ g) hf.symm

/-- The implementation compatibility proof for the identity pair used by `fold`. -/
theorem foldAgreement : U.ι ≫ 𝟙 X = U.ι ≫ 𝟙 X := by
  rfl

end Impl

/-- The canonical open immersion of the `i`-th copy of `X` into `doubleAlong U`. -/
@[stacks 01KL "doubled-scheme chart map"]
abbrev chartMap (i : Fin 2) : X ⟶ doubleAlong U :=
  (glueData U).ι (ULift.up i)

/-- A canonical chart map into the doubled scheme is an open immersion. -/
@[stacks 01KL "doubled-scheme chart open immersion", instance]
theorem chartMap_isOpenImmersion (i : Fin 2) :
    IsOpenImmersion (chartMap U i) := by
  exact (glueData U).ι_isOpenImmersion (ULift.up i)

/-- The image of one of the two canonical charts in `doubleAlong U`. -/
@[stacks 01KL "doubled-scheme chart"]
abbrev chart (i : Fin 2) : (doubleAlong U).Opens :=
  (chartMap U i).opensRange

/-- The canonical identification of a doubled chart with the original scheme. -/
@[stacks 01KL "doubled-scheme chart isomorphism"]
noncomputable def chartIso (i : Fin 2) :
    (chart U i).toScheme ≅ X :=
  (chartMap U i).isoOpensRange.symm

/-- If `X` is affine, each canonical chart of `doubleAlong U` is affine. -/
@[stacks 01KL "doubled-scheme affine chart"]
theorem chart_isAffineOpen [IsAffine X] (i : Fin 2) :
    IsAffineOpen (chart U i) := by
  exact AlgebraicGeometry.isAffineOpen_opensRange (chartMap U i)

/-- The two canonical charts cover `doubleAlong U`. -/
@[stacks 01KL "doubled-scheme chart cover"]
theorem chart_cover : chart U 0 ⊔ chart U 1 = ⊤ := by
  apply TopologicalSpace.Opens.ext
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨⟨i⟩, y, rfl⟩ := (glueData U).ι_jointly_surjective x
  fin_cases i
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

/-- The common overlap mapped into `doubleAlong U` through the first chart. -/
@[stacks 01KL "doubled-scheme overlap map"]
noncomputable abbrev overlapMap : U.toScheme ⟶ doubleAlong U :=
  U.ι ≫ chartMap U 0

/-- The range of the common-overlap map is the intersection of the two canonical charts. -/
@[stacks 01KL "doubled-scheme overlap range"]
theorem overlapMap_opensRange :
    (overlapMap U).opensRange = chart U 0 ⊓ chart U 1 := by
  have h := (glueData U).glue_condition (ULift.up (0 : Fin 2)) (ULift.up (1 : Fin 2))
  simp [glueData, Impl.glueData, CategoryTheory.GlueData.ofGlueData',
    CategoryTheory.GlueData'.f', Impl.glueData', Impl.glueT, Impl.glueF] at h
  have hglue : U.ι ≫ chartMap U 0 = U.ι ≫ chartMap U 1 :=
    (cancel_epi _).mp h.symm
  apply TopologicalSpace.Opens.ext
  ext z
  change (∃ a : U.toScheme, (U.ι ≫ chartMap U 0) a = z) ↔
    ((∃ x : X, chartMap U 0 x = z) ∧ ∃ y : X, chartMap U 1 y = z)
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨U.ι a, rfl⟩, ⟨U.ι a,
      (congrArg (fun f : U.toScheme ⟶ doubleAlong U ↦ f a) hglue).symm⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    have hrel := ((glueData U).ι_eq_iff (ULift.up (0 : Fin 2))
      (ULift.up (1 : Fin 2)) x y).mp hy.symm
    simp [Scheme.GlueData.Rel, glueData, Impl.glueData,
      CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
      Impl.glueData', Impl.glueF, Impl.glueT] at hrel
    obtain ⟨a, ha, _⟩ := hrel
    have hx : x ∈ U := by
      rw [← ha]
      exact Subtype.property _
    exact ⟨⟨x, hx⟩, rfl⟩

/-- Mapping the common overlap through either chart gives the same morphism. -/
@[stacks 01KL "doubled-scheme overlap identification", reassoc]
theorem overlapMap_eq_secondChart :
    overlapMap U = U.ι ≫ chartMap U 1 := by
  have h := (glueData U).glue_condition (ULift.up (0 : Fin 2)) (ULift.up (1 : Fin 2))
  simp [glueData, Impl.glueData, CategoryTheory.GlueData.ofGlueData',
    CategoryTheory.GlueData'.f', Impl.glueData', Impl.glueT, Impl.glueF] at h
  exact (cancel_epi _).mp h.symm

/-- If the doubled scheme is separated, the open along which it is glued is closed in `X`.

This is the generic geometric obstruction behind the standard doubled-origin examples. -/
@[stacks 01KL "separated doubling forces a closed overlap"]
theorem overlap_isClosed [(doubleAlong U).IsSeparated] :
    IsClosed (U : Set X) := by
  have he := (equalizer.ι (chartMap U 0) (chartMap U 1)).isClosedEmbedding.isClosed_range
  convert he using 1
  ext x
  constructor
  · intro hx
    exact ⟨equalizer.lift U.ι (overlapMap_eq_secondChart U) ⟨x, hx⟩,
      congrArg (fun f : U.toScheme ⟶ X ↦ f ⟨x, hx⟩) (equalizer.lift_ι _ _)⟩
  · rintro ⟨y, rfl⟩
    have h := congrArg (fun f ↦ f y) (equalizer.condition (chartMap U 0) (chartMap U 1))
    have hrel := ((glueData U).ι_eq_iff (ULift.up (0 : Fin 2))
      (ULift.up (1 : Fin 2)) _ _).mp h
    simp [Scheme.GlueData.Rel, glueData, Impl.glueData,
      CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
      Impl.glueData', Impl.glueF, Impl.glueT] at hrel
    obtain ⟨a, ha, _⟩ := hrel
    change U.ι _ = (equalizer.ι (chartMap U 0) (chartMap U 1)) y at ha
    rw [← ha]
    exact Subtype.property _

/-- Doubling along an open which is not closed produces a non-separated scheme. -/
@[stacks 01KL "nonseparated doubling along a nonclosed open"]
theorem not_isSeparated_of_not_isClosed
    (hU : ¬ IsClosed (U : Set X)) :
    ¬ (doubleAlong U).IsSeparated := by
  intro h
  exact hU (overlap_isClosed U)

/-- If `X` is separated, doubling along an open `U` is separated whenever `U` is closed. -/
@[stacks 01KL "separated doubling along a closed open"]
theorem isSeparated_of_isClosed [X.IsSeparated]
    (hU : IsClosed (U : Set X)) :
    (doubleAlong U).IsSeparated := by
  let f : doubleAlong U ⟶ ⊤_ Scheme := terminal.from _
  let A := chart U 0
  let B := chart U 1
  have hA : IsSeparated (A.ι ≫ f) := by
    haveI : A.toScheme.IsSeparated := by
      constructor
      let e : Arrow.mk (terminal.from A.toScheme) ≅ Arrow.mk (terminal.from X) :=
        Arrow.isoMk (chartIso U 0) (Iso.refl _) (by apply terminal.hom_ext)
      exact (MorphismProperty.arrow_mk_iso_iff @IsSeparated e).mpr inferInstance
    infer_instance
  have hB : IsSeparated (B.ι ≫ f) := by
    haveI : B.toScheme.IsSeparated := by
      constructor
      let e : Arrow.mk (terminal.from B.toScheme) ≅ Arrow.mk (terminal.from X) :=
        Arrow.isoMk (chartIso U 1) (Iso.refl _) (by apply terminal.hom_ext)
      exact (MorphismProperty.arrow_mk_iso_iff @IsSeparated e).mpr inferInstance
    infer_instance
  letI : IsSeparated (A.ι ≫ f) := hA
  letI : IsSeparated (B.ι ≫ f) := hB
  let hAf : A.ι ≫ f = terminal.from A.toScheme := by apply terminal.hom_ext
  let hBf : B.ι ≫ f = terminal.from B.toScheme := by apply terminal.hom_ext
  let j₀ : (A ⊓ B).toScheme ⟶ pullback (terminal.from A.toScheme) (terminal.from B.toScheme) :=
    pullback.lift ((doubleAlong U).homOfLE inf_le_left)
      ((doubleAlong U).homOfLE inf_le_right) (by apply terminal.hom_ext)
  let ePB₀ : pullback (A.ι ≫ f) (B.ι ≫ f) ≅
      pullback (terminal.from A.toScheme) (terminal.from B.toScheme) :=
    pullback.congrHom hAf hBf
  let j : (A ⊓ B).toScheme ⟶ pullback (A.ι ≫ f) (B.ι ≫ f) :=
    j₀ ≫ ePB₀.inv
  let jcan : (A ⊓ B).toScheme ⟶ pullback (A.ι ≫ f) (B.ι ≫ f) :=
    pullback.lift ((doubleAlong U).homOfLE inf_le_left)
      ((doubleAlong U).homOfLE inf_le_right) (by simp [f])
  have hfst_hom : ePB₀.hom ≫ pullback.fst (terminal.from A.toScheme)
      (terminal.from B.toScheme) = pullback.fst (A.ι ≫ f) (B.ι ≫ f) := by
    dsimp [ePB₀, pullback.congrHom]
    rw [pullback.lift_fst, Category.comp_id]
  have hsnd_hom : ePB₀.hom ≫ pullback.snd (terminal.from A.toScheme)
      (terminal.from B.toScheme) = pullback.snd (A.ι ≫ f) (B.ι ≫ f) := by
    dsimp [ePB₀, pullback.congrHom]
    rw [pullback.lift_snd, Category.comp_id]
  have hefst : ePB₀.inv ≫ pullback.fst (A.ι ≫ f) (B.ι ≫ f) =
      pullback.fst (terminal.from A.toScheme) (terminal.from B.toScheme) := by
    rw [← hfst_hom, ← Category.assoc]
    simp
  have hesnd : ePB₀.inv ≫ pullback.snd (A.ι ≫ f) (B.ι ≫ f) =
      pullback.snd (terminal.from A.toScheme) (terminal.from B.toScheme) := by
    rw [← hsnd_hom, ← Category.assoc]
    simp
  have hj : jcan = j := by
    apply pullback.hom_ext
    · change jcan ≫ pullback.fst (A.ι ≫ f) (B.ι ≫ f) =
        j₀ ≫ ePB₀.inv ≫ pullback.fst (A.ι ≫ f) (B.ι ≫ f)
      rw [pullback.lift_fst, hefst, pullback.lift_fst]
    · change jcan ≫ pullback.snd (A.ι ≫ f) (B.ι ≫ f) =
        j₀ ≫ ePB₀.inv ≫ pullback.snd (A.ι ≫ f) (B.ι ≫ f)
      rw [pullback.lift_snd, hesnd, pullback.lift_snd]
  let ePB : pullback (A.ι ≫ f) (B.ι ≫ f) ≅ A.toScheme ⨯ B.toScheme :=
    ePB₀ ≪≫ (prodIsoPullback A.toScheme B.toScheme).symm
  have hmap : j ≫ ePB.hom = Scheme.Opens.interToProduct A B := by
    dsimp [j, ePB]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    apply prod.hom_ext
    · rw [Category.assoc, prodIsoPullback_inv_fst]
      rw [pullback.lift_fst]
      simp only [Scheme.Opens.interToProduct]
      rw [prod.lift_fst, Scheme.Hom.resLE_id]
    · rw [Category.assoc, prodIsoPullback_inv_snd]
      rw [pullback.lift_snd]
      simp only [Scheme.Opens.interToProduct]
      rw [prod.lift_snd, Scheme.Hom.resLE_id]
  let eSrc : U.toScheme ≅ (A ⊓ B).toScheme :=
    (overlapMap U).isoOpensRange ≪≫ (doubleAlong U).isoOfEq (overlapMap_opensRange U)
  let uInfIso : U.toScheme ≅ (U ⊓ U).toScheme := X.isoOfEq (inf_idem U).symm
  letI : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion U.ι (by
    rw [Scheme.Opens.range_ι]
    exact hU)
  have hprod : IsClosedImmersion (prod.map U.ι U.ι) := by
    have h₁ : IsClosedImmersion (prod.map U.ι (𝟙 U.toScheme)) := by
      exact MorphismProperty.of_isPullback
        (IsPullback.of_prod_fst_with_id U.ι U.toScheme) inferInstance
    have h₂ : IsClosedImmersion (prod.map (𝟙 X) U.ι) := by
      have h₁X : IsClosedImmersion (prod.map U.ι (𝟙 X)) := by
        exact MorphismProperty.of_isPullback (IsPullback.of_prod_fst_with_id U.ι X) inferInstance
      have h₂X : IsClosedImmersion (prod.map U.ι (𝟙 X) ≫ (prod.braiding X X).hom) := by
        apply (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion
          (prod.map U.ι (𝟙 X)) (prod.braiding X X).hom).mpr
        exact h₁X
      have h₃X : IsClosedImmersion ((prod.braiding U.toScheme X).hom ≫ prod.map (𝟙 X) U.ι) := by
        rw [← braid_natural]
        exact h₂X
      exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
        (prod.braiding U.toScheme X).hom (prod.map (𝟙 X) U.ι)).mp h₃X
    have hcomp : prod.map U.ι (𝟙 U.toScheme) ≫ prod.map (𝟙 X) U.ι =
        prod.map U.ι U.ι := by simp
    rw [← hcomp]
    exact inferInstance
  have hcross : IsClosedImmersion
      (uInfIso.hom ≫ Scheme.Opens.interToProduct U U ≫ prod.map U.ι U.ι ≫
        prod.map (chartIso U 0).inv (chartIso U 1).inv) := by
    infer_instance
  have hEq : eSrc.hom ≫ Scheme.Opens.interToProduct A B =
      uInfIso.hom ≫ Scheme.Opens.interToProduct U U ≫ prod.map U.ι U.ι ≫
        prod.map (chartIso U 0).inv (chartIso U 1).inv := by
    apply prod.hom_ext
    · rw [Category.assoc, Scheme.Opens.interToProduct_fst]
      apply (cancel_mono A.ι).mp
      simp [Category.assoc, eSrc, uInfIso, overlapMap, chartIso,
        chartMap, A, B]
    · rw [Category.assoc, Scheme.Opens.interToProduct_snd]
      apply (cancel_mono B.ι).mp
      simp [Category.assoc, eSrc, uInfIso, overlapMap, chartIso,
        chartMap, A, B]
      simpa [overlapMap] using overlapMap_eq_secondChart U
  have htarget : IsClosedImmersion (Scheme.Opens.interToProduct A B) := by
    apply (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
      eSrc.hom (Scheme.Opens.interToProduct A B)).mp
    rw [hEq]
    exact hcross
  letI : IsClosedImmersion j := by
    apply (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion j ePB.hom).mp
    rw [hmap]
    exact htarget
  letI : IsClosedImmersion jcan := by
    rw [hj]
    infer_instance
  constructor
  exact AlgebraicGeometry.IsSeparated.of_sup_eq_top f A B (chart_cover U)

/-- For a separated scheme `X`, doubling along an open is separated exactly when the open is
closed in `X`. -/
@[stacks 01KL "separatedness criterion for doubled schemes"]
theorem isSeparated_iff [X.IsSeparated] :
    (doubleAlong U).IsSeparated ↔ IsClosed (U : Set X) := by
  exact ⟨fun _ ↦ overlap_isClosed U, isSeparated_of_isClosed U⟩

/-- Glue two morphisms `X ⟶ Y` that agree on `U` into a morphism `doubleAlong U ⟶ Y`. -/
@[stacks 01KL "doubled-scheme descent map"]
noncomputable def desc {Y : Scheme.{u}} (f : Fin 2 → (X ⟶ Y))
    (hf : U.ι ≫ f 0 = U.ι ≫ f 1) :
    doubleAlong U ⟶ Y :=
  (glueData U).toGlueData.desc Y (fun i ↦ f i.down) (Impl.compatible U f hf)

/-- The glued morphism restricts to the prescribed morphism on each canonical copy. -/
@[reassoc (attr := simp), stacks 01KL "doubled-scheme descent restriction"]
theorem chartMap_desc {Y : Scheme.{u}} (f : Fin 2 → (X ⟶ Y))
    (hf : U.ι ≫ f 0 = U.ι ≫ f 1) (i : Fin 2) :
    chartMap U i ≫ desc U f hf = f i := by
  exact Multicoequalizer.π_desc _ _ _ _ _

/-- Morphisms out of `doubleAlong U` are determined on the two canonical copies of `X`. -/
@[ext, stacks 01KL "doubled-scheme morphism extensionality"]
theorem hom_ext {Y : Scheme.{u}} {f g : doubleAlong U ⟶ Y}
    (h : ∀ i : Fin 2, chartMap U i ≫ f = chartMap U i ≫ g) :
    f = g := by
  apply Multicoequalizer.hom_ext
  intro i
  exact h i.down

/-- A compatible pair glues to the unique morphism with the prescribed chart restrictions. -/
@[stacks 01KL "doubled-scheme descent uniqueness"]
theorem desc_unique {Y : Scheme.{u}} (f : Fin 2 → (X ⟶ Y))
    (hf : U.ι ≫ f 0 = U.ι ≫ f 1) (g : doubleAlong U ⟶ Y)
    (hg : ∀ i : Fin 2, chartMap U i ≫ g = f i) :
    g = desc U f hf := by
  apply hom_ext U
  intro i
  rw [hg i, chartMap_desc]

/-- A pair of morphisms from the two copies of `X` which agree after restriction to `U`. -/
@[stacks 01KL "compatible pair for doubled-scheme descent"]
def CompatiblePair (Y : Scheme.{u}) :=
  { f : Fin 2 → (X ⟶ Y) // U.ι ≫ f 0 = U.ι ≫ f 1 }

/-- Restricting a morphism from `doubleAlong U` to its two charts gives a compatible pair. -/
@[stacks 01KL "restriction to a compatible doubled-scheme pair"]
theorem restrictPair_compatible {Y : Scheme.{u}} (g : doubleAlong U ⟶ Y) :
    U.ι ≫ chartMap U 0 ≫ g = U.ι ≫ chartMap U 1 ≫ g := by
  simpa only [Category.assoc] using
    congrArg (fun f : U.toScheme ⟶ doubleAlong U ↦ f ≫ g)
      (overlapMap_eq_secondChart U)

/-- Restrict a morphism from `doubleAlong U` to the two canonical copies of `X`. -/
@[stacks 01KL "doubled-scheme restriction pair"]
noncomputable def restrictPair {Y : Scheme.{u}} (g : doubleAlong U ⟶ Y) :
    CompatiblePair U Y :=
  ⟨fun i ↦ chartMap U i ≫ g, restrictPair_compatible U g⟩

/-- Descend a compatible pair of morphisms from the two canonical copies of `X`. -/
@[stacks 01KL "doubled-scheme compatible-pair descent"]
noncomputable def descPair {Y : Scheme.{u}} (f : CompatiblePair U Y) :
    doubleAlong U ⟶ Y :=
  desc U f.1 f.2

/-- Descending the restrictions of a morphism recovers that morphism. -/
@[stacks 01KL "doubled-scheme descent after restriction"]
theorem descPair_restrictPair {Y : Scheme.{u}} (g : doubleAlong U ⟶ Y) :
    descPair U (restrictPair U g) = g := by
  apply hom_ext U
  intro i
  exact chartMap_desc U _ _ i

/-- Restricting a descended compatible pair recovers the original pair. -/
@[stacks 01KL "doubled-scheme restriction after descent"]
theorem restrictPair_descPair {Y : Scheme.{u}} (f : CompatiblePair U Y) :
    restrictPair U (descPair U f) = f := by
  apply Subtype.ext
  funext i
  exact chartMap_desc U f.1 f.2 i

/-- Morphisms from `doubleAlong U` are canonically equivalent to compatible pairs of morphisms
from `X`. -/
@[stacks 01KL "doubled scheme descent equivalence"]
noncomputable def homEquiv (Y : Scheme.{u}) :
    (doubleAlong U ⟶ Y) ≃ CompatiblePair U Y where
  toFun := restrictPair U
  invFun := descPair U
  left_inv := descPair_restrictPair U
  right_inv := restrictPair_descPair U

/-- The forward map of the doubled-scheme equivalence restricts a morphism to both charts. -/
@[simp, stacks 01KL "doubled-scheme descent equivalence forward map"]
theorem homEquiv_apply (Y : Scheme.{u}) (g : doubleAlong U ⟶ Y) :
    homEquiv U Y g = restrictPair U g := by
  rfl

/-- The inverse map of the doubled-scheme equivalence descends a compatible pair. -/
@[simp, stacks 01KL "doubled-scheme descent equivalence inverse map"]
theorem homEquiv_symm_apply (Y : Scheme.{u}) (f : CompatiblePair U Y) :
    (homEquiv U Y).symm f = descPair U f := by
  rfl

/-- The canonical fold morphism from `doubleAlong U` to `X`. -/
@[stacks 01KL "doubled-scheme fold"]
noncomputable def fold : doubleAlong U ⟶ X :=
  desc U (fun _ ↦ 𝟙 X) (Impl.foldAgreement U)

/-- The explicit comparison from a canonical chart to the original scheme, obtained by
restricting the fold. -/
@[stacks 01KL "doubled-scheme chart comparison"]
noncomputable abbrev chartComparison (i : Fin 2) : (chart U i).toScheme ⟶ X :=
  (chartIso U i).hom

/-- On each canonical chart, the fold is the explicit chart comparison. -/
@[reassoc (attr := simp), stacks 01KL "doubled-scheme chart comparison restriction"]
theorem chart_ι_fold (i : Fin 2) :
    (chart U i).ι ≫ fold U = chartComparison U i := by
  change (chart U i).ι ≫ fold U = (chartMap U i).isoOpensRange.inv
  rw [← (chartMap U i).isoOpensRange_inv_comp, Category.assoc]
  change (chartMap U i).isoOpensRange.inv ≫
    (chartMap U i ≫ desc U (fun _ ↦ 𝟙 X) (Impl.foldAgreement U)) = _
  rw [chartMap_desc, Category.comp_id]

/-- The restriction of a descended morphism to a canonical chart is its chart comparison followed
by the prescribed morphism from that copy of `X`. -/
@[reassoc (attr := simp), stacks 01KL "doubled-scheme chart descent restriction"]
theorem chart_ι_desc {Y : Scheme.{u}} (f : Fin 2 → (X ⟶ Y))
    (hf : U.ι ≫ f 0 = U.ι ≫ f 1) (i : Fin 2) :
    (chart U i).ι ≫ desc U f hf = chartComparison U i ≫ f i := by
  change (chart U i).ι ≫ desc U f hf = (chartMap U i).isoOpensRange.inv ≫ f i
  rw [← (chartMap U i).isoOpensRange_inv_comp, Category.assoc, chartMap_desc]

/-- The fold restricts to the identity on each canonical copy of `X`. -/
@[reassoc (attr := simp), stacks 01KL "doubled-scheme fold restriction"]
theorem chartMap_fold (i : Fin 2) : chartMap U i ≫ fold U = 𝟙 X := by
  exact chartMap_desc U _ _ i

/-- The fold is determined by its restrictions to the canonical charts. -/
@[stacks 01KL "doubled-scheme fold uniqueness"]
theorem fold_unique_chartMap (g : doubleAlong U ⟶ X)
    (hg : ∀ i : Fin 2, chartMap U i ≫ g = 𝟙 X) :
    g = fold U := by
  exact desc_unique U _ _ g hg

/-- The copy of a point `x : X` lying in the `i`-th canonical chart. -/
@[stacks 01KL "point in a doubled-scheme chart"]
noncomputable def point (i : Fin 2) (x : X) : doubleAlong U :=
  (chartMap U i).base x

/-- The `i`-th copy of a point lies in the `i`-th canonical chart. -/
@[simp, stacks 01KL "doubled point belongs to its chart"]
theorem point_mem_chart (i : Fin 2) (x : X) :
    point U i x ∈ chart U i := by
  exact ⟨x, rfl⟩

/-- Folding either copy of a point recovers the original point. -/
@[simp, stacks 01KL "fold on doubled points"]
theorem fold_point (i : Fin 2) (x : X) :
    (fold U).base (point U i x) = x := by
  exact congrArg (fun f : X ⟶ X ↦ f x) (chartMap_fold U i)

/-- The fold identifies the images of the two canonical copies of every point. -/
@[stacks 01KL "fold identifies doubled points"]
theorem fold_point_zero_eq_one (x : X) :
    (fold U).base (point U 0 x) = (fold U).base (point U 1 x) := by
  rw [fold_point, fold_point]

/-- A point in the gluing open has the same image in the two canonical charts. -/
@[stacks 01KL "doubled points agree on the gluing open"]
theorem point_zero_eq_point_one_of_mem (x : X) (hx : x ∈ U) :
    point U 0 x = point U 1 x := by
  exact congrArg (fun f : U.toScheme ⟶ doubleAlong U ↦ f ⟨x, hx⟩)
    (overlapMap_eq_secondChart U)

/-- A point outside the gluing open gives two distinct points in the doubled scheme. -/
@[stacks 01KL "doubled points differ off the gluing open"]
theorem point_zero_ne_point_one_of_not_mem (x : X) (hx : x ∉ U) :
    point U 0 x ≠ point U 1 x := by
  intro h
  have h' := ((glueData U).ι_eq_iff (ULift.up (0 : Fin 2))
    (ULift.up (1 : Fin 2)) x x).mp h
  simp [Scheme.GlueData.Rel, glueData, Impl.glueData,
    CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
    Impl.glueData', Impl.glueF, Impl.glueT] at h'
  obtain ⟨z, hz, _⟩ := h'
  apply hx
  rw [← hz]
  exact Subtype.property _

/-- The two copies of a point are identified exactly on the gluing open. -/
@[simp, stacks 01KL "doubled-point identification criterion"]
theorem point_zero_eq_point_one_iff (x : X) :
    point U 0 x = point U 1 x ↔ x ∈ U := by
  exact ⟨fun h ↦ Classical.byContradiction fun hx ↦
    point_zero_ne_point_one_of_not_mem U x hx h,
    point_zero_eq_point_one_of_mem U x⟩

end DoubleAlong
end AlgebraicGeometry.Scheme
