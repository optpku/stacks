module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Extension
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AlmostCocontinuous

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u
universe uC vC wD uA vA

namespace CategoryTheory

namespace AlmostRan

variable {C : Type uC} [Category.{vC} C] {D : Type wD} [Category.{vC} D]
variable (G : C ⥤ D)
variable {A : Type uA} [Category.{vA} A] [HasZeroMorphisms A] [HasZeroObject A]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [G.IsAlmostCocontinuous J K]
variable [∀ (F : Cᵒᵖ ⥤ A), G.op.HasPointwiseRightKanExtension F]

variable {F : Cᵒᵖ ⥤ A} (hF : Presheaf.IsSheaf J F)
variable (hzero : ∀ {Y : C}, K.IsSheafTheoreticallyEmpty (G.obj Y) → IsZero (F.obj (op Y)))

open CategoryTheory.Presieve

set_option backward.defeqAttrib.useBackward true in
noncomputable def liftAux {X : D} {S : K.Cover X}
    (hF : Presheaf.IsSheaf J F)
    (hzero : ∀ {Y : C}, K.IsSheafTheoreticallyEmpty (G.obj Y) →
      IsZero (F.obj (op Y)))
    (R : Dᵒᵖ ⥤ A) (α : G.op ⋙ R ⟶ F)
    (hR : (Functor.RightExtension.mk _ α).IsPointwiseRightKanExtension)
    (s : Multifork (S.index R)) {Y : C} (f : G.obj Y ⟶ X) : s.pt ⟶ F.obj (op Y) :=
  Multifork.IsLimit.lift
    (hF.isLimitMultifork ⟨_, G.almost_cover_lift J K
      (K.pullback_stable f S.2)⟩)
    (fun k ↦ by
      by_cases he : K.IsSheafTheoreticallyEmpty (G.obj k.Y)
      · exact 0
      · have hk : (S.1.pullback f).functorPullback G k.f := by
          exact ((Sieve.almostPullback_apply G K (S.1.pullback f) _).mp k.hf).resolve_left he
        exact s.ι ⟨_, G.map k.f ≫ f, hk⟩ ≫ α.app (op k.Y))
    (by
      intro { fst := ⟨Y₁, p₁, hp₁⟩, snd := ⟨Y₂, p₂, hp₂⟩, r := ⟨W, g₁, g₂, w⟩ }
      dsimp at g₁ g₂ w ⊢
      by_cases he₁ : K.IsSheafTheoreticallyEmpty (G.obj Y₁)
      · have heZ := GrothendieckTopology.IsSheafTheoreticallyEmpty.of_arrow he₁ (G.map g₁)
        exact (hzero heZ).eq_of_tgt _ _
      by_cases he₂ : K.IsSheafTheoreticallyEmpty (G.obj Y₂)
      · have heZ := GrothendieckTopology.IsSheafTheoreticallyEmpty.of_arrow he₂ (G.map g₂)
        exact (hzero heZ).eq_of_tgt _ _
      · have hk₁' : (S.1.pullback f).functorPullback G p₁ := by
          exact ((Sieve.almostPullback_apply G K (S.1.pullback f) _).mp hp₁).resolve_left he₁
        have hk₂' : (S.1.pullback f).functorPullback G p₂ := by
          exact ((Sieve.almostPullback_apply G K (S.1.pullback f) _).mp hp₂).resolve_left he₂
        simp only [dif_neg he₁, dif_neg he₂, Category.assoc, ← α.naturality, Functor.comp_map,
          Functor.op_map, Quiver.Hom.unop_op]
        apply s.condition_assoc
          { fst.hf := hk₁'
            snd.hf := hk₂'
            r.g₁ := G.map g₁
            r.g₂ := G.map g₂
            r.w := by simpa using congrArg G.map w =≫ f
            .. })

set_option backward.defeqAttrib.useBackward true in
lemma liftAux_map {X : D} {S : K.Cover X}
    (hF : Presheaf.IsSheaf J F)
    (hzero : ∀ {Y : C}, K.IsSheafTheoreticallyEmpty (G.obj Y) →
      IsZero (F.obj (op Y)))
    (R : Dᵒᵖ ⥤ A) (α : G.op ⋙ R ⟶ F)
    (hR : (Functor.RightExtension.mk _ α).IsPointwiseRightKanExtension)
    (s : Multifork (S.index R)) {Y : C} (f : G.obj Y ⟶ X)
    {W : C} (g : W ⟶ Y) (i : S.Arrow)
    (h : G.obj W ⟶ i.Y) (w : h ≫ i.f = G.map g ≫ f) :
    liftAux G J K hF hzero R α hR s f ≫ F.map g.op =
      s.ι i ≫ R.map h.op ≫ α.app (op W) := by
  have hg : (Sieve.almostPullback G K (S.1.pullback f)) g := by
    apply (Sieve.almostPullback_apply G K (S.1.pullback f) _).2
    right
    change (S.1.pullback f) (G.map g)
    rw [Sieve.pullback_apply]
    rw [← w]
    exact S.1.downward_closed i.hf h
  let T : J.Cover Y :=
    ⟨Sieve.almostPullback G K (S.1.pullback f),
      G.almost_cover_lift J K (K.pullback_stable f S.2)⟩
  change Multifork.IsLimit.lift (Presheaf.IsSheaf.isLimitMultifork hF T) _ _ ≫
      F.map g.op = _
  refine (Multifork.IsLimit.fac (Presheaf.IsSheaf.isLimitMultifork hF T) _ _
    (⟨_, g, hg⟩ : T.Arrow)).trans ?_
  simp only [Category.assoc]
  congr 1
  let r : S.Relation :=
    { fst.Y := G.obj W
      fst.f := G.map g ≫ f
      fst.hf := by rw [← w]; exact S.1.downward_closed i.hf h
      snd := i
      r.Z := G.obj W
      r.g₁ := 𝟙 _
      r.g₂ := h
      r.w := by simpa using w.symm }
  by_cases heW : K.IsSheafTheoreticallyEmpty (G.obj W)
  · exact (hzero heW).eq_of_tgt _ _
  · simp only [dif_neg heW]
    have hs := congrArg (fun q => q ≫ α.app (op W)) (s.condition r)
    simpa [r, GrothendieckTopology.Cover.shape_fst, GrothendieckTopology.Cover.shape_snd,
      GrothendieckTopology.Cover.shape, GrothendieckTopology.Cover.index,
      Category.assoc, ← α.naturality, Functor.comp_map,
      Functor.op_map, Quiver.Hom.unop_op] using hs

lemma liftAux_map' {X : D} {S : K.Cover X}
    (hF : Presheaf.IsSheaf J F)
    (hzero : ∀ {Y : C}, K.IsSheafTheoreticallyEmpty (G.obj Y) →
      IsZero (F.obj (op Y)))
    (R : Dᵒᵖ ⥤ A) (α : G.op ⋙ R ⟶ F)
    (hR : (Functor.RightExtension.mk _ α).IsPointwiseRightKanExtension)
    (s : Multifork (S.index R)) {Y Y' : C} (f : G.obj Y ⟶ X)
    (f' : G.obj Y' ⟶ X) {W : C} (a : W ⟶ Y) (b : W ⟶ Y')
    (w : G.map a ≫ f = G.map b ≫ f') :
    liftAux G J K hF hzero R α hR s f ≫ F.map a.op =
      liftAux G J K hF hzero R α hR s f' ≫ F.map b.op := by
  let T : J.Cover W :=
    ⟨Sieve.almostPullback G K (S.1.pullback (G.map a ≫ f)),
      G.almost_cover_lift J K (K.pullback_stable (G.map a ≫ f) S.2)⟩
  apply hF.hom_ext T
  rintro ⟨V, g, hg⟩
  by_cases he : K.IsSheafTheoreticallyEmpty (G.obj V)
  · exact (hzero he).eq_of_tgt _ _
  · have hS0 := ((Sieve.almostPullback_apply G K (S.1.pullback (G.map a ≫ f)) _).mp hg).resolve_left he
    change (S.1.pullback (G.map a ≫ f)) (G.map g) at hS0
    have hi : S.1 (G.map (g ≫ a) ≫ f) := by
      simpa only [Functor.map_comp, Category.assoc, Sieve.pullback_apply] using hS0
    let i : S.Arrow := ⟨_, G.map (g ≫ a) ≫ f, hi⟩
    have eq₁ := liftAux_map G J K hF hzero R α hR s f (g ≫ a) i (𝟙 _) (by
      simp [i])
    have hi' : S.1 (G.map (g ≫ b) ≫ f') := by
      simpa only [Functor.map_comp, Category.assoc, ← w] using hi
    let i' : S.Arrow := ⟨_, G.map (g ≫ b) ≫ f', hi'⟩
    have eq₂ := liftAux_map G J K hF hzero R α hR s f' (g ≫ b) i' (𝟙 _) (by
      simp [i'])
    dsimp at eq₁ eq₂
    simp only [Functor.map_comp] at eq₁ eq₂
    simp only [Category.assoc, eq₁, eq₂]
    let r : S.Relation :=
      { fst := i
        snd := i'
        r.Z := G.obj V
        r.g₁ := 𝟙 _
        r.g₂ := 𝟙 _
        r.w := by
          dsimp [i, i']
          simpa only [Category.id_comp, Functor.map_comp, Category.assoc] using
            congrArg (fun q => G.map g ≫ q) w }
    have hs := congrArg (fun q => q ≫ α.app (op V)) (s.condition r)
    change (s.ι i ≫ R.map (𝟙 _)) ≫ α.app (op V) =
      (s.ι i' ≫ R.map (𝟙 _)) ≫ α.app (op V) at hs
    rw [R.map_id]
    simpa [Category.assoc] using hs

set_option backward.defeqAttrib.useBackward true in
def lift {X : D} {S : K.Cover X}
    (hF : Presheaf.IsSheaf J F)
    (hzero : ∀ {Y : C}, K.IsSheafTheoreticallyEmpty (G.obj Y) →
      IsZero (F.obj (op Y)))
    (R : Dᵒᵖ ⥤ A) (α : G.op ⋙ R ⟶ F)
    (hR : (Functor.RightExtension.mk _ α).IsPointwiseRightKanExtension)
    (s : Multifork (S.index R)) : s.pt ⟶ R.obj (op X) :=
  (hR (op X)).lift (Cone.mk _
    { app := fun j ↦ liftAux G J K hF hzero R α hR s j.hom.unop
      naturality := fun j j' φ ↦ by
        simpa using liftAux_map' G J K hF hzero R α hR s j'.hom.unop j.hom.unop
          (𝟙 _) φ.right.unop
          (Quiver.Hom.op_inj (by simpa using (StructuredArrow.w φ).symm)) })

lemma fac' {X : D} {S : K.Cover X}
    (hF : Presheaf.IsSheaf J F)
    (hzero : ∀ {Y : C}, K.IsSheafTheoreticallyEmpty (G.obj Y) →
      IsZero (F.obj (op Y)))
    (R : Dᵒᵖ ⥤ A) (α : G.op ⋙ R ⟶ F)
    (hR : (Functor.RightExtension.mk _ α).IsPointwiseRightKanExtension)
    (s : Multifork (S.index R)) (j : StructuredArrow (op X) G.op) :
    lift G J K hF hzero R α hR s ≫ R.map j.hom ≫ α.app j.right =
      liftAux G J K hF hzero R α hR s j.hom.unop := by
  apply IsLimit.fac

set_option backward.defeqAttrib.useBackward true in
@[reassoc (attr := simp)]
lemma fac {X : D} {S : K.Cover X}
    (hF : Presheaf.IsSheaf J F)
    (hzero : ∀ {Y : C}, K.IsSheafTheoreticallyEmpty (G.obj Y) →
      IsZero (F.obj (op Y)))
    (R : Dᵒᵖ ⥤ A) (α : G.op ⋙ R ⟶ F)
    (hR : (Functor.RightExtension.mk _ α).IsPointwiseRightKanExtension)
    (s : Multifork (S.index R)) (i : S.Arrow) :
    lift G J K hF hzero R α hR s ≫ R.map i.f.op = s.ι i := by
  apply (hR (op i.Y)).hom_ext
  intro j
  have eq := fac' G J K hF hzero R α hR s
    (StructuredArrow.mk (i.f.op ≫ j.hom))
  dsimp at eq ⊢
  simp only [Functor.map_comp, Category.assoc] at eq
  rw [Category.assoc, eq]
  simpa using liftAux_map G J K hF hzero R α hR s
    (j.hom.unop ≫ i.f) (𝟙 _) i j.hom.unop (by simp)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma hom_ext {X : D} {S : K.Cover X} {W : A}
    (hF : Presheaf.IsSheaf J F)
    (hzero : ∀ {Y : C}, K.IsSheafTheoreticallyEmpty (G.obj Y) →
      IsZero (F.obj (op Y)))
    (R : Dᵒᵖ ⥤ A) (α : G.op ⋙ R ⟶ F)
    (hR : (Functor.RightExtension.mk _ α).IsPointwiseRightKanExtension)
    {f g : W ⟶ R.obj (op X)}
    (h : ∀ (i : S.Arrow), f ≫ R.map i.f.op = g ≫ R.map i.f.op) : f = g := by
  apply (hR (op X)).hom_ext
  intro j
  apply hF.hom_ext ⟨_, G.almost_cover_lift J K
    (K.pullback_stable j.hom.unop S.2)⟩
  intro ⟨W, i, hi⟩
  by_cases he : K.IsSheafTheoreticallyEmpty (G.obj W)
  · exact (hzero he).eq_of_tgt _ _
  · have hi' := ((Sieve.almostPullback_apply G K
      (S.1.pullback j.hom.unop) _).mp hi).resolve_left he
    change S.1 (G.map i ≫ j.hom.unop) at hi'
    have eq := h (GrothendieckTopology.Cover.Arrow.mk _
      (G.map i ≫ j.hom.unop) hi')
    dsimp at eq ⊢
    simp only [Category.assoc, ← NatTrans.naturality, Functor.comp_map,
      ← Functor.map_comp_assoc, Functor.op_map, Quiver.Hom.unop_op]
    rw [reassoc_of% eq]

def isLimitMultifork {X : D} (S : K.Cover X)
    (hF : Presheaf.IsSheaf J F)
    (hzero : ∀ {Y : C}, K.IsSheafTheoreticallyEmpty (G.obj Y) →
      IsZero (F.obj (op Y)))
    (R : Dᵒᵖ ⥤ A) (α : G.op ⋙ R ⟶ F)
    (hR : (Functor.RightExtension.mk _ α).IsPointwiseRightKanExtension) :
    IsLimit (S.multifork R) :=
  Multifork.IsLimit.mk _ (lift G J K hF hzero R α hR)
    (fac G J K hF hzero R α hR)
    (fun s _ hm ↦ hom_ext G J K hF hzero R α hR
      (fun i ↦ (hm i).trans (fac G J K hF hzero R α hR s i).symm))

theorem ran_isSheaf_of_isAlmostCocontinuous_of_zero
    (hF : Presheaf.IsSheaf J F)
    (hzero : ∀ {Y : C}, K.IsSheafTheoreticallyEmpty (G.obj Y) →
      IsZero (F.obj (op Y))) :
    Presheaf.IsSheaf K (G.op.pointwiseRightKanExtension F) := by
  rw [Presheaf.isSheaf_iff_multifork]
  intro X S
  exact ⟨isLimitMultifork G J K S hF hzero
    (G.op.pointwiseRightKanExtension F)
    (G.op.pointwiseRightKanExtensionCounit F)
    (G.op.pointwiseRightKanExtensionIsPointwiseRightKanExtension F)⟩

end AlmostRan
end CategoryTheory

namespace AlgebraicGeometry.Scheme.Etale

variable {X Z : Scheme.{u}}

/-- Direct image on small étale abelian sheaves is exact for a closed immersion. -/
theorem directImage_exact_of_isClosedImmersion (i : Z ⟶ X) [IsClosedImmersion i] :
    exactFunctor (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
      ((smallEtalePullback i).sheafPushforwardContinuous AddCommGrpCat.{u}
        X.smallEtaleTopology Z.smallEtaleTopology) := sorry

/-- Direct image along a closed immersion preserves injective abelian sheaves on the small
étale sites. -/
instance directImage_preservesInjectiveObjects (i : Z ⟶ X) [IsClosedImmersion i] :
    ((smallEtalePullback i).sheafPushforwardContinuous AddCommGrpCat.{u}
      X.smallEtaleTopology Z.smallEtaleTopology).PreservesInjectiveObjects := sorry

/-- The sheaf of sections on `X` supported on the image of a closed immersion. -/
noncomputable def sectionsWithSupportOn (i : Z ⟶ X) [IsClosedImmersion i] :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  kernel ((abelianAdjunction (closedImmersionComplement i).ι).unit)

/-- The canonical inclusion of sections with support into the ambient sheaf. -/
noncomputable def sectionsWithSupportOnι (i : Z ⟶ X) [IsClosedImmersion i] :
    sectionsWithSupportOn i ⟶ 𝟭 (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  kernel.ι ((abelianAdjunction (closedImmersionComplement i).ι).unit)

/-- The sheaf of sections with support on a closed subscheme, viewed on that subscheme. -/
noncomputable def sectionsWithSupport (i : Z ⟶ X) [IsClosedImmersion i] :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf Z.smallEtaleTopology AddCommGrpCat.{u} :=
  sectionsWithSupportOn i ⋙ abelianInverseImage i

/-- A section lies in the supported subsheaf exactly when it vanishes on the complementary open. -/
theorem mem_range_sectionsWithSupportOnι_iff (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : X.Etale)
    (σ : F.1.obj (op U)) :
    σ ∈ Set.range
        ((((sectionsWithSupportOnι i).app F).hom.app (op U)) :
          ((sectionsWithSupportOn i).obj F).1.obj (op U) → F.1.obj (op U)) ↔
      (let W : U.left.Opens := TopologicalSpace.Opens.comap U.hom.base.hom
          (closedImmersionComplement (S := X) i)
       F.1.map (MorphismProperty.Over.homMk W.ι :
         (Scheme.Etale.mk (W.ι ≫ U.hom) : X.Etale) ⟶ U).op σ = 0) := sorry

/-- The supported subsheaf is recovered from its realization on the closed subscheme. -/
instance sectionsWithSupportOn_unit_isIso (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso ((abelianAdjunction i).unit.app ((sectionsWithSupportOn i).obj F)) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- Continuity of restriction, proved directly for the open used in support descent. -/
private theorem supportedOpenRestriction_continuous {O : Scheme.{u}} (j : O ⟶ X)
    [IsOpenImmersion j] :
    Functor.IsContinuous (etaleRestriction j) O.smallEtaleTopology X.smallEtaleTopology := by
  apply Functor.isContinuous_of_coverPreserving (K := X.smallEtaleTopology)
  · constructor
    intro ℱ Z T x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h
    have hEtale : Etale (f₁.left ≫ Y₁.hom) := by
      have hcomp : Etale ((f₁.left ≫ Y₁.hom) ≫ j) := by
        rw [Category.assoc]
        have hf := MorphismProperty.Over.w f₁
        change f₁.left ≫ (Y₁.hom ≫ j) = W.hom at hf
        rw [hf]
        infer_instance
      exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale)
        (f₁.left ≫ Y₁.hom) j (show Etale j from inferInstance) hcomp
    let W' : O.Etale := MorphismProperty.Over.mk (⊤ : MorphismProperty Scheme)
      (f₁.left ≫ Y₁.hom) hEtale
    have hh := congrArg (fun q => q.left) h
    change f₁.left ≫ g₁.left = f₂.left ≫ g₂.left at hh
    let g₁' : W' ⟶ Y₁ := MorphismProperty.Over.homMk f₁.left
    let g₂' : W' ⟶ Y₂ := MorphismProperty.Over.homMk f₂.left (by
      change f₂.left ≫ Y₂.hom = f₁.left ≫ Y₁.hom
      rw [← MorphismProperty.Over.w g₂, ← MorphismProperty.Over.w g₁]
      exact congrArg (fun q => q ≫ Z.hom) hh.symm)
    let e : (etaleRestriction j).obj W' ≅ W :=
      MorphismProperty.Over.isoMk (Iso.refl _) (by
        change W.hom = (f₁.left ≫ Y₁.hom) ≫ j
        rw [Category.assoc]
        exact (MorphismProperty.Over.w f₁).symm)
    have hf₁ : e.inv ≫ (etaleRestriction j).map g₁' = f₁ := by
      apply MorphismProperty.Over.Hom.ext
      rfl
    have hf₂ : e.inv ≫ (etaleRestriction j).map g₂' = f₂ := by
      apply MorphismProperty.Over.Hom.ext
      rfl
    have hx' := hx g₁' g₂' hg₁ hg₂ (by
      apply MorphismProperty.Over.Hom.ext
      exact hh)
    rw [← hf₁, ← hf₂]
    simp only [op_comp, Functor.map_comp, types_comp_apply]
    exact congrArg (fun q => ℱ.obj.map e.inv.op q) hx'
  · constructor
    intro Y R hR
    obtain ⟨𝒰, hOver, hEtale, hle⟩ := (mem_smallGrothendieckTopology Y R).mp hR
    let V (i : 𝒰.I₀) : O.Etale := (𝒰.X i).asOverProp O (hEtale i)
    let g (i : 𝒰.I₀) : V i ⟶ Y := (𝒰.f i).asOverProp O
    have hcover : Sieve.ofArrows (fun i ↦ (etaleRestriction j).obj (V i))
        (fun i ↦ (etaleRestriction j).map (g i)) ∈ X.smallEtaleTopology _ := by
      rw [ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
      intro y
      obtain ⟨i, z, hz⟩ := 𝒰.exists_eq y
      exact Set.mem_iUnion.mpr ⟨i, z, hz⟩
    apply X.smallEtaleTopology.superset_covering _ hcover
    apply Sieve.giGenerate.gc.le_iff_le.mpr
    intro W f hf
    obtain ⟨i⟩ := hf
    exact Sieve.image_mem_functorPushforward _ _ (hle _ _ ⟨i⟩)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The support-kernel inclusion vanishes after restriction to the open complement. -/
theorem sectionsWithSupportOnι_complement_counit (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : X.Etale) :
    ((sectionsWithSupportOnι i).app F).hom.app (op V) ≫
      F.1.map ((etaleOpenImmersionSiteAdj (closedImmersionComplement i).ι).counit.app V).op = 0 := by
  let j := (closedImmersionComplement i).ι
  letI : Functor.IsContinuous (etaleRestriction j)
      (closedImmersionComplement i).toScheme.smallEtaleTopology X.smallEtaleTopology :=
    supportedOpenRestriction_continuous j
  let adj₁ := abelianAdjunctionDirectImage j
  let adj₂ := (show (etaleRestriction j).sheafPushforwardContinuous AddCommGrpCat.{u}
      (closedImmersionComplement i).toScheme.smallEtaleTopology X.smallEtaleTopology ⊣
      (smallEtalePullback j).sheafPushforwardContinuous AddCommGrpCat.{u}
        X.smallEtaleTopology (closedImmersionComplement i).toScheme.smallEtaleTopology from (etaleOpenImmersionSiteAdj j).sheafPushforwardContinuous
    (closedImmersionComplement i).toScheme.smallEtaleTopology X.smallEtaleTopology)
  have h : (sectionsWithSupportOnι i).app F ≫ (abelianAdjunction j).unit.app F = 0 := by
    exact congrArg (fun τ => τ.app F)
      (kernel.condition ((abelianAdjunction j).unit))
  have h₁ : (sectionsWithSupportOnι i).app F ≫ adj₁.unit.app F = 0 := by
    change (sectionsWithSupportOnι i).app F ≫
      ((abelianAdjunction j).unit.app F ≫ (abelianDirectImageIso j).hom.app _) = 0
    rw [← Category.assoc, h, zero_comp]
  have hu : (sectionsWithSupportOnι i).app F ≫ adj₂.unit.app F = 0 := by
    rw [← Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ F, ← Category.assoc, h₁, zero_comp]
  exact congrArg (fun α => α.hom.app (op V)) hu

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A supported section restricts to zero on an étale object mapping into the complement. -/
theorem sectionsWithSupportOn_map_eq_zero_of_factors (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U V : X.Etale}
    (a : U ⟶ V) (g : U.left ⟶ (closedImmersionComplement i).toScheme)
    (hg : g ≫ (closedImmersionComplement i).ι = U.hom) :
    ((sectionsWithSupportOn i).obj F).1.map a.op = 0 := by
  let j := (closedImmersionComplement i).ι
  let c := (etaleOpenImmersionSiteAdj j).counit.app V
  let t : U ⟶ (smallEtalePullback j ⋙ etaleRestriction j).obj V :=
    MorphismProperty.Over.homMk
      (pullback.lift a.left g (a.w.trans hg.symm)) (by
        change (pullback.lift a.left g _ ≫ pullback.snd V.hom j) ≫ j = U.hom
        rw [pullback.lift_snd]
        exact hg)
  have ht : t ≫ c = a := by
    apply MorphismProperty.Over.Hom.ext
    change pullback.lift a.left g _ ≫ pullback.fst V.hom j = a.left
    exact pullback.lift_fst _ _ _
  have h₀ := sectionsWithSupportOnι_complement_counit i F V
  change (((sectionsWithSupportOnι i).app F).hom.app (op V)) ≫ F.1.map c.op = 0 at h₀
  letI : Mono ((sectionsWithSupportOnι i).app F) := by
    dsimp [sectionsWithSupportOnι]
    infer_instance
  letI : Mono (((sectionsWithSupportOnι i).app F).hom) :=
    inferInstanceAs (Mono ((sheafToPresheaf _ _).map ((sectionsWithSupportOnι i).app F)))
  apply (cancel_mono (((sectionsWithSupportOnι i).app F).hom.app (op U))).1
  rw [zero_comp, (((sectionsWithSupportOnι i).app F).hom.naturality a.op)]
  change (((sectionsWithSupportOnι i).app F).hom.app (op V)) ≫ F.1.map a.op = 0
  rw [← ht, op_comp, Functor.map_comp, ← Category.assoc, h₀, zero_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Ambient restrictions of supported sections depend only on the closed-fibre morphism. -/
theorem sectionsWithSupportOn_map_eq_of_basechange (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U V : X.Etale}
    (f g : U ⟶ V) (hfg : (smallEtalePullback i).map f = (smallEtalePullback i).map g) :
    ((sectionsWithSupportOn i).obj F).1.map f.op =
      ((sectionsWithSupportOn i).obj F).1.map g.op := by
  let H := ((sectionsWithSupportOn i).obj F)
  let d : U.left ⟶ pullback V.hom V.hom :=
    pullback.lift f.left g.left (f.w.trans g.w.symm)
  let δ := pullback.diagonal V.hom
  haveI : IsOpenImmersion δ := inferInstance
  let E := pullback d δ
  let e : E ⟶ U.left := pullback.fst d δ
  haveI : IsOpenImmersion e := inferInstance
  let T : X.Etale := Scheme.Etale.mk (e ≫ U.hom)
  let er : T ⟶ U := MorphismProperty.Over.homMk e
  have hef : e ≫ f.left = pullback.snd d δ := by
    simpa [d, δ, Category.assoc] using
      congrArg (fun k => k ≫ pullback.fst V.hom V.hom) (pullback.condition (f := d) (g := δ))
  have heg : e ≫ g.left = pullback.snd d δ := by
    simpa [d, δ, Category.assoc] using
      congrArg (fun k => k ≫ pullback.snd V.hom V.hom) (pullback.condition (f := d) (g := δ))
  have hefg : er ≫ f = er ≫ g := by
    apply MorphismProperty.Over.Hom.ext
    exact hef.trans heg.symm
  have hfg' : pullback.fst U.hom i ≫ f.left = pullback.fst U.hom i ≫ g.left := by
    have h := congrArg (fun k => k.left ≫ pullback.fst V.hom i) hfg
    simpa only [MorphismProperty.Over.pullback_map_left, pullback.lift_fst] using h
  let c : pullback U.hom i ⟶ E :=
    pullback.lift (pullback.fst U.hom i) (pullback.fst U.hom i ≫ f.left) (by
      apply pullback.hom_ext <;> simp [d, δ, Category.assoc, hfg'])
  have hc : c ≫ e = pullback.fst U.hom i := pullback.lift_fst _ _ _
  let O := closedImmersionComplement i
  let W : U.left.Opens := U.hom ⁻¹ᵁ O
  let C : X.Etale := Scheme.Etale.mk (W.ι ≫ U.hom)
  let cr : C ⟶ U := MorphismProperty.Over.homMk W.ι
  let coverObj : Bool → X.Etale | true => T | false => C
  let coverMap : ∀ b, coverObj b ⟶ U | true => er | false => cr
  have hcov : Sieve.ofArrows _ coverMap ∈ X.smallEtaleTopology U := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    intro x
    by_cases hx : U.hom x ∈ Set.range i
    · obtain ⟨z, hz⟩ := hx
      obtain ⟨v, hv, _⟩ := Scheme.Pullback.exists_preimage_pullback x z hz.symm
      refine Set.mem_iUnion.mpr ⟨true, c v, ?_⟩
      change e (c v) = x
      exact (congrArg (fun k : pullback U.hom i ⟶ U.left => k v) hc).trans hv
    · exact Set.mem_iUnion.mpr ⟨false, ⟨x, hx⟩, rfl⟩
  have hzero : H.1.map cr.op = 0 :=
    sectionsWithSupportOn_map_eq_zero_of_factors i F cr (U.hom ∣_ O) (morphismRestrict_ι U.hom O)
  apply H.property.hom_ext_ofArrows coverMap hcov
  intro b
  cases b with
  | false =>
    change H.1.map f.op ≫ H.1.map cr.op = H.1.map g.op ≫ H.1.map cr.op
    rw [hzero, comp_zero, comp_zero]
  | true =>
    change H.1.map f.op ≫ H.1.map er.op = H.1.map g.op ≫ H.1.map er.op
    simp only [← Functor.map_comp, ← op_comp, hefg]


/-! On a morphism of closed fibres, supported sections restrict by gluing all ambient
étale lifts with zero on the complement. The affine-indexed right Kan extension records
these compatible sections as a presheaf. Its sheaf condition is needed before using it
to construct an inverse to the supported unit. -/

/-- All ambient lifts of a morphism of closed fibres. No extension is chosen. -/
structure SupportedRestrictionLift (i : Z ⟶ X) (U V : X.Etale)
    (q : (smallEtalePullback i).obj U ⟶ (smallEtalePullback i).obj V) where
  obj : X.Etale
  left : obj ⟶ U
  right : obj ⟶ V
  fac : (smallEtalePullback i).map left ≫ q = (smallEtalePullback i).map right

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The lifted étale neighbourhoods, together with the open complement. -/
def supportedRestrictionCoverObj (i : Z ⟶ X) [IsClosedImmersion i]
    {U V : X.Etale}
    (q : (smallEtalePullback i).obj U ⟶ (smallEtalePullback i).obj V) :
    SupportedRestrictionLift i U V q ⊕ Unit → X.Etale
  | .inl l => l.obj
  | .inr _ =>
    let W : U.left.Opens := TopologicalSpace.Opens.comap U.hom.base.hom
      (closedImmersionComplement (S := X) i)
    Scheme.Etale.mk (W.ι ≫ U.hom)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The arrows of the descent cover. -/
def supportedRestrictionCoverMap (i : Z ⟶ X) [IsClosedImmersion i]
    {U V : X.Etale}
    (q : (smallEtalePullback i).obj U ⟶ (smallEtalePullback i).obj V) :
    ∀ k, supportedRestrictionCoverObj i q k ⟶ U
  | .inl l => l.left
  | .inr _ =>
    let W : U.left.Opens := TopologicalSpace.Opens.comap U.hom.base.hom
      (closedImmersionComplement (S := X) i)
    MorphismProperty.Over.homMk W.ι

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Étale lifts cover the closed fibre, and the added open covers its complement. -/
theorem supportedRestrictionCover_covers (i : Z ⟶ X) [IsClosedImmersion i]
    {U V : X.Etale}
    (q : (smallEtalePullback i).obj U ⟶ (smallEtalePullback i).obj V) :
    Sieve.ofArrows _ (supportedRestrictionCoverMap i q) ∈ X.smallEtaleTopology U := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
  intro x
  by_cases hx : U.hom x ∈ Set.range i
  · obtain ⟨z, hz⟩ := hx
    obtain ⟨v, hv, _⟩ := Scheme.Pullback.exists_preimage_pullback x z hz.symm
    obtain ⟨W, a, b, e, ha, hb⟩ :=
      AlgebraicGeometry.Etale.exists_extension_of_closedImmersion i U V q
    let l : SupportedRestrictionLift i U V q :=
      ⟨W, a, b, by rw [← ha, hb]; simp⟩
    have he : e.inv ≫ (smallEtalePullback i).map a = 𝟙 _ := by
      rw [← ha]
      exact e.inv_hom_id
    have hev : ((smallEtalePullback i).map a).left (e.inv.left v) = v := by
      exact congrArg (fun f => f v) (congrArg (fun f => f.left) he)
    refine Set.mem_iUnion.mpr ⟨Sum.inl l, pullback.fst W.hom i (e.inv.left v), ?_⟩
    change a.left (pullback.fst W.hom i (e.inv.left v)) = x
    have hfst : ((smallEtalePullback i).map a).left ≫ pullback.fst U.hom i =
        pullback.fst W.hom i ≫ a.left := pullback.lift_fst _ _ _
    have hpoint := congrArg (fun f : pullback W.hom i ⟶ U.left => f (e.inv.left v)) hfst
    change pullback.fst U.hom i (((smallEtalePullback i).map a).left (e.inv.left v)) =
      a.left (pullback.fst W.hom i (e.inv.left v)) at hpoint
    exact hpoint.symm.trans ((congrArg (fun v => pullback.fst U.hom i v) hev).trans hv)
  · refine Set.mem_iUnion.mpr ⟨Sum.inr (), ⟨x, hx⟩, ?_⟩
    rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On a lifted neighbourhood use ordinary restriction; on the complement use zero. -/
def supportedRestrictionFamily (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U V : X.Etale}
    (q : (smallEtalePullback i).obj U ⟶ (smallEtalePullback i).obj V) :
    ∀ k, ((sectionsWithSupportOn i).obj F).1.obj (op V) ⟶
      ((sectionsWithSupportOn i).obj F).1.obj (op (supportedRestrictionCoverObj i q k))
  | .inl l => ((sectionsWithSupportOn i).obj F).1.map l.right.op
  | .inr _ => 0

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The restrictions agree on overlaps, since their closed-fibre maps agree and
supported sections vanish on the complementary open. -/
theorem supportedRestrictionFamily_compatible (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U V : X.Etale}
    (q : (smallEtalePullback i).obj U ⟶ (smallEtalePullback i).obj V)
    {W : X.Etale} {k l : SupportedRestrictionLift i U V q ⊕ Unit}
    (a : W ⟶ supportedRestrictionCoverObj i q k)
    (b : W ⟶ supportedRestrictionCoverObj i q l)
    (h : a ≫ supportedRestrictionCoverMap i q k =
      b ≫ supportedRestrictionCoverMap i q l) :
    supportedRestrictionFamily i F q k ≫ ((sectionsWithSupportOn i).obj F).1.map a.op =
      supportedRestrictionFamily i F q l ≫ ((sectionsWithSupportOn i).obj F).1.map b.op := by
  let H := ((sectionsWithSupportOn i).obj F).1
  cases k with
  | inl k =>
    cases l with
    | inl l =>
      change H.map k.right.op ≫ H.map a.op = H.map l.right.op ≫ H.map b.op
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
      apply sectionsWithSupportOn_map_eq_of_basechange i F
      change (smallEtalePullback i).map (a ≫ k.right) =
        (smallEtalePullback i).map (b ≫ l.right)
      calc
        _ = (smallEtalePullback i).map (a ≫ k.left) ≫ q := by
          simp only [Functor.map_comp, Category.assoc, k.fac]
        _ = (smallEtalePullback i).map (b ≫ l.left) ≫ q :=
          congrArg (fun f => (smallEtalePullback i).map f ≫ q) h
        _ = _ := by simp only [Functor.map_comp, Category.assoc, l.fac]
    | inr l =>
      change H.map k.right.op ≫ H.map a.op = 0 ≫ H.map b.op
      rw [zero_comp, ← Functor.map_comp, ← op_comp]
      apply sectionsWithSupportOn_map_eq_zero_of_factors i F (a ≫ k.right)
        (b.left ≫ U.hom ∣_ (closedImmersionComplement i))
      rw [Category.assoc, morphismRestrict_ι]
      exact b.w
  | inr k =>
    cases l with
    | inl l =>
      change 0 ≫ H.map a.op = H.map l.right.op ≫ H.map b.op
      rw [zero_comp, ← Functor.map_comp, ← op_comp]
      symm
      apply sectionsWithSupportOn_map_eq_zero_of_factors i F (b ≫ l.right)
        (a.left ≫ U.hom ∣_ (closedImmersionComplement i))
      rw [Category.assoc, morphismRestrict_ι]
      exact a.w
    | inr l =>
      change 0 ≫ H.map a.op = 0 ≫ H.map b.op
      rw [zero_comp, zero_comp]

/-- Restriction along a closed-fibre morphism, by the sheaf gluing operation on
all its ambient lifts and zero on the complement. -/
def supportedRestriction (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U V : X.Etale}
    (q : (smallEtalePullback i).obj U ⟶ (smallEtalePullback i).obj V) :
    ((sectionsWithSupportOn i).obj F).1.obj (op V) ⟶
      ((sectionsWithSupportOn i).obj F).1.obj (op U) :=
  ((sectionsWithSupportOn i).obj F).property.amalgamateOfArrows
    (supportedRestrictionCoverMap i q) (supportedRestrictionCover_covers i q)
    (supportedRestrictionFamily i F q)
    (fun {_ _ _} a b h => supportedRestrictionFamily_compatible i F q a b h)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The local formula determining the glued restriction. -/
@[reassoc]
theorem supportedRestriction_map (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U V : X.Etale}
    (q : (smallEtalePullback i).obj U ⟶ (smallEtalePullback i).obj V)
    (k : SupportedRestrictionLift i U V q ⊕ Unit) :
    supportedRestriction i F q ≫
        ((sectionsWithSupportOn i).obj F).1.map (supportedRestrictionCoverMap i q k).op =
      supportedRestrictionFamily i F q k :=
  ((sectionsWithSupportOn i).obj F).property.amalgamateOfArrows_map
    (supportedRestrictionCoverMap i q) (supportedRestrictionCover_covers i q)
    (supportedRestrictionFamily i F q)
    (fun {_ _ _} a b h => supportedRestrictionFamily_compatible i F q a b h) k

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility with an ambient restriction in the source. -/
theorem supportedRestriction_comp_source (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U U' V : X.Etale}
    (a : U' ⟶ U)
    (q : (smallEtalePullback i).obj U ⟶ (smallEtalePullback i).obj V) :
    supportedRestriction i F q ≫ ((sectionsWithSupportOn i).obj F).1.map a.op =
      supportedRestriction i F ((smallEtalePullback i).map a ≫ q) := by
  let H := (sectionsWithSupportOn i).obj F
  apply H.property.hom_ext_ofArrows
    (supportedRestrictionCoverMap i ((smallEtalePullback i).map a ≫ q))
    (supportedRestrictionCover_covers i ((smallEtalePullback i).map a ≫ q))
  intro k
  cases k with
  | inl l =>
    let l' : SupportedRestrictionLift i U V q :=
      ⟨l.obj, l.left ≫ a, l.right, by simpa only [Functor.map_comp, Category.assoc] using l.fac⟩
    change (supportedRestriction i F q ≫ H.1.map a.op) ≫ H.1.map l.left.op = _
    rw [Category.assoc, ← Functor.map_comp, ← op_comp]
    exact (supportedRestriction_map i F q (Sum.inl l')).trans
      (supportedRestriction_map i F ((smallEtalePullback i).map a ≫ q) (Sum.inl l)).symm
  | inr k =>
    have hzero := sectionsWithSupportOn_map_eq_zero_of_factors i F
      (supportedRestrictionCoverMap i ((smallEtalePullback i).map a ≫ q) (Sum.inr k))
      (U'.hom ∣_ (closedImmersionComplement i)) (morphismRestrict_ι U'.hom _)
    change H.1.map
      (supportedRestrictionCoverMap i ((smallEtalePullback i).map a ≫ q) (Sum.inr k)).op = 0 at hzero
    simp only [hzero, comp_zero]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The closed-fibre identity induces the identity on supported sections. -/
theorem supportedRestriction_id (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : X.Etale) :
    supportedRestriction i F (𝟙 ((smallEtalePullback i).obj U)) = 𝟙 _ := by
  let H := (sectionsWithSupportOn i).obj F
  apply H.property.hom_ext_ofArrows (supportedRestrictionCoverMap i (𝟙 _))
    (supportedRestrictionCover_covers i (𝟙 _))
  intro k
  cases k with
  | inl l =>
    rw [supportedRestriction_map]
    change H.1.map l.right.op = 𝟙 _ ≫ H.1.map l.left.op
    rw [Category.id_comp]
    apply sectionsWithSupportOn_map_eq_of_basechange i F
    simpa using l.fac.symm
  | inr k =>
    rw [supportedRestriction_map]
    have hz := sectionsWithSupportOn_map_eq_zero_of_factors i F
      (supportedRestrictionCoverMap i (𝟙 ((smallEtalePullback i).obj U)) (Sum.inr k))
      (U.hom ∣_ (closedImmersionComplement i)) (morphismRestrict_ι U.hom _)
    change 0 = 𝟙 _ ≫ H.1.map
      (supportedRestrictionCoverMap i (𝟙 ((smallEtalePullback i).obj U)) (Sum.inr k)).op
    rw [Category.id_comp]
    exact hz.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility with an ambient restriction in the target. -/
theorem supportedRestriction_comp_target (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U V V' : X.Etale}
    (q : (smallEtalePullback i).obj U ⟶ (smallEtalePullback i).obj V) (b : V ⟶ V') :
    ((sectionsWithSupportOn i).obj F).1.map b.op ≫ supportedRestriction i F q =
      supportedRestriction i F (q ≫ (smallEtalePullback i).map b) := by
  let H := (sectionsWithSupportOn i).obj F
  apply H.property.hom_ext_ofArrows (supportedRestrictionCoverMap i q)
    (supportedRestrictionCover_covers i q)
  intro k
  cases k with
  | inl l =>
    let l' : SupportedRestrictionLift i U V' (q ≫ (smallEtalePullback i).map b) :=
      ⟨l.obj, l.left, l.right ≫ b, by rw [← Category.assoc, l.fac, Functor.map_comp]⟩
    have he : supportedRestriction i F q ≫ H.1.map l.left.op = H.1.map l.right.op :=
      supportedRestriction_map i F q (Sum.inl l)
    have he' : supportedRestriction i F (q ≫ (smallEtalePullback i).map b) ≫
        H.1.map l.left.op = H.1.map (l.right ≫ b).op :=
      supportedRestriction_map i F (q ≫ (smallEtalePullback i).map b) (Sum.inl l')
    change (H.1.map b.op ≫ supportedRestriction i F q) ≫ H.1.map l.left.op =
      supportedRestriction i F (q ≫ (smallEtalePullback i).map b) ≫ H.1.map l.left.op
    rw [Category.assoc, he, he', op_comp, Functor.map_comp]
  | inr k =>
    have hzero := sectionsWithSupportOn_map_eq_zero_of_factors i F
      (supportedRestrictionCoverMap i q (Sum.inr k))
      (U.hom ∣_ (closedImmersionComplement i)) (morphismRestrict_ι U.hom _)
    rw [hzero, comp_zero, comp_zero]

/-- The affine-indexed limit used for descent is a genuine small limit of abelian groups. -/
instance supportedDescent_hasLimitsOfShape (i : Z ⟶ X) (V : Z.Etaleᵒᵖ) :
    HasLimitsOfShape
      (StructuredArrow V (AffineEtale.Spec X ⋙ smallEtalePullback i).op)
      AddCommGrpCat.{u} :=
  hasLimitsOfShape_of_essentiallySmall.{u} _ _

/-- Compatible families of supported sections over all affine étale lifts to `X`.
This is the explicit limit construction of right Kan extension. -/
def supportedDescentPresheaf (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Z.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (AffineEtale.Spec X ⋙ smallEtalePullback i).op.pointwiseRightKanExtension
    ((AffineEtale.Spec X).op ⋙ ((sectionsWithSupportOn i).obj F).1)

private theorem supportedDescent_pullback_isEmpty (i : Z ⟶ X) [IsClosedImmersion i]
    {U : X.Etale}
    (hU : Z.smallEtaleTopology.IsSheafTheoreticallyEmpty
      ((smallEtalePullback i).obj U)) :
    IsEmpty ((smallEtalePullback i).obj U).left := by
  let Y : Fin 0 → Z.Etale := fun _ ↦ (smallEtalePullback i).obj U
  let f : (j : Fin 0) → Y j ⟶ (smallEtalePullback i).obj U :=
    fun j ↦ Fin.elim0 j
  have hc : Sieve.ofArrows _ f ∈ Z.smallEtaleTopology
      ((smallEtalePullback i).obj U) := by
    change Sieve.generate (Presieve.ofArrows Y f) ∈ Z.smallEtaleTopology _
    rw [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot]
    exact hU
  have hu := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mp hc
  refine ⟨?_⟩
  intro x
  have hx : x ∈ ⋃ j : Fin 0, Set.range (f j).left := by
    rw [hu]
    exact Set.mem_univ x
  rcases Set.mem_iUnion.mp hx with ⟨j, _⟩
  exact Fin.elim0 j

private theorem supportedDescent_hzero (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (A : X.AffineEtale)
    (hA : Z.smallEtaleTopology.IsSheafTheoreticallyEmpty
      ((smallEtalePullback i).obj ((AffineEtale.Spec X).obj A))) :
    IsZero (((sectionsWithSupportOn i).obj F).1.obj
      (op ((AffineEtale.Spec X).obj A))) := by
  let V : X.Etale := (AffineEtale.Spec X).obj A
  have hV : IsEmpty ((smallEtalePullback i).obj V).left :=
    supportedDescent_pullback_isEmpty i hA
  let O := closedImmersionComplement i
  have hrange : Set.range (V.hom : V.left → X) ⊆ Set.range O.ι := by
    rintro x ⟨a, rfl⟩
    change V.hom a ∈ Set.range (closedImmersionComplement i).ι
    rw [Scheme.Opens.range_ι]
    by_contra hx
    have hx' : V.hom a ∈ Set.range (CategoryTheory.ConcreteCategory.hom i.base) := by
      change V.hom a ∉ (Set.range (CategoryTheory.ConcreteCategory.hom i.base))ᶜ at hx
      exact not_not.mp hx
    obtain ⟨z, hz⟩ := hx'
    letI : IsEmpty ((smallEtalePullback i).obj V).left := hV
    obtain ⟨v, hv, _⟩ := Pullback.exists_preimage_pullback a z hz.symm
    exact isEmptyElim (show ((smallEtalePullback i).obj V).left from v)
  let g : V.left ⟶ O.toScheme := IsOpenImmersion.lift O.ι V.hom hrange
  have hg : g ≫ O.ι = V.hom := IsOpenImmersion.lift_fac _ _ _
  have hz := sectionsWithSupportOn_map_eq_zero_of_factors i F (𝟙 V) g hg
  change (((sectionsWithSupportOn i).obj F).1.map (𝟙 V).op) = 0 at hz
  apply (Limits.IsZero.iff_id_eq_zero _).2
  simpa [V] using hz

private theorem supportedDescent_isAlmostCocontinuous (i : Z ⟶ X)
    [IsClosedImmersion i] :
    Functor.IsAlmostCocontinuous
      (AffineEtale.Spec X ⋙ smallEtalePullback i)
      (AffineEtale.topology X) Z.smallEtaleTopology := by
  letI : Functor.IsAlmostCocontinuous (smallEtalePullback i)
      X.smallEtaleTopology Z.smallEtaleTopology :=
    smallEtalePullback_isAlmostCocontinuous i
      (fun V ↦ SmallToBig.hasPropertyC_of_isIntegralHom_isClosedEmbedding
        (pullback.snd i V.hom) (IsClosedImmersion.isClosedEmbedding _))
      (fun V ↦ (IsClosedImmersion.isClosedEmbedding
        (pullback.snd i V.hom)).isClosedMap)
  letI : Functor.IsCocontinuous (AffineEtale.Spec X)
      (AffineEtale.topology X) X.smallEtaleTopology := inferInstance
  constructor
  intro U T hT
  have hT' := Functor.almost_cover_lift (smallEtalePullback i)
    X.smallEtaleTopology Z.smallEtaleTopology hT
  apply (AffineEtale.topology X).superset_covering ?_
    ((AffineEtale.Spec X).cover_lift (AffineEtale.topology X)
      X.smallEtaleTopology hT')
  intro V f hf
  change Sieve.almostPullback (smallEtalePullback i) Z.smallEtaleTopology T
      ((AffineEtale.Spec X).map f) at hf
  rw [Sieve.almostPullback_apply] at hf
  rw [Sieve.almostPullback_apply]
  rcases hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr hf

/-- The compatible-family presheaf is a sheaf on the closed fibre.

The proof is intentionally isolated as a named proposition: it is the remaining
descent obligation for the 04FV extension and complement-zero construction. -/
theorem supportedDescentPresheaf_isSheaf (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Presheaf.IsSheaf Z.smallEtaleTopology (supportedDescentPresheaf i F) := by
  let G := AffineEtale.Spec X ⋙ smallEtalePullback i
  let H := (sectionsWithSupportOn i).obj F
  letI : G.IsAlmostCocontinuous (AffineEtale.topology X) Z.smallEtaleTopology :=
    supportedDescent_isAlmostCocontinuous i
  have hH : Presheaf.IsSheaf (AffineEtale.topology X)
      ((AffineEtale.Spec X).op ⋙ H.1) :=
    (AffineEtale.Spec X).op_comp_isSheaf_of_isSheaf
      (AffineEtale.topology X) X.smallEtaleTopology H.1 H.property
  change Presheaf.IsSheaf Z.smallEtaleTopology
    (G.op.pointwiseRightKanExtension ((AffineEtale.Spec X).op ⋙ H.1))
  apply CategoryTheory.AlmostRan.ran_isSheaf_of_isAlmostCocontinuous_of_zero
    (G := G) (J := AffineEtale.topology X) (K := Z.smallEtaleTopology) hH
  intro A hA
  exact supportedDescent_hzero i F A hA

/-- The descended supported sheaf, whose underlying presheaf is the specified right Kan limit. -/
def supportedDescentSheaf (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf Z.smallEtaleTopology AddCommGrpCat.{u} :=
  ⟨supportedDescentPresheaf i F, supportedDescentPresheaf_isSheaf i F⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Each supported section supplies the compatible family of its glued closed-fibre restrictions. -/
def supportedDescentCone (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : X.Etale) :
    Cone (StructuredArrow.proj (op ((smallEtalePullback i).obj U))
        (AffineEtale.Spec X ⋙ smallEtalePullback i).op ⋙
      ((AffineEtale.Spec X).op ⋙ ((sectionsWithSupportOn i).obj F).1)) where
  pt := ((sectionsWithSupportOn i).obj F).1.obj (op U)
  π := {
    app j := supportedRestriction i F j.hom.unop
    naturality j k a := by
      dsimp
      simp only [Category.id_comp]
      rw [supportedRestriction_comp_source]
      congr 1
      exact (congrArg Quiver.Hom.unop a.w).symm }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the compatible families of supported restrictions. -/
theorem supportedDescentPresheafLift_naturality (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {U V : X.Etaleᵒᵖ} (a : U ⟶ V) :
    ((sectionsWithSupportOn i).obj F).1.map a ≫
        limit.lift _ (supportedDescentCone i F V.unop) =
      limit.lift _ (supportedDescentCone i F U.unop) ≫
        (supportedDescentPresheaf i F).map ((smallEtalePullback i).op.map a) := by
  apply limit.hom_ext
  intro j
  simp only [supportedDescentPresheaf, Functor.pointwiseRightKanExtension_map,
    Category.assoc, limit.lift_π, supportedDescentCone]
  erw [limit.lift_π, limit.lift_π]
  exact supportedRestriction_comp_target i F j.hom.unop a.unop

/-- The compatible-family map is a map of presheaves. No sheaf condition for the
right Kan extension is required to construct it. -/
def supportedDescentPresheafLift (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((sectionsWithSupportOn i).obj F).1 ⟶
      (smallEtalePullback i).op ⋙ supportedDescentPresheaf i F where
  app U := limit.lift _ (supportedDescentCone i F U.unop)
  naturality _ _ a := supportedDescentPresheafLift_naturality i F a

/-- Each coordinate of the compatible family is the glued closed-fibre restriction. -/
@[reassoc]
theorem supportedDescentPresheafLift_π (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : X.Etale)
    (j : StructuredArrow (op ((smallEtalePullback i).obj U))
      (AffineEtale.Spec X ⋙ smallEtalePullback i).op) :
    (supportedDescentPresheafLift i F).app (op U) ≫
        limit.π (StructuredArrow.proj _ (AffineEtale.Spec X ⋙ smallEtalePullback i).op ⋙
          ((AffineEtale.Spec X).op ⋙ ((sectionsWithSupportOn i).obj F).1)) j =
      supportedRestriction i F j.hom.unop :=
  limit.lift_π (supportedDescentCone i F U) j

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Read the identity coordinate on the affine basis and extend it by sheaf gluing
in the supported sheaf. The source is only a presheaf. -/
def supportedDescentPresheafProjection (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (smallEtalePullback i).op ⋙ supportedDescentPresheaf i F ⟶
      ((sectionsWithSupportOn i).obj F).1 :=
  Functor.IsCoverDense.sheafHom (G := AffineEtale.Spec X)
    (ℱ := (smallEtalePullback i).op ⋙ supportedDescentPresheaf i F)
    (ℱ' := (sectionsWithSupportOn i).obj F)
    ((AffineEtale.Spec X ⋙ smallEtalePullback i).op.pointwiseRightKanExtensionCounit
      ((AffineEtale.Spec X).op ⋙ ((sectionsWithSupportOn i).obj F).1))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine étale object, projection is the identity coordinate of the limit. -/
theorem supportedDescentPresheafProjection_app_affine (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : X.AffineEtale) :
    (supportedDescentPresheafProjection i F).app (op ((AffineEtale.Spec X).obj U)) =
      ((AffineEtale.Spec X ⋙ smallEtalePullback i).op.pointwiseRightKanExtensionCounit
        ((AffineEtale.Spec X).op ⋙ ((sectionsWithSupportOn i).obj F).1)).app (op U) :=
  congr_app (Functor.IsCoverDense.sheafHom_restrict_eq (G := AffineEtale.Spec X)
    (ℱ := (smallEtalePullback i).op ⋙ supportedDescentPresheaf i F)
    (ℱ' := (sectionsWithSupportOn i).obj F)
    ((AffineEtale.Spec X ⋙ smallEtalePullback i).op.pointwiseRightKanExtensionCounit
      ((AffineEtale.Spec X).op ⋙ ((sectionsWithSupportOn i).obj F).1))) (op U)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Projecting the family of restrictions recovers the supported section. -/
@[reassoc (attr := simp)]
theorem supportedDescentPresheafLift_projection (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    supportedDescentPresheafLift i F ≫ supportedDescentPresheafProjection i F = 𝟙 _ := by
  let H := (sectionsWithSupportOn i).obj F
  apply (Functor.IsCoverDense.restrictHomEquivHom
    (G := AffineEtale.Spec X) (ℱ := H.1) (ℱ' := H)).symm.injective
  apply NatTrans.ext
  funext A
  change (supportedDescentPresheafLift i F).app (op ((AffineEtale.Spec X).obj A.unop)) ≫
    (supportedDescentPresheafProjection i F).app (op ((AffineEtale.Spec X).obj A.unop)) = 𝟙 _
  rw [supportedDescentPresheafProjection_app_affine]
  change (supportedDescentPresheafLift i F).app (op ((AffineEtale.Spec X).obj A.unop)) ≫
    limit.π _ (StructuredArrow.mk (𝟙 (op ((AffineEtale.Spec X ⋙ smallEtalePullback i).obj A.unop)))) = 𝟙 _
  exact (supportedDescentPresheafLift_π i F ((AffineEtale.Spec X).obj A.unop)
    (StructuredArrow.mk (𝟙 _))).trans (supportedRestriction_id i F _)

/-- Sections with support on a closed immersion preserve injective abelian sheaves. -/
instance sectionsWithSupport_injective (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective F] :
    Injective ((sectionsWithSupport i).obj F) := sorry

end AlgebraicGeometry.Scheme.Etale
