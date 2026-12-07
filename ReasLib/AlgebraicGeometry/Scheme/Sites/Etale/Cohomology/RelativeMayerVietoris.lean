module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import ReasLib.CategoryTheory.Sites.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.MayerVietoris
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.CategoryTheory.ComposableArrows.ZeroPrecomp

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace EtaleRelativeMayerVietoris

variable {X Y : Scheme.{u}}

/-- Restrict an abelian sheaf to an open `W ⊆ X` and then take its small-etale
direct image along `W ⟶ X ⟶ Y`. This is `a_*(-|_W)` when `W = U`, and likewise
for `b_*` and `c_*`. -/
noncomputable abbrev along (f : X ⟶ Y) (W : X.Opens) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  Scheme.etaleRestrictionSheaf W.ι AddCommGrpCat.{u} ⋙
    (Scheme.smallEtalePullback (W.ι ≫ f)).sheafPushforwardContinuous
      AddCommGrpCat.{u} Y.smallEtaleTopology W.toScheme.smallEtaleTopology

/-- Composition of small-etale pullback along `W ⟶ Y` with étale restriction to `X`
is continuous. -/
instance siteToAlong_isContinuous (f : X ⟶ Y) (W : X.Opens) :
    (Scheme.smallEtalePullback (W.ι ≫ f) ⋙ Scheme.etaleRestriction W.ι).IsContinuous
      Y.smallEtaleTopology X.smallEtaleTopology := by
  exact Functor.isContinuous_comp _ _ Y.smallEtaleTopology
    W.toScheme.smallEtaleTopology X.smallEtaleTopology

/-- The site-level comparison
`smallEtalePullback (W.ι ≫ f) ⋙ etaleRestriction W.ι ⟶ smallEtalePullback f`. -/
noncomputable def siteToAlong (f : X ⟶ Y) (W : X.Opens) :
    Scheme.smallEtalePullback (W.ι ≫ f) ⋙ Scheme.etaleRestriction W.ι ⟶
      Scheme.smallEtalePullback f :=
  MorphismProperty.Over.pullbackMapHomPullback
    (P := @Etale) (Q := (⊤ : MorphismProperty Scheme))
    W.ι (inferInstance : Etale W.ι) (MorphismProperty.top_apply W.ι) f

/-- Underived comparison `f_* ⟶ a_*(-|_W)` from the site-level pullback comparison. -/
noncomputable def toAlong (f : X ⟶ Y) (W : X.Opens) :
    (Scheme.smallEtalePullback f).sheafPushforwardContinuous
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology ⟶
      along f W :=
  Functor.sheafPushforwardContinuousNatTrans (siteToAlong f W)
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology ≫
    (Functor.sheafPushforwardContinuousComp
      (Scheme.smallEtalePullback (W.ι ≫ f)) (Scheme.etaleRestriction W.ι)
      AddCommGrpCat.{u} Y.smallEtaleTopology W.toScheme.smallEtaleTopology
      X.smallEtaleTopology).inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Site-level comparison from the intersection open to the first open, after
base change along `f`. -/
noncomputable def siteToIntersectionLeft (f : X ⟶ Y) (U V : X.Opens) :
    Scheme.smallEtalePullback ((U ⊓ V).ι ≫ f) ⋙ Scheme.etaleRestriction (U ⊓ V).ι ⟶
      Scheme.smallEtalePullback (U.ι ≫ f) ⋙ Scheme.etaleRestriction U.ι where
  app A :=
    MorphismProperty.Over.homMk
      (pullback.map A.hom ((U ⊓ V).ι ≫ f) A.hom (U.ι ≫ f)
        (𝟙 A.left) (X.homOfLE inf_le_left) (𝟙 Y)
        (by simp) (by simp [← Category.assoc, Scheme.homOfLE_ι]))
      (by simp [Scheme.smallEtalePullback, Scheme.etaleRestriction,
        Category.assoc, Scheme.homOfLE_ι]) (by trivial)
  naturality A B g := by
    apply MorphismProperty.Over.Hom.ext
    change ((Scheme.smallEtalePullback ((U ⊓ V).ι ≫ f)).map g).left ≫ _ =
      _ ≫ ((Scheme.smallEtalePullback (U.ι ≫ f)).map g).left
    apply pullback.hom_ext <;>
      simp [Scheme.smallEtalePullback, MorphismProperty.Over.pullback, Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Site-level comparison from the intersection open to the second open, after
base change along `f`. -/
noncomputable def siteToIntersectionRight (f : X ⟶ Y) (U V : X.Opens) :
    Scheme.smallEtalePullback ((U ⊓ V).ι ≫ f) ⋙ Scheme.etaleRestriction (U ⊓ V).ι ⟶
      Scheme.smallEtalePullback (V.ι ≫ f) ⋙ Scheme.etaleRestriction V.ι where
  app A :=
    MorphismProperty.Over.homMk
      (pullback.map A.hom ((U ⊓ V).ι ≫ f) A.hom (V.ι ≫ f)
        (𝟙 A.left) (X.homOfLE inf_le_right) (𝟙 Y)
        (by simp) (by simp [← Category.assoc, Scheme.homOfLE_ι]))
      (by simp [Scheme.smallEtalePullback, Scheme.etaleRestriction,
        Category.assoc, Scheme.homOfLE_ι]) (by trivial)
  naturality A B g := by
    apply MorphismProperty.Over.Hom.ext
    change ((Scheme.smallEtalePullback ((U ⊓ V).ι ≫ f)).map g).left ≫ _ =
      _ ≫ ((Scheme.smallEtalePullback (V.ι ≫ f)).map g).left
    apply pullback.hom_ext <;>
      simp [Scheme.smallEtalePullback, MorphismProperty.Over.pullback, Category.assoc]

/-- Underived restriction `a_*(-|_U) ⟶ c_*(-|_{U ∩ V})`. -/
noncomputable def toIntersectionLeft (f : X ⟶ Y) (U V : X.Opens) :
    along f U ⟶ along f (U ⊓ V) :=
  (Functor.sheafPushforwardContinuousComp
      (Scheme.smallEtalePullback (U.ι ≫ f)) (Scheme.etaleRestriction U.ι)
      AddCommGrpCat.{u} Y.smallEtaleTopology U.toScheme.smallEtaleTopology
      X.smallEtaleTopology).hom ≫
    Functor.sheafPushforwardContinuousNatTrans (siteToIntersectionLeft f U V)
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology ≫
    (Functor.sheafPushforwardContinuousComp
      (Scheme.smallEtalePullback ((U ⊓ V).ι ≫ f)) (Scheme.etaleRestriction (U ⊓ V).ι)
      AddCommGrpCat.{u} Y.smallEtaleTopology (U ⊓ V).toScheme.smallEtaleTopology
      X.smallEtaleTopology).inv

/-- Underived restriction `b_*(-|_V) ⟶ c_*(-|_{U ∩ V})`. -/
noncomputable def toIntersectionRight (f : X ⟶ Y) (U V : X.Opens) :
    along f V ⟶ along f (U ⊓ V) :=
  (Functor.sheafPushforwardContinuousComp
      (Scheme.smallEtalePullback (V.ι ≫ f)) (Scheme.etaleRestriction V.ι)
      AddCommGrpCat.{u} Y.smallEtaleTopology V.toScheme.smallEtaleTopology
      X.smallEtaleTopology).hom ≫
    Functor.sheafPushforwardContinuousNatTrans (siteToIntersectionRight f U V)
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology ≫
    (Functor.sheafPushforwardContinuousComp
      (Scheme.smallEtalePullback ((U ⊓ V).ι ≫ f)) (Scheme.etaleRestriction (U ⊓ V).ι)
      AddCommGrpCat.{u} Y.smallEtaleTopology (U ⊓ V).toScheme.smallEtaleTopology
      X.smallEtaleTopology).inv

/-- The small-etale site object over `X` obtained by pulling `W ⟶ Y` back along
an étale morphism `T ⟶ Y`. -/
noncomputable abbrev pulledSite (f : X ⟶ Y) (W : X.Opens) : Y.Etale ⥤ X.Etale :=
  Scheme.smallEtalePullback (W.ι ≫ f) ⋙ Scheme.etaleRestriction W.ι

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The commutative square in `Xₑₜ` obtained by pulling `U`, `V`, and `U ∩ V`
back along an étale morphism `T ⟶ Y`. -/
noncomputable def pulledOpenSquare (f : X ⟶ Y) (U V : X.Opens) (T : Y.Etale) :
    Square X.Etale where
  X₁ := (pulledSite f (U ⊓ V)).obj T
  X₂ := (pulledSite f U).obj T
  X₃ := (pulledSite f V).obj T
  X₄ := (Scheme.smallEtalePullback f).obj T
  f₁₂ := (siteToIntersectionLeft f U V).app T
  f₁₃ := (siteToIntersectionRight f U V).app T
  f₂₄ := (siteToAlong f U).app T
  f₃₄ := (siteToAlong f V).app T
  fac := by
    apply MorphismProperty.Over.Hom.ext
    change ((siteToIntersectionLeft f U V).app T).left ≫ ((siteToAlong f U).app T).left =
      ((siteToIntersectionRight f U V).app T).left ≫ ((siteToAlong f V).app T).left
    apply pullback.hom_ext <;>
      simp [siteToIntersectionLeft, siteToIntersectionRight, siteToAlong,
        Category.assoc, Scheme.homOfLE_ι]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The first pulled open-to-space arrow is a monomorphism. -/
instance pulledOpenSquare_mono_f₂₄ (f : X ⟶ Y) (U V : X.Opens) (T : Y.Etale) :
    Mono (pulledOpenSquare f U V T).f₂₄ := by
  constructor
  intro A g h e
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · have hf := congrArg (fun k => k.left ≫ pullback.fst T.hom f) e
    change (g.left ≫ ((siteToAlong f U).app T).left) ≫ pullback.fst T.hom f =
      (h.left ≫ ((siteToAlong f U).app T).left) ≫ pullback.fst T.hom f at hf
    simpa [pulledOpenSquare, siteToAlong, MorphismProperty.Comma.Hom.comp,
      MorphismProperty.Over.homMk, Category.assoc] using hf
  · apply (cancel_mono U.ι).mp
    have hs := congrArg (fun k => k.left ≫ pullback.snd T.hom f) e
    change (g.left ≫ ((siteToAlong f U).app T).left) ≫ pullback.snd T.hom f =
      (h.left ≫ ((siteToAlong f U).app T).left) ≫ pullback.snd T.hom f at hs
    simpa [pulledOpenSquare, siteToAlong, MorphismProperty.Comma.Hom.comp,
      MorphismProperty.Over.homMk, Category.assoc] using hs

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The second pulled open-to-space arrow is a monomorphism. -/
instance pulledOpenSquare_mono_f₃₄ (f : X ⟶ Y) (U V : X.Opens) (T : Y.Etale) :
    Mono (pulledOpenSquare f U V T).f₃₄ := by
  constructor
  intro A g h e
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · have hf := congrArg (fun k => k.left ≫ pullback.fst T.hom f) e
    change (g.left ≫ ((siteToAlong f V).app T).left) ≫ pullback.fst T.hom f =
      (h.left ≫ ((siteToAlong f V).app T).left) ≫ pullback.fst T.hom f at hf
    simpa [pulledOpenSquare, siteToAlong, MorphismProperty.Comma.Hom.comp,
      MorphismProperty.Over.homMk, Category.assoc] using hf
  · apply (cancel_mono V.ι).mp
    have hs := congrArg (fun k => k.left ≫ pullback.snd T.hom f) e
    change (g.left ≫ ((siteToAlong f V).app T).left) ≫ pullback.snd T.hom f =
      (h.left ≫ ((siteToAlong f V).app T).left) ≫ pullback.snd T.hom f at hs
    simpa [pulledOpenSquare, siteToAlong, MorphismProperty.Comma.Hom.comp,
      MorphismProperty.Over.homMk, Category.assoc] using hs

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pulled open-intersection square is a pullback in `Xₑₜ`. -/
theorem pulledOpenSquare_isPullback (f : X ⟶ Y) (U V : X.Opens) (T : Y.Etale) :
    (pulledOpenSquare f U V T).IsPullback := by
  let S := pulledOpenSquare f U V T
  have hab (s : PullbackCone S.f₂₄ S.f₃₄) :
      (s.fst.left ≫ pullback.snd T.hom (U.ι ≫ f)) ≫ U.ι =
        (s.snd.left ≫ pullback.snd T.hom (V.ι ≫ f)) ≫ V.ι := by
    have h := congrArg (fun k => k.left ≫ pullback.snd T.hom f) s.condition
    change (s.fst.left ≫ ((siteToAlong f U).app T).left) ≫ pullback.snd T.hom f =
      (s.snd.left ≫ ((siteToAlong f V).app T).left) ≫ pullback.snd T.hom f at h
    simpa [S, pulledOpenSquare, siteToAlong, MorphismProperty.Comma.Hom.comp,
      MorphismProperty.Over.homMk, Category.assoc] using h
  let c (s : PullbackCone S.f₂₄ S.f₃₄) :=
    (AlgebraicGeometry.isPullback_opens_inf U V).lift
      (s.fst.left ≫ pullback.snd T.hom (U.ι ≫ f))
      (s.snd.left ≫ pullback.snd T.hom (V.ι ≫ f)) (hab s)
  have hc (s : PullbackCone S.f₂₄ S.f₃₄) :
      c s ≫ (U ⊓ V).ι = (s.fst.left ≫ pullback.snd T.hom (U.ι ≫ f)) ≫ U.ι := by
    calc
      c s ≫ (U ⊓ V).ι = c s ≫ (X.homOfLE inf_le_left ≫ U.ι) := by
        rw [Scheme.homOfLE_ι]
      _ = _ := by
        rw [← Category.assoc]
        dsimp only [c]
        rw [IsPullback.lift_fst]
  let l (s : PullbackCone S.f₂₄ S.f₃₄) : s.pt ⟶ S.X₁ := by
    have ht : (s.fst.left ≫ pullback.fst T.hom (U.ι ≫ f)) ≫ T.hom =
        c s ≫ ((U ⊓ V).ι ≫ f) := by
      rw [← Category.assoc, hc]
      simp [Category.assoc, pullback.condition]
    refine MorphismProperty.Over.homMk
      (pullback.lift (s.fst.left ≫ pullback.fst T.hom (U.ι ≫ f)) (c s) ht) ?_
    change _ ≫ (pullback.snd T.hom ((U ⊓ V).ι ≫ f) ≫ (U ⊓ V).ι) = s.pt.hom
    rw [← Category.assoc, pullback.lift_snd, hc]
    exact MorphismProperty.Over.w s.fst
  have hl₁ (s : PullbackCone S.f₂₄ S.f₃₄) : l s ≫ S.f₁₂ = s.fst := by
    apply MorphismProperty.Over.Hom.ext
    change (l s).left ≫ ((siteToIntersectionLeft f U V).app T).left = s.fst.left
    dsimp [l, S, pulledOpenSquare, siteToIntersectionLeft,
      MorphismProperty.Comma.Hom.comp, MorphismProperty.Over.homMk]
    apply pullback.hom_ext <;> simp [c, Category.assoc]
  have hl₂ (s : PullbackCone S.f₂₄ S.f₃₄) : l s ≫ S.f₁₃ = s.snd := by
    apply MorphismProperty.Over.Hom.ext
    change (l s).left ≫ ((siteToIntersectionRight f U V).app T).left = s.snd.left
    dsimp [l, S, pulledOpenSquare, siteToIntersectionRight,
      MorphismProperty.Comma.Hom.comp, MorphismProperty.Over.homMk]
    apply pullback.hom_ext
    · have h := congrArg (fun k => k.left ≫ pullback.fst T.hom f) s.condition
      change (s.fst.left ≫ ((siteToAlong f U).app T).left) ≫ pullback.fst T.hom f =
        (s.snd.left ≫ ((siteToAlong f V).app T).left) ≫ pullback.fst T.hom f at h
      simpa [S, pulledOpenSquare, siteToAlong, MorphismProperty.Comma.Hom.comp,
        MorphismProperty.Over.homMk, Category.assoc] using h
    · simp [c, Category.assoc]
  have hcomp : S.f₁₂ ≫ S.f₂₄ = (siteToAlong f (U ⊓ V)).app T := by
    apply MorphismProperty.Over.Hom.ext
    change ((siteToIntersectionLeft f U V).app T).left ≫ ((siteToAlong f U).app T).left =
      ((siteToAlong f (U ⊓ V)).app T).left
    dsimp [S, pulledOpenSquare, siteToIntersectionLeft, siteToAlong,
      MorphismProperty.Comma.Hom.comp, MorphismProperty.Over.homMk]
    apply pullback.hom_ext <;> simp [Category.assoc, Scheme.homOfLE_ι]
  haveI : Mono ((siteToAlong f (U ⊓ V)).app T) :=
    pulledOpenSquare_mono_f₂₄ f (U ⊓ V) V T
  haveI : Mono S.f₁₂ := mono_of_mono_fac hcomp
  apply Square.IsPullback.mk
  refine PullbackCone.IsLimit.mk _ l hl₁ hl₂ ?_
  intro s m hm₁ hm₂
  apply (cancel_mono S.f₁₂).mp
  exact hm₁.trans (hl₁ s).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- If `U` and `V` cover `X`, the pulled maps cover the pulled ambient object. -/
theorem pulledOpenSquare_mem_smallEtaleTopology (f : X ⟶ Y) (U V : X.Opens)
    (hUV : U ⊔ V = ⊤) (T : Y.Etale) :
    Sieve.ofTwoArrows (pulledOpenSquare f U V T).f₂₄ (pulledOpenSquare f U V T).f₃₄ ∈
      X.smallEtaleTopology (pulledOpenSquare f U V T).X₄ := by
  have hsq (W : X.Opens) : IsPullback
      ((siteToAlong f W).app T).left (pullback.snd T.hom (W.ι ≫ f))
      (pullback.snd T.hom f) W.ι := by
    apply IsPullback.of_right (h₁₂ := pullback.fst T.hom f)
      (v₁₃ := T.hom) (h₂₂ := f) _ _ (IsPullback.of_hasPullback T.hom f)
    · simpa [siteToAlong] using IsPullback.of_hasPullback T.hom (W.ι ≫ f)
    · simp [siteToAlong]
  rw [Sieve.ofTwoArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff,
    Set.eq_univ_iff_forall]
  intro x
  have hx : pullback.snd T.hom f x ∈ U ⊔ V := by
    rw [hUV]
    trivial
  rcases hx with hx | hx
  · obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback (hsq U) x
      ⟨pullback.snd T.hom f x, hx⟩ rfl
    exact Set.mem_iUnion.mpr ⟨WalkingPair.left, z, hz⟩
  · obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback (hsq V) x
      ⟨pullback.snd T.hom f x, hx⟩ rfl
    exact Set.mem_iUnion.mpr ⟨WalkingPair.right, z, hz⟩

/-- The Mayer--Vietoris square of the open cover after base change along `T ⟶ Y`. -/
noncomputable def pulledCoverSquare (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (T : Y.Etale)
    [HasWeakSheafify X.smallEtaleTopology (Type u)] :
    X.smallEtaleTopology.MayerVietorisSquare :=
  .mk_of_isPullback (pulledOpenSquare f U V T) (pulledOpenSquare_isPullback f U V T)
    (pulledOpenSquare_mem_smallEtaleTopology f U V hUV T)

/-- Sheafification of `T ↦ H^n((W_T)ₑₜ, F)`, the cohomology description of
`R^n` of restriction to `W` followed by small-etale direct image to `Y`. -/
noncomputable def higherAlong (f : X ⟶ Y) (W : X.Opens) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} where
  obj F :=
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj
      ((pulledSite f W).op ⋙ F.cohomologyPresheaf n)
  map {F G} φ :=
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
      (Functor.whiskerLeft (pulledSite f W).op
        ((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n).map φ))
  map_id := by
    intro F
    simp
  map_comp := by
    intro F G H φ ψ
    simp

/-- Sheafification of `T ↦ H^n((X_T)ₑₜ, F)`, the cohomology description of
`R^n f_*` on `Yₑₜ`. -/
noncomputable def relativeHigherDirectImage (f : X ⟶ Y) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} where
  obj F :=
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj
      ((Scheme.smallEtalePullback f).op ⋙ F.cohomologyPresheaf n)
  map {F G} φ :=
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
      (Functor.whiskerLeft (Scheme.smallEtalePullback f).op
        ((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n).map φ))
  map_id := by
    intro F
    simp
  map_comp := by
    intro F G H φ ψ
    simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of cohomology along `X_T ⟶ W_T`. -/
noncomputable def toAlongCohomology (f : X ⟶ Y) (W : X.Opens) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (Scheme.smallEtalePullback f).op ⋙ F.cohomologyPresheaf n ⟶
      (pulledSite f W).op ⋙ F.cohomologyPresheaf n where
  app T := (F.cohomologyPresheaf n).map ((siteToAlong f W).app T.unop).op
  naturality A B g := by
    change (F.cohomologyPresheaf n).map ((Scheme.smallEtalePullback f).map g.unop).op ≫
        (F.cohomologyPresheaf n).map ((siteToAlong f W).app B.unop).op =
      (F.cohomologyPresheaf n).map ((siteToAlong f W).app A.unop).op ≫
        (F.cohomologyPresheaf n).map ((pulledSite f W).map g.unop).op
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg (F.cohomologyPresheaf n).map
    rw [← op_comp, ← op_comp]
    exact congrArg Quiver.Hom.op ((siteToAlong f W).naturality g.unop).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of cohomology along `U_T ⟶ (U ∩ V)_T`. -/
noncomputable def toIntersectionCohomologyLeft (f : X ⟶ Y) (U V : X.Opens) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (pulledSite f U).op ⋙ F.cohomologyPresheaf n ⟶
      (pulledSite f (U ⊓ V)).op ⋙ F.cohomologyPresheaf n where
  app T := (F.cohomologyPresheaf n).map ((siteToIntersectionLeft f U V).app T.unop).op
  naturality A B g := by
    change (F.cohomologyPresheaf n).map ((pulledSite f U).map g.unop).op ≫
        (F.cohomologyPresheaf n).map ((siteToIntersectionLeft f U V).app B.unop).op =
      (F.cohomologyPresheaf n).map ((siteToIntersectionLeft f U V).app A.unop).op ≫
        (F.cohomologyPresheaf n).map ((pulledSite f (U ⊓ V)).map g.unop).op
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg (F.cohomologyPresheaf n).map
    rw [← op_comp, ← op_comp]
    exact congrArg Quiver.Hom.op ((siteToIntersectionLeft f U V).naturality g.unop).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of cohomology along `V_T ⟶ (U ∩ V)_T`. -/
noncomputable def toIntersectionCohomologyRight (f : X ⟶ Y) (U V : X.Opens) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (pulledSite f V).op ⋙ F.cohomologyPresheaf n ⟶
      (pulledSite f (U ⊓ V)).op ⋙ F.cohomologyPresheaf n where
  app T := (F.cohomologyPresheaf n).map ((siteToIntersectionRight f U V).app T.unop).op
  naturality A B g := by
    change (F.cohomologyPresheaf n).map ((pulledSite f V).map g.unop).op ≫
        (F.cohomologyPresheaf n).map ((siteToIntersectionRight f U V).app B.unop).op =
      (F.cohomologyPresheaf n).map ((siteToIntersectionRight f U V).app A.unop).op ≫
        (F.cohomologyPresheaf n).map ((pulledSite f (U ⊓ V)).map g.unop).op
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg (F.cohomologyPresheaf n).map
    rw [← op_comp, ← op_comp]
    exact congrArg Quiver.Hom.op ((siteToIntersectionRight f U V).naturality g.unop).symm

/-- Pointwise biproduct of the two open higher-direct-image functors. -/
noncomputable def higherAlongBiprod (f : X ⟶ Y) (U V : X.Opens) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} where
  obj F := (higherAlong f U n).obj F ⊞ (higherAlong f V n).obj F
  map {F G} φ := biprod.map ((higherAlong f U n).map φ) ((higherAlong f V n).map φ)
  map_id := by
    intro F
    apply biprod.hom_ext <;> simp
  map_comp := by
    intro F G H φ ψ
    apply biprod.hom_ext <;> simp [Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction pair `R^n f_* ⟶ R^n a_*(-|_U) ⊞ R^n b_*(-|_V)`, as the
sheafification of the Mayer--Vietoris restriction pair on pullbacks. -/
noncomputable def toOpens (f : X ⟶ Y) (U V : X.Opens) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    relativeHigherDirectImage f n ⟶ higherAlongBiprod f U V n where
  app F :=
    biprod.lift
      ((presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
        (toAlongCohomology f U n F))
      ((presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
        (toAlongCohomology f V n F))
  naturality F G φ := by
    apply biprod.hom_ext
    · dsimp [relativeHigherDirectImage, higherAlongBiprod, higherAlong]
      simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc]
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply congrArg (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
      apply NatTrans.ext
      funext T
      exact (((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n).map φ).naturality
        ((siteToAlong f U).app T.unop).op).symm
    · dsimp [relativeHigherDirectImage, higherAlongBiprod, higherAlong]
      simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc]
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply congrArg (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
      apply NatTrans.ext
      funext T
      exact (((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n).map φ).naturality
        ((siteToAlong f V).app T.unop).op).symm

/-- Component of the restriction pair on a coefficient sheaf. -/
theorem toOpens_app (f : X ⟶ Y) (U V : X.Opens) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (toOpens f U V n).app F =
      biprod.lift
        ((presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
          (toAlongCohomology f U n F))
        ((presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
          (toAlongCohomology f V n F)) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Difference of restrictions
`R^n a_*(-|_U) ⊞ R^n b_*(-|_V) ⟶ R^n c_*(-|_{U ∩ V})`. -/
noncomputable def toIntersection (f : X ⟶ Y) (U V : X.Opens) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    higherAlongBiprod f U V n ⟶ higherAlong f (U ⊓ V) n where
  app F :=
    biprod.desc
      ((presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
        (toIntersectionCohomologyLeft f U V n F))
      (-(presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
        (toIntersectionCohomologyRight f U V n F))
  naturality F G φ := by
    apply biprod.hom_ext'
    · dsimp [higherAlongBiprod, higherAlong]
      simp only [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, Category.assoc]
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply congrArg (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
      apply NatTrans.ext
      funext T
      exact (((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n).map φ).naturality
        ((siteToIntersectionLeft f U V).app T.unop).op).symm
    · dsimp [higherAlongBiprod, higherAlong]
      simp only [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc, Category.assoc,
        Preadditive.comp_neg, Preadditive.neg_comp]
      congr 1
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply congrArg (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
      apply NatTrans.ext
      funext T
      exact (((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n).map φ).naturality
        ((siteToIntersectionRight f U V).app T.unop).op).symm

/-- Component of the difference map on a coefficient sheaf. -/
theorem toIntersection_app (f : X ⟶ Y) (U V : X.Opens) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (toIntersection f U V n).app F =
      biprod.desc
        ((presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
          (toIntersectionCohomologyLeft f U V n F))
        (-(presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
          (toIntersectionCohomologyRight f U V n F)) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Connecting homomorphism of the pulled Mayer--Vietoris square, as a
presheaf map `T ↦ H^n((U ∩ V)_T, F) ⟶ H^{n+1}(X_T, F)`. -/
noncomputable def boundaryPresheaf (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (pulledSite f (U ⊓ V)).op ⋙ F.cohomologyPresheaf n ⟶
      (Scheme.smallEtalePullback f).op ⋙ F.cohomologyPresheaf (n + 1) where
  app T := (pulledCoverSquare f U V hUV T.unop).δ F n (n + 1) rfl
  naturality A B g := by
    let L : X.Etale ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
      yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
        presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}
    let S := pulledCoverSquare f U V hUV B.unop
    let T := pulledCoverSquare f U V hUV A.unop
    let e : S.shortComplex ⟶ T.shortComplex :=
      { τ₁ := L.map ((pulledSite f (U ⊓ V)).map g.unop)
        τ₂ := biprod.map (L.map ((pulledSite f U).map g.unop))
          (L.map ((pulledSite f V).map g.unop))
        τ₃ := L.map ((Scheme.smallEtalePullback f).map g.unop)
        comm₁₂ := by
          apply biprod.hom_ext
          · simp only [Category.assoc, GrothendieckTopology.MayerVietorisSquare.shortComplex_f,
              biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc]
            change L.map _ ≫ L.map _ = L.map _ ≫ L.map _
            rw [← L.map_comp, ← L.map_comp]
            exact congrArg L.map ((siteToIntersectionLeft f U V).naturality g.unop)
          · simp only [Category.assoc, GrothendieckTopology.MayerVietorisSquare.shortComplex_f,
              biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
              Preadditive.comp_neg, Preadditive.neg_comp]
            congr 1
            change L.map _ ≫ L.map _ = L.map _ ≫ L.map _
            rw [← L.map_comp, ← L.map_comp]
            exact congrArg L.map ((siteToIntersectionRight f U V).naturality g.unop)
        comm₂₃ := by
          apply biprod.hom_ext'
          · simp only [GrothendieckTopology.MayerVietorisSquare.shortComplex_g,
              biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
            change L.map _ ≫ L.map _ = L.map _ ≫ L.map _
            rw [← L.map_comp, ← L.map_comp]
            exact congrArg L.map ((siteToAlong f U).naturality g.unop)
          · simp only [GrothendieckTopology.MayerVietorisSquare.shortComplex_g,
              biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
            change L.map _ ≫ L.map _ = L.map _ ≫ L.map _
            rw [← L.map_comp, ← L.map_comp]
            exact congrArg L.map ((siteToAlong f V).naturality g.unop) }
    ext x
    change S.shortComplex_shortExact.extClass.comp
        ((CategoryTheory.Abelian.Ext.mk₀ e.τ₁).comp x (zero_add n)) (by omega) =
      (CategoryTheory.Abelian.Ext.mk₀ e.τ₃).comp
        (T.shortComplex_shortExact.extClass.comp x (by omega)) (zero_add (n + 1))
    rw [← CategoryTheory.Abelian.Ext.comp_assoc
      S.shortComplex_shortExact.extClass (CategoryTheory.Abelian.Ext.mk₀ e.τ₁) x
      (add_zero 1) (by omega) (by omega),
      ShortComplex.ShortExact.extClass_naturality S.shortComplex_shortExact
        T.shortComplex_shortExact e,
      CategoryTheory.Abelian.Ext.comp_assoc] <;> omega

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Connecting map `R^n c_*(-|_{U ∩ V}) ⟶ R^{n+1} f_*`, the sheafification of
the Mayer--Vietoris connecting maps of the pulled cover squares along
`sheafPushforward`/`presheafToSheaf` to `Yₑₜ`. -/
noncomputable def boundary (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    higherAlong f (U ⊓ V) n ⟶ relativeHigherDirectImage f (n + 1) where
  app F :=
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
      (boundaryPresheaf f U V hUV n F)
  naturality F G φ := by
    dsimp [higherAlong, relativeHigherDirectImage]
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
    ext T x
    dsimp [boundaryPresheaf, Sheaf.cohomologyPresheafFunctor,
      GrothendieckTopology.MayerVietorisSquare.δ]
    symm
    apply CategoryTheory.Abelian.Ext.comp_assoc <;> omega

/-- Component of the connecting map on a coefficient sheaf. -/
theorem boundary_app (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (boundary f U V hUV n).app F =
      (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
        (boundaryPresheaf f U V hUV n F) := rfl

/-- A six-term relative Mayer--Vietoris window of higher direct images on `Yₑₜ`. -/
noncomputable def sequence (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ComposableArrows (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) 5 :=
  ComposableArrows.mk₅
    ((toOpens f U V n).app F) ((toIntersection f U V n).app F)
    ((boundary f U V hUV n).app F)
    ((toOpens f U V (n + 1)).app F) ((toIntersection f U V (n + 1)).app F)

/-- The first arrow of a relative Mayer--Vietoris window is the restriction pair. -/
theorem sequence_map_zero (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (sequence f U V hUV n F).map' 0 1 = (toOpens f U V n).app F := rfl

/-- Naturality of the first window arrow in the coefficient sheaf. -/
theorem map_naturality_zero (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    (sequence f U V hUV n F).map' 0 1 ≫
        (higherAlongBiprod f U V n).map φ =
      (relativeHigherDirectImage f n).map φ ≫
        (sequence f U V hUV n G).map' 0 1 := by
  exact ((toOpens f U V n).naturality φ).symm

/-- Naturality of the second window arrow in the coefficient sheaf. -/
theorem map_naturality_one (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    (sequence f U V hUV n F).map' 1 2 ≫ (higherAlong f (U ⊓ V) n).map φ =
      (higherAlongBiprod f U V n).map φ ≫
        (sequence f U V hUV n G).map' 1 2 := by
  exact ((toIntersection f U V n).naturality φ).symm

/-- Naturality of the connecting window arrow in the coefficient sheaf. -/
theorem map_naturality_two (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    (sequence f U V hUV n F).map' 2 3 ≫
        (relativeHigherDirectImage f (n + 1)).map φ =
      (higherAlong f (U ⊓ V) n).map φ ≫
        (sequence f U V hUV n G).map' 2 3 := by
  exact ((boundary f U V hUV n).naturality φ).symm

/-- Naturality of the fourth window arrow in the coefficient sheaf. -/
theorem map_naturality_three (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    (sequence f U V hUV n F).map' 3 4 ≫
        (higherAlongBiprod f U V (n + 1)).map φ =
      (relativeHigherDirectImage f (n + 1)).map φ ≫
        (sequence f U V hUV n G).map' 3 4 := by
  exact ((toOpens f U V (n + 1)).naturality φ).symm

/-- Naturality of the fifth window arrow in the coefficient sheaf. -/
theorem map_naturality_four (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    (sequence f U V hUV n F).map' 4 5 ≫ (higherAlong f (U ⊓ V) (n + 1)).map φ =
      (higherAlongBiprod f U V (n + 1)).map φ ≫
        (sequence f U V hUV n G).map' 4 5 := by
  exact ((toIntersection f U V (n + 1)).naturality φ).symm

/-- The canonical morphism of relative Mayer--Vietoris windows induced by a
morphism of coefficient sheaves. -/
noncomputable def sequenceMap (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    sequence f U V hUV n F ⟶ sequence f U V hUV n G :=
  ComposableArrows.homMk₅
    ((relativeHigherDirectImage f n).map φ) ((higherAlongBiprod f U V n).map φ)
    ((higherAlong f (U ⊓ V) n).map φ)
    ((relativeHigherDirectImage f (n + 1)).map φ) ((higherAlongBiprod f U V (n + 1)).map φ)
    ((higherAlong f (U ⊓ V) (n + 1)).map φ)
    (map_naturality_zero f U V hUV φ n) (map_naturality_one f U V hUV φ n)
    (map_naturality_two f U V hUV φ n)
    (map_naturality_three f U V hUV φ n) (map_naturality_four f U V hUV φ n)

/-- The window map induced by an identity coefficient morphism is the identity. -/
theorem sequenceMap_id (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    sequenceMap f U V hUV (𝟙 F) n = 𝟙 _ := by
  apply ComposableArrows.hom_ext₅
  · exact (relativeHigherDirectImage f n).map_id F
  · exact (higherAlongBiprod f U V n).map_id F
  · exact (higherAlong f (U ⊓ V) n).map_id F
  · exact (relativeHigherDirectImage f (n + 1)).map_id F
  · exact (higherAlongBiprod f U V (n + 1)).map_id F
  · exact (higherAlong f (U ⊓ V) (n + 1)).map_id F

/-- Relative Mayer--Vietoris window maps respect composition of coefficient morphisms. -/
theorem sequenceMap_comp (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    {F G H : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (ψ : G ⟶ H) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    sequenceMap f U V hUV (φ ≫ ψ) n =
      sequenceMap f U V hUV φ n ≫ sequenceMap f U V hUV ψ n := by
  apply ComposableArrows.hom_ext₅
  · exact (relativeHigherDirectImage f n).map_comp φ ψ
  · exact (higherAlongBiprod f U V n).map_comp φ ψ
  · exact (higherAlong f (U ⊓ V) n).map_comp φ ψ
  · exact (relativeHigherDirectImage f (n + 1)).map_comp φ ψ
  · exact (higherAlongBiprod f U V (n + 1)).map_comp φ ψ
  · exact (higherAlong f (U ⊓ V) (n + 1)).map_comp φ ψ

/-- A relative Mayer--Vietoris window as a functor of its coefficient sheaf. -/
noncomputable def sequenceFunctor (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      ComposableArrows (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) 5 where
  obj F := sequence f U V hUV n F
  map φ := sequenceMap f U V hUV φ n
  map_id F := sequenceMap_id f U V hUV F n
  map_comp φ ψ := sequenceMap_comp f U V hUV φ ψ n

/-- The object action of the relative sequence functor is the canonical window. -/
theorem sequenceFunctor_obj (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (sequenceFunctor f U V hUV n).obj F = sequence f U V hUV n F := rfl

/-- The morphism action of the relative sequence functor is the canonical window map. -/
theorem sequenceFunctor_map (f : X ⟶ Y) (U V : X.Opens) (hUV : U ⊔ V = ⊤) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) :
    (sequenceFunctor f U V hUV n).map φ = sequenceMap f U V hUV φ n := rfl

/-- For a two-open cover of a scheme, the relative Mayer–Vietoris windows are
exact, including the augmented degree-zero window. The degree-zero relative
direct-image functor is naturally isomorphic to ordinary small-etale pushforward. -/
@[stacks 0EYK]
theorem etaleRelativeMayerVietorisExact (X Y : Scheme.{u}) (f : X ⟶ Y)
    (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    IsIsomorphic (relativeHigherDirectImage f 0)
        ((Scheme.smallEtalePullback f).sheafPushforwardContinuous
          AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology) ∧
      ∀ F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u},
        ((sequence f U V hUV 0 F).zeroPrecomp 1).Exact ∧
          ∀ n : ℕ, (sequence f U V hUV n F).Exact := sorry

/-- Relative Mayer–Vietoris windows are functorial in the abelian coefficient
sheaf, with object and morphism actions given by the canonical window and window map. -/
@[stacks 0EYK]
theorem etaleRelativeMayerVietorisFunctorial (X Y : Scheme.{u}) (f : X ⟶ Y)
    (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (n : ℕ) {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) :
    (sequenceFunctor f U V hUV n).obj F = sequence f U V hUV n F ∧
      (sequenceFunctor f U V hUV n).map φ = sequenceMap f U V hUV φ n := by
  exact ⟨rfl, rfl⟩

end EtaleRelativeMayerVietoris
