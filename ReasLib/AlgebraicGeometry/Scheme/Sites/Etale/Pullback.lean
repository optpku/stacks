module

public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Basic
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback on small etale sites

The small etale site is a morphism-property full subcategory. This leaf gives
its base-change functor directly through Mathlib's generic over-category
pullback construction.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme

variable {S T : Scheme.{u}}

/-- Base change along `f` on the small etale sites of schemes. -/
noncomputable abbrev smallEtalePullback (f : T ⟶ S) :
    S.Etale ⥤ T.Etale :=
  MorphismProperty.Over.pullback @Etale ⊤ f

/-- The specified comparison of the two iterated base changes of an étale chart.
Its components are the canonical pullback-composition maps. -/
def smallEtalePullbackSquare
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g) :
    smallEtalePullback g ⋙ smallEtalePullback f' ≅
      smallEtalePullback f ⋙ smallEtalePullback g' :=
  (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f' g).symm ≪≫
    eqToIso (congrArg smallEtalePullback h_cart.w.symm) ≪≫
    MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g' f

/-- The first projection of the canonical composite pullback is the direct
pullback projection.  This exposes the canonical (rather than chosen) map
used when a composite small-étale pullback is compared with two successive
pullbacks. -/
theorem smallEtalePullback_comp_fst_fst
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Z.Etale) :
    (((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f g).hom.app A).left ≫
        pullback.fst (pullback.snd A.hom g) f ≫ pullback.fst A.hom g) =
      pullback.fst A.hom (f ≫ g) := by
  exact MorphismProperty.Over.pullbackComp_left_fst_fst f g A

set_option backward.isDefEq.respectTransparency false in
/-- A map between the pulled-back étale objects which lies over `b` gives the
cartesian square needed to pull back sections with proper support. -/
theorem smallEtalePullback_isPullback_of_baseChange
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (U : Y.Etale) (W : Y'.Etale)
    (a : (smallEtalePullback f').obj W ⟶
      (smallEtalePullback g').obj ((smallEtalePullback f).obj U))
    (b : W.left ⟶ U.left) (hb : b ≫ U.hom = W.hom ≫ g)
    (ha : a.left ≫ pullback.fst ((smallEtalePullback f).obj U).hom g' ≫
        pullback.fst U.hom f = pullback.fst W.hom f' ≫ b) :
    IsPullback
      (a.left ≫ pullback.fst ((smallEtalePullback f).obj U).hom g')
      (pullback.fst W.hom f') (pullback.fst U.hom f) b := by
  have hsnd : (a.left ≫ pullback.fst ((smallEtalePullback f).obj U).hom g') ≫
      pullback.snd U.hom f = pullback.snd W.hom f' ≫ g' := by
    change (a.left ≫ pullback.fst (pullback.snd U.hom f) g') ≫
      pullback.snd U.hom f = pullback.snd W.hom f' ≫ g'
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ g') a.w
  apply IsPullback.of_right _ (by simpa only [Category.assoc] using ha)
    (IsPullback.of_hasPullback U.hom f).flip
  rw [hsnd, hb]
  exact (IsPullback.of_hasPullback W.hom f').flip.paste_horiz h_cart

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified chart-square comparison preserves the projection to the
original étale chart. -/
theorem smallEtalePullbackSquare_hom_app_fst_fst
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g) (U : Y.Etale) :
    ((smallEtalePullbackSquare f g f' g' h_cart).hom.app U).left ≫
        pullback.fst ((smallEtalePullback f).obj U).hom g' ≫ pullback.fst U.hom f =
      pullback.fst ((smallEtalePullback g).obj U).hom f' ≫ pullback.fst U.hom g := by
  have hcongr : ∀ (p q : X' ⟶ Y) (e : p = q),
      ((eqToHom (congrArg smallEtalePullback e)).app U).left ≫
        pullback.fst U.hom q = pullback.fst U.hom p := by
    intro p q e
    subst q
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _
  change
    (((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f' g).inv.app U).left ≫
      ((eqToHom (congrArg smallEtalePullback h_cart.w.symm)).app U).left ≫
      ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g' f).hom.app U).left) ≫
      pullback.fst (pullback.snd U.hom f) g' ≫ pullback.fst U.hom f =
    pullback.fst (pullback.snd U.hom g) f' ≫ pullback.fst U.hom g
  simp only [Category.assoc]
  rw [smallEtalePullback_comp_fst_fst, hcongr _ _ h_cart.w.symm]
  have hid :
      ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f' g).inv.app U).left ≫
        ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f' g).hom.app U).left =
      𝟙 _ := by
    change (((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f' g).inv.app U) ≫
      ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f' g).hom.app U)).left = _
    rw [Iso.inv_hom_id_app]
    rfl
  have h := congrArg (fun k ↦
    ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f' g).inv.app U).left ≫ k)
    (smallEtalePullback_comp_fst_fst f' g U)
  simpa only [← Category.assoc, hid, Category.id_comp] using h.symm

set_option backward.isDefEq.respectTransparency false in
/-- A genuine chart arrow into `g* U` gives the cartesian square for the explicit
arrow used in the ordinary mate's section formula. -/
theorem smallEtalePullbackSquare_isPullback_map
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g)
    (U : Y.Etale) (W : Y'.Etale) (j : W ⟶ (smallEtalePullback g).obj U) :
    IsPullback
      ((((smallEtalePullback f').map j ≫
          (smallEtalePullbackSquare f g f' g' h_cart).hom.app U).left ≫
        pullback.fst ((smallEtalePullback f).obj U).hom g'))
      (pullback.fst W.hom f') (pullback.fst U.hom f)
      (j.left ≫ pullback.fst U.hom g) := by
  apply smallEtalePullback_isPullback_of_baseChange f g f' g' h_cart U W
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ g) j.w
  · change (((smallEtalePullback f').map j).left ≫
        ((smallEtalePullbackSquare f g f' g' h_cart).hom.app U).left) ≫ _ ≫ _ = _
    have hfst : ((smallEtalePullback f').map j).left ≫
        pullback.fst ((smallEtalePullback g).obj U).hom f' =
        pullback.fst W.hom f' ≫ j.left := pullback.lift_fst _ _ _
    rw [Category.assoc, smallEtalePullbackSquare_hom_app_fst_fst,
      ← Category.assoc, hfst, Category.assoc]

/-- Small-étale base change is representably flat independently of the
site-morphism interface. -/
instance smallEtalePullback_representablyFlat (f : T ⟶ S) :
    RepresentablyFlat (smallEtalePullback f) := by
  letI : PreservesFiniteLimits (smallEtalePullback f) :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback @Etale ⊤ f))
  exact flat_of_preservesFiniteLimits _

set_option backward.isDefEq.respectTransparency false in
/-- Base change is continuous for the small etale topologies. -/
@[stacks 021I]
instance smallEtalePullback_isContinuous (f : T ⟶ S) :
    Functor.IsContinuous (smallEtalePullback f) S.smallEtaleTopology
      T.smallEtaleTopology := by
  have : PreservesFiniteLimits (smallEtalePullback f) :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback @Etale ⊤ f))
  have : RepresentablyFlat (smallEtalePullback f) := flat_of_preservesFiniteLimits _
  rw [Functor.isContinuous_iff_coverPreserving]
  constructor
  intro U R hR
  obtain ⟨𝒰, hOver, hEtale, hle⟩ :=
    (mem_smallGrothendieckTopology U R).mp hR
  let V (i : 𝒰.I₀) : S.Etale := (𝒰.X i).asOverProp S (hEtale i)
  let g (i : 𝒰.I₀) : V i ⟶ U := (𝒰.f i).asOverProp S
  have hsq (i : 𝒰.I₀) : IsPullback
      (pullback.fst (V i).hom f)
      ((smallEtalePullback f).map (g i)).left
      (𝒰.f i) (pullback.fst U.hom f) := by
    have hfst : ((smallEtalePullback f).map (g i)).left ≫
        pullback.fst U.hom f = pullback.fst (V i).hom f ≫ 𝒰.f i :=
      pullback.lift_fst _ _ _
    have hsnd : ((smallEtalePullback f).map (g i)).left ≫
        pullback.snd U.hom f = pullback.snd (V i).hom f :=
      pullback.lift_snd _ _ _
    apply IsPullback.of_bot _ hfst.symm (IsPullback.of_hasPullback U.hom f)
    rw [hsnd]
    have hg : 𝒰.f i ≫ U.hom = (V i).hom := comp_over (𝒰.f i) S
    rw [hg]
    exact IsPullback.of_hasPullback (V i).hom f
  have hcover : Sieve.ofArrows (fun i ↦ (smallEtalePullback f).obj (V i))
      (fun i ↦ (smallEtalePullback f).map (g i)) ∈ T.smallEtaleTopology _ := by
    rw [ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    intro x
    obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (pullback.fst U.hom f x)
    obtain ⟨z, _, hz⟩ := exists_preimage_of_isPullback (hsq i) y x hy
    exact Set.mem_iUnion.mpr ⟨i, z, hz⟩
  apply T.smallEtaleTopology.superset_covering _ hcover
  apply Sieve.giGenerate.gc.le_iff_le.mpr
  intro W k hk
  obtain ⟨i⟩ := hk
  exact Sieve.image_mem_functorPushforward _ _ (hle _ _ ⟨i⟩)

/-- The direct image of Type-valued sheaves along small etale base change. -/
noncomputable def smallEtaleDirectImage (f : T ⟶ S) :
    Sheaf T.smallEtaleTopology (Type v) ⥤ Sheaf S.smallEtaleTopology (Type v) :=
  (smallEtalePullback f).sheafPushforwardContinuous
    (Type v) S.smallEtaleTopology T.smallEtaleTopology

/-- Small etale base change presents a morphism of sites. -/
@[stacks 021I]
instance smallEtalePullback_isMorphismOfSites (f : T ⟶ S) :
    IsMorphismOfSites S.smallEtaleTopology T.smallEtaleTopology
      (smallEtalePullback f) := IsMorphismOfSites.mk' _ _ _

/-- Pullback of coefficient-valued sheaves on small etale sites is left adjoint to
continuous direct image. -/
noncomputable def smallEtalePullback_sheafAdjunction (f : T ⟶ S)
    (A : Type v) [Category.{w} A] [HasWeakSheafify T.smallEtaleTopology A]
    [∀ P : S.Etaleᵒᵖ ⥤ A, (smallEtalePullback f).op.HasLeftKanExtension P] :
    (smallEtalePullback f).sheafPullback A S.smallEtaleTopology T.smallEtaleTopology ⊣
      (smallEtalePullback f).sheafPushforwardContinuous
        A S.smallEtaleTopology T.smallEtaleTopology :=
  Functor.sheafAdjunctionContinuous
    (smallEtalePullback f) A S.smallEtaleTopology T.smallEtaleTopology

/-- Sheaf pullback along small etale base change preserves finite limits. -/
instance smallEtalePullback_sheafPullback_preservesFiniteLimits (f : T ⟶ S)
    [HasSheafify T.smallEtaleTopology (Type (u + 1))] :
    PreservesFiniteLimits
      ((smallEtalePullback f).sheafPullback (Type (u + 1))
        S.smallEtaleTopology T.smallEtaleTopology) := sorry

/-- Étale inverse image along a flat, locally finitely presented morphism with
geometrically reduced fibres preserves arbitrary products. -/
instance smallEtalePullback_sheafPullback_preservesProducts
    {X S : Scheme.{u}} (f : X ⟶ S)
    [Flat f] [LocallyOfFinitePresentation f] [GeometricallyReduced f]
    [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
    [∀ P : S.Etaleᵒᵖ ⥤ Type (u + 1),
      (smallEtalePullback f).op.HasLeftKanExtension P]
    {J : Type (u + 1)} :
    PreservesLimitsOfShape (Discrete J)
      ((smallEtalePullback f).sheafPullback (Type (u + 1))
        S.smallEtaleTopology X.smallEtaleTopology) := sorry

end AlgebraicGeometry.Scheme
