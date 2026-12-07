module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.AffineOpen.FiniteSet
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Comparison
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Action
public import ReasLib.AlgebraicGeometry.GroupoidScheme.QuotientSheaf.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiAffine.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Radicial
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Subcanonical
public import ReasLib.CategoryTheory.Monoidal.Cartesian.FreeAction

/-!
# Free finite locally free action quotients

A free action of a finite locally free group scheme has representable fppf quotient,
which is an fppf torsor, under geometric alternatives on the structure morphism,
open embeddings of the object scheme, or radiciality of the group scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open scoped CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The structure morphism is affine, quasi-affine, projective, or quasi-projective,
the object scheme admits an open immersion into an affine scheme or into `Proj 𝒜`,
or the group scheme is radicial. -/
def hasAffineOrbitSourceCondition {S : Scheme.{u}} (G : Grp (Over S))
    (X : GroupScheme.Action G) : Prop :=
  IsAffineHom X.X.hom ∨
    QuasiAffineHom X.X.hom ∨
    Projective X.X.hom ∨
    QuasiProjective X.X.hom ∨
    (∃ (Y : Scheme.{u}) (i : X.X.left ⟶ Y), IsAffine Y ∧ IsOpenImmersion i) ∨
    (∃ (A : Type u) (σ : Type u) (_ : CommRing A) (_ : SetLike σ A)
      (_ : AddSubgroupClass σ A) (𝒜 : ℕ → σ) (_ : GradedRing 𝒜)
      (i : X.X.left ⟶ Proj 𝒜), IsOpenImmersion i) ∨
    Radicial G.X.hom

/-- The affine-orbit condition is equivalent to its seven geometric alternatives. -/
theorem hasAffineOrbitSourceCondition_iff {S : Scheme.{u}} (G : Grp (Over S))
    (X : GroupScheme.Action G) :
    hasAffineOrbitSourceCondition G X ↔
      IsAffineHom X.X.hom ∨
        QuasiAffineHom X.X.hom ∨
        Projective X.X.hom ∨
        QuasiProjective X.X.hom ∨
        (∃ (Y : Scheme.{u}) (i : X.X.left ⟶ Y), IsAffine Y ∧ IsOpenImmersion i) ∨
        (∃ (A : Type u) (σ : Type u) (_ : CommRing A) (_ : SetLike σ A)
          (_ : AddSubgroupClass σ A) (𝒜 : ℕ → σ) (_ : GradedRing 𝒜)
          (i : X.X.left ⟶ Proj 𝒜), IsOpenImmersion i) ∨
        Radicial G.X.hom := by
  rfl

/-- A free action of a group scheme yields an equivalence relation on the action groupoid. -/
instance instIsEquivalenceRelation_ofAction {S : Scheme.{u}}
    (G : Grp (Over S)) (X : GroupScheme.Action G) [Mod.IsFree X] :
    IsEquivalenceRelation (ofAction G X).t (ofAction G X).s := by
  change IsEquivalenceRelation (actionTarget G X) (actionSource G X)
  refine ⟨⟨{
    right_cancellation := ?_
    r := actionIdentity G X
    reflexivity₁ := ofActionUnitTarget G X
    reflexivity₂ := ofActionUnitSource G X
    s := actionInverse G X
    symmetry₁ := ofActionInvTarget G X
    symmetry₂ := ofActionInvSource G X
    c := pullback.cone (actionSource G X) (actionTarget G X)
    isLimit := pullback.isLimit (actionSource G X) (actionTarget G X)
    t := actionComposition G X
    transitivity₁ := ofActionCompTarget G X
    transitivity₂ := ofActionCompSource G X
  }⟩⟩
  intro T f g ht hs
  change f ≫ CartesianMonoidalCategory.snd G.X X.X =
    g ≫ CartesianMonoidalCategory.snd G.X X.X at hs
  apply CartesianMonoidalCategory.hom_ext
  · apply IsCancelSMul.right_cancel
      (f ≫ CartesianMonoidalCategory.fst G.X X.X)
      (g ≫ CartesianMonoidalCategory.fst G.X X.X)
      (f ≫ CartesianMonoidalCategory.snd G.X X.X)
    have ht' : (f ≫ CartesianMonoidalCategory.fst G.X X.X) •
        (f ≫ CartesianMonoidalCategory.snd G.X X.X) =
      (g ≫ CartesianMonoidalCategory.fst G.X X.X) •
        (g ≫ CartesianMonoidalCategory.snd G.X X.X) := by
      change CartesianMonoidalCategory.lift
          (f ≫ CartesianMonoidalCategory.fst G.X X.X)
          (f ≫ CartesianMonoidalCategory.snd G.X X.X) ≫ actionTarget G X =
        CartesianMonoidalCategory.lift
          (g ≫ CartesianMonoidalCategory.fst G.X X.X)
          (g ≫ CartesianMonoidalCategory.snd G.X X.X) ≫ actionTarget G X
      rw [CartesianMonoidalCategory.lift_comp_fst_snd,
        CartesianMonoidalCategory.lift_comp_fst_snd]
      exact ht
    rwa [hs] at ht' ⊢
  · exact hs

/-- Finite local freeness of `G → S` implies finite local freeness of the action-groupoid
source. -/
instance instIsFiniteLocallyFree_ofAction_s {S : Scheme.{u}}
    (G : Grp (Over S)) (X : GroupScheme.Action G) [IsFiniteLocallyFree G.X.hom] :
    IsFiniteLocallyFree (ofAction G X).s.left := by
  change IsFiniteLocallyFree (pullback.snd G.X.hom X.X.hom)
  exact IsFiniteLocallyFree.pullback_snd _ _ inferInstance

/-- Finite local freeness of `G → S` implies finite local freeness of the action-groupoid
target. -/
instance instIsFiniteLocallyFree_ofAction_t {S : Scheme.{u}}
    (G : Grp (Over S)) (X : GroupScheme.Action G) [IsFiniteLocallyFree G.X.hom] :
    IsFiniteLocallyFree (ofAction G X).t.left := by
  change IsFiniteLocallyFree (actionTarget G X).left
  let i := actionInverse G X
  have hi : i ≫ i = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · calc
        (i ≫ i) ≫ CartesianMonoidalCategory.fst G.X X.X =
            (i ≫ CartesianMonoidalCategory.fst G.X X.X)⁻¹ := by
          simp [i, actionInverse, Category.assoc, CategoryTheory.Hom.inv_def]
        _ = ((CartesianMonoidalCategory.fst G.X X.X)⁻¹)⁻¹ := by
          congr 1
          simp [i, actionInverse, CategoryTheory.Hom.inv_def]
        _ = (𝟙 _) ≫ CartesianMonoidalCategory.fst G.X X.X := by simp
    · change (actionInverse G X ≫ actionInverse G X) ≫ actionSource G X =
        (𝟙 _) ≫ actionSource G X
      rw [Category.assoc, ofActionInvSource, ofActionInvTarget, Category.id_comp]
  letI : IsIso i := ⟨⟨i, hi, hi⟩⟩
  letI : IsIso i.left := (Over.forget S).map_isIso i
  letI : IsFiniteLocallyFree (actionSource G X).left :=
    instIsFiniteLocallyFree_ofAction_s G X
  have ht : i.left ≫ (actionSource G X).left = (actionTarget G X).left :=
    congrArg (fun f ↦ f.left) (ofActionInvSource G X)
  have sq : IsPullback i.left (actionTarget G X).left
      (actionSource G X).left (𝟙 X.X.left) :=
    IsPullback.of_horiz_isIso ⟨by simpa using ht⟩
  exact MorphismProperty.of_isPullback (P := @IsFiniteLocallyFree) sq inferInstance

/-- For a free finite locally free action, the seven geometric alternatives imply that
every nonempty closed subset meets an orbit contained in an affine open. -/
theorem hasAffineOrbitClosedPoint_ofAction {S : Scheme.{u}}
    (G : Grp (Over S)) (X : GroupScheme.Action G)
    [IsFiniteLocallyFree G.X.hom] [Mod.IsFree X]
    (h : hasAffineOrbitSourceCondition G X) :
    HasAffineOrbitClosedPoint (ofAction G X) := by
  apply hasAffineOrbitClosedPoint_of_forall
  intro u
  let E := (ofAction G X).orbit u
  have hE : E.Finite := by
    letI : IsFinite (ofAction G X).s.left :=
      IsFiniteLocallyFree.isFinite inferInstance
    exact ((ofAction G X).s.left.finite_preimage_singleton u).image _
  have hbase : ∀ v ∈ E, X.X.hom v = X.X.hom u := by
    rintro v ⟨r, hr, rfl⟩
    have ht := congrArg (fun f : (ofAction G X).R.left ⟶ S ↦ f r)
      (ofAction G X).t.w
    have hs := congrArg (fun f : (ofAction G X).R.left ⟶ S ↦ f r)
      (ofAction G X).s.w
    change (ofAction G X).s.left r = u at hr
    change X.X.hom ((ofAction G X).t.left r) = (ofAction G X).R.hom r at ht
    change X.X.hom ((ofAction G X).s.left r) = (ofAction G X).R.hom r at hs
    rw [hr] at hs
    exact ht.trans hs.symm
  have hrelative
      (hr : IsAffineHom X.X.hom ∨ QuasiAffineHom X.X.hom ∨
        Projective X.X.hom ∨ QuasiProjective X.X.hom) :
      ∃ W : X.X.left.affineOpens, E ⊆ (W : Set X.X.left) := by
    obtain ⟨U, hU, hu, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := S) (U := ⊤) (x := X.X.hom u) trivial
    let V := X.X.hom ⁻¹ᵁ U
    have hEV : E ⊆ (V : Set X.X.left) := fun v hv ↦ by
      change X.X.hom v ∈ U
      rwa [hbase v hv]
    have hEVfinite : (V.ι ⁻¹' E).Finite :=
      hE.preimage V.ι.isOpenEmbedding.injective.injOn
    obtain ⟨W, hW⟩ : ∃ W : V.toScheme.affineOpens,
        V.ι ⁻¹' E ⊆ (W : Set V.toScheme) := by
      rcases hr with hr | hr | hr | hr
      · letI := hr
        letI : IsAffine U.toScheme := hU
        haveI : IsAffine V.toScheme := hU.preimage X.X.hom
        exact ⟨⟨⊤, isAffineOpen_top _⟩, fun _ _ ↦ trivial⟩
      · letI : V.toScheme.IsQuasiAffine := hr ⟨U, hU⟩
        exact Scheme.exists_affineOpen_containing_finiteSet_of_isQuasiAffine _ hEVfinite
      · have hq := hr.toQuasiProjective
        obtain ⟨L, hL⟩ := hq.exists_relativelyAmple
        exact Scheme.exists_affineOpen_containing_finiteSet_of_hasAmpleInvertibleModule
          ⟨restrictToBasePreimage X.X.hom L U, hL.isAmpleOnAffinePreimage ⟨U, hU⟩⟩
          _ hEVfinite
      · obtain ⟨L, hL⟩ := hr.exists_relativelyAmple
        exact Scheme.exists_affineOpen_containing_finiteSet_of_hasAmpleInvertibleModule
          ⟨restrictToBasePreimage X.X.hom L U, hL.isAmpleOnAffinePreimage ⟨U, hU⟩⟩
          _ hEVfinite
    refine ⟨⟨V.ι ''ᵁ W.1, W.2.image_of_isOpenImmersion V.ι⟩, ?_⟩
    intro v hv
    exact ⟨⟨v, hEV hv⟩, hW hv, rfl⟩
  rcases h with h | h | h | h | h | h | h
  · exact hrelative (Or.inl h)
  · exact hrelative (Or.inr (Or.inl h))
  · exact hrelative (Or.inr (Or.inr (Or.inl h)))
  · exact hrelative (Or.inr (Or.inr (Or.inr h)))
  · obtain ⟨Y, i, hY, hi⟩ := h
    letI := hY
    letI := hi
    exact Scheme.exists_affineOpen_containing_finiteSet_of_isImmersion_to_isAffine i E hE
  · obtain ⟨A, σ, hA, hσ, hσ', 𝒜, h𝒜, i, hi⟩ := h
    letI := hA
    letI := hσ
    letI := hσ'
    letI := h𝒜
    letI := hi
    exact Scheme.exists_affineOpen_containing_finiteSet_of_isImmersion_to_Proj 𝒜 i E hE
  · letI := h
    haveI : UniversallyInjective (ofAction G X).s.left :=
      MorphismProperty.pullback_snd G.X.hom X.X.hom h
    obtain ⟨W, hW, huW, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := X.X.left) (U := ⊤) (x := u) trivial
    refine ⟨⟨W, hW⟩, ?_⟩
    rintro v ⟨r, hr, rfl⟩
    have hs : (ofAction G X).s.left ((actionIdentity G X).left u) = u := by
      exact congrArg (fun f : X.X.left ⟶ X.X.left ↦ f u)
        (congrArg (fun f ↦ f.left) (ofActionUnitSource G X))
    have ht : (ofAction G X).t.left ((actionIdentity G X).left u) = u := by
      exact congrArg (fun f : X.X.left ⟶ X.X.left ↦ f u)
        (congrArg (fun f ↦ f.left) (ofActionUnitTarget G X))
    have heq : r = (actionIdentity G X).left u :=
      (ofAction G X).s.left.injective (hr.trans hs.symm)
    change (ofAction G X).t.left r ∈ W
    rw [heq, ht]
    exact huW

/-- The fppf quotient of a free finite locally free action is representable under the
seven geometric alternatives. -/
theorem hasRepresentableQuotient_ofAction_fppf {S : Scheme.{u}}
    (G : Grp (Over S)) (X : GroupScheme.Action G)
    [IsFiniteLocallyFree G.X.hom] [Mod.IsFree X]
    (h : hasAffineOrbitSourceCondition G X) :
    HasRepresentableQuotient StandardTopology.fppf (ofAction G X) := by
  letI := hasAffineOrbitClosedPoint_ofAction G X h
  exact hasRepresentableQuotient_fppf (ofAction G X)

/-- An affine structure morphism yields a representable fppf quotient of a free finite
locally free action. -/
instance instHasRepresentableQuotient_ofAction_isAffineHom {S : Scheme.{u}}
    (G : Grp (Over S)) (X : GroupScheme.Action G)
    [IsFiniteLocallyFree G.X.hom] [Mod.IsFree X] [IsAffineHom X.X.hom] :
    HasRepresentableQuotient StandardTopology.fppf (ofAction G X) := by
  exact hasRepresentableQuotient_ofAction_fppf G X (Or.inl inferInstance)

/-- A projective structure morphism yields a representable fppf quotient of a free finite
locally free action. -/
instance instHasRepresentableQuotient_ofAction_projective {S : Scheme.{u}}
    (G : Grp (Over S)) (X : GroupScheme.Action G)
    [IsFiniteLocallyFree G.X.hom] [Mod.IsFree X] [Projective X.X.hom] :
    HasRepresentableQuotient StandardTopology.fppf (ofAction G X) := by
  exact hasRepresentableQuotient_ofAction_fppf G X
    (Or.inr (Or.inr (Or.inl inferInstance)))

/-- A quasi-projective structure morphism yields a representable fppf quotient of a free
finite locally free action. -/
instance instHasRepresentableQuotient_ofAction_quasiProjective {S : Scheme.{u}}
    (G : Grp (Over S)) (X : GroupScheme.Action G)
    [IsFiniteLocallyFree G.X.hom] [Mod.IsFree X] [QuasiProjective X.X.hom] :
    HasRepresentableQuotient StandardTopology.fppf (ofAction G X) := by
  exact hasRepresentableQuotient_ofAction_fppf G X
    (Or.inr (Or.inr (Or.inr (Or.inl inferInstance))))

/-- A radicial finite locally free group scheme yields a representable fppf quotient of a
free action. -/
instance instHasRepresentableQuotient_ofAction_radicial {S : Scheme.{u}}
    (G : Grp (Over S)) (X : GroupScheme.Action G)
    [IsFiniteLocallyFree G.X.hom] [Mod.IsFree X] [Radicial G.X.hom] :
    HasRepresentableQuotient StandardTopology.fppf (ofAction G X) := by
  exact hasRepresentableQuotient_ofAction_fppf G X
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr inferInstance))))))

/-- A quasi-affine structure morphism yields a representable fppf quotient of a free finite
locally free action. -/
theorem hasRepresentableQuotient_ofAction_of_quasiAffineHom {S : Scheme.{u}}
    (G : Grp (Over S)) (X : GroupScheme.Action G)
    [IsFiniteLocallyFree G.X.hom] [Mod.IsFree X]
    (h : QuasiAffineHom X.X.hom) :
    HasRepresentableQuotient StandardTopology.fppf (ofAction G X) := by
  exact hasRepresentableQuotient_ofAction_fppf G X (Or.inr (Or.inl h))

/-- An open immersion into an affine scheme yields a representable fppf quotient of a free
finite locally free action. -/
theorem hasRepresentableQuotient_ofAction_of_openImmersion_isAffine {S : Scheme.{u}}
    (G : Grp (Over S)) (X : GroupScheme.Action G)
    [IsFiniteLocallyFree G.X.hom] [Mod.IsFree X]
    {Y : Scheme.{u}} (i : X.X.left ⟶ Y) [IsAffine Y] [IsOpenImmersion i] :
    HasRepresentableQuotient StandardTopology.fppf (ofAction G X) := by
  exact hasRepresentableQuotient_ofAction_fppf G X
    (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨Y, i, inferInstance, inferInstance⟩)))))

/-- An open immersion into `Proj 𝒜` yields a representable fppf quotient of a free finite
locally free action. -/
theorem hasRepresentableQuotient_ofAction_of_openImmersion_proj {S : Scheme.{u}}
    (G : Grp (Over S)) (X : GroupScheme.Action G)
    [IsFiniteLocallyFree G.X.hom] [Mod.IsFree X]
    {A : Type u} {σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (i : X.X.left ⟶ Proj 𝒜) [IsOpenImmersion i] :
    HasRepresentableQuotient StandardTopology.fppf (ofAction G X) := by
  exact hasRepresentableQuotient_ofAction_fppf G X
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨A, σ, inferInstance, inferInstance, inferInstance, 𝒜,
        inferInstance, i, inferInstance⟩))))))

/-- A free finite locally free action satisfying the seven geometric alternatives admits
a scheme quotient with a finite locally free quotient map, a kernel-pair identification,
an identification of its fppf quotient sheaf, and fppf local surjectivity. -/
theorem exists_fppfTorsor_ofAction {S : Scheme.{u}}
    (G : Grp (Over S)) (X : GroupScheme.Action G)
    [IsFiniteLocallyFree G.X.hom] [Mod.IsFree X]
    (h : hasAffineOrbitSourceCondition G X) :
    ∃ (M : Over S) (q : X.X ⟶ M)
      (h_eq : (ofAction G X).toPreRelation.t ≫ q =
        (ofAction G X).toPreRelation.s ≫ q),
      IsFiniteLocallyFree q.left ∧
        IsIso (@Scheme.PreRelation.quotientSheafDesc _ _ _
          (ofAction G X).toPreRelation (StandardTopology.fppf.overTopology S)
          (StandardTopology.overTopologySubcanonical StandardTopology.fppf S) q h_eq) ∧
          IsIso ((ofAction G X).toPreRelation.kernelPairLift q h_eq) ∧
            Sheaf.IsLocallySurjective
              ((@GrothendieckTopology.uliftYoneda.{u + 1} (Over S) _
                  (StandardTopology.fppf.overTopology S)
                  (StandardTopology.overTopologySubcanonical StandardTopology.fppf S)).map q) := by
  let J := StandardTopology.fppf.overTopology S
  letI : J.Subcanonical := StandardTopology.overTopologySubcanonical StandardTopology.fppf S
  let P := (ofAction G X).toPreRelation
  letI := hasAffineOrbitClosedPoint_ofAction G X h
  obtain ⟨M, q, h_eq, hq, hker, hquot⟩ :=
    exists_finiteLocallyFree_fppfQuotient (ofAction G X)
  letI := hquot
  have hlocal : Sheaf.IsLocallySurjective (P.quotientMap J) := by
    let π := Functor.whiskerRight P.quotientMk uliftFunctor.{u + 1, u}
    haveI hπ : Presheaf.IsLocallySurjective J π := by
      apply Presheaf.isLocallySurjective_of_surjective
      intro T z
      rcases z with ⟨z⟩
      refine Quot.inductionOn z ?_
      intro a
      exact ⟨ULift.up a, rfl⟩
    have he : (P.quotientMap J).hom =
        π ≫ toSheafify J (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u}) := by
      apply NatTrans.ext
      funext T
      apply ConcreteCategory.hom_ext
      intro a
      rcases a with ⟨a⟩
      exact P.quotientMap_app J a
    change Presheaf.IsLocallySurjective J (P.quotientMap J).hom
    rw [he]
    haveI hunit : Presheaf.IsLocallySurjective J
        (toSheafify J (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u})) :=
      Presheaf.isLocallySurjective_toSheafify' J _
    exact @Presheaf.isLocallySurjective_comp _ _ J _ _ _ _ _ _ _ _ _ π
      (toSheafify J (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u})) hπ hunit
  letI := hlocal
  have hqLocal : Sheaf.IsLocallySurjective (J.uliftYoneda.{u + 1}.map q) := by
    rw [← P.quotientSheafDesc_quotientMap J q h_eq]
    exact Sheaf.isLocallySurjective_comp _ _
  exact ⟨M, q, h_eq, hq, hquot, hker, hqLocal⟩

end AlgebraicGeometry.GroupoidScheme
