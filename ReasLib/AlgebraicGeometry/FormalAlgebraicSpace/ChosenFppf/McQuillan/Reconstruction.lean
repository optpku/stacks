module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.McQuillan
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.GlobalSections
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.FullSiteTransport
public import ReasLib.AlgebraicGeometry.FormalSpectrum.ChosenFppf
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffinePresentation
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.McQuillan

/-!
# Reconstruction from inverse limits of affine sections
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite
open AlgebraicGeometry.AffineFormalAlgebraicSpace

noncomputable section

universe u v w t

namespace AlgebraicGeometry

/-- Surjectivity of compatible-family projections is surjectivity of each evaluation homomorphism. -/
theorem surjective_eval_limitGlobalSections {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier} {Λ : Type (max u v)} [Preorder Λ]
    (D : Λ ⥤ 𝒮.bigAffineSite S) (hlim : IsSurjectiveLimitGlobalSections D)
    (i : Λ) : Function.Surjective (limitGlobalSections.eval D i) := by
  intro x
  obtain ⟨s, hs, hx⟩ := hlim i x
  exact ⟨⟨s, hs⟩, hx⟩

/-- Restricting a compatible family along a functor retains surjectivity at
all selected stages. No cofinality or nonemptiness is needed. -/
theorem Scheme.GlobalSections.IsSurjectiveLimit.whisker
    {J : Type v} [Category.{w} J] {K : Type t} [Category K]
    {D : J ⥤ Scheme.{u}} (h : Scheme.GlobalSections.IsSurjectiveLimit D)
    (q : K ⥤ J) : Scheme.GlobalSections.IsSurjectiveLimit (q ⋙ D) := by
  intro i x
  obtain ⟨s, hs, hx⟩ := h (q.obj i) x
  exact ⟨fun j ↦ s (q.obj j), fun f ↦ hs (q.map f), hx⟩

set_option maxHeartbeats 1000000 in
/-- A small surjective presentation gives the chosen McQuillan predicate.
The index is raised by `ULift`; every section and transition is retained. -/
theorem IsMcQuillan.of_small_colimit
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    {Λ : Type u} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    (D : Λ ⥤ 𝒮.bigAffineSite S)
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (hX : IsCoequalizerOfRepresentables X)
    (hD : IsDirectedAffineThickeningColimit D X)
    (hlim : Scheme.GlobalSections.IsSurjectiveLimit (D ⋙ 𝒮.bigAffineToScheme S)) :
    IsMcQuillan X := by
  letI : IsDirected (ULift.{max u v} Λ) (· ≤ ·) := ⟨fun i j ↦ by
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i.down j.down
    exact ⟨⟨k⟩, hik, hjk⟩⟩
  exact { toIsAffineFormalAlgebraicSpace :=
            IsAffineFormalAlgebraicSpace.of_small_colimit D X hX hD
          exists_surjective_limit_colimit := by
            let e : ULift.{max u v} Λ ≃o Λ := ULift.orderIso
            let q := e.equivalence.functor
            have hlim' : Scheme.GlobalSections.IsSurjectiveLimit
                (q ⋙ D ⋙ 𝒮.bigAffineToScheme S) := hlim.whisker q
            exact ⟨ULift.{max u v} Λ, inferInstance, inferInstance, q ⋙ D,
              hD.reindex e, hlim'⟩ }

set_option backward.isDefEq.respectTransparency false in
/-- Shrinking a full-site McQuillan presentation retains surjectivity: the
small presentation is a subdiagram, and compatible sections restrict to it. -/
theorem IsMcQuillan.exists_small_full_surjective
    {S : Scheme.{u}} (X : Sheaf (full.bigTopology S) (Type (u + 1)))
    (hX : IsMcQuillan (𝒮 := full.{u}) (S := S) X) :
    ∃ (K : Type u) (_ : Preorder K) (_ : IsDirected K (· ≤ ·))
      (D' : K ⥤ full.bigAffineSite S),
      IsDirectedAffineThickeningColimit D' X ∧
        Scheme.GlobalSections.IsSurjectiveLimit (D' ⋙ full.bigAffineToScheme S) := by
  classical
  obtain ⟨Λ, hΛ, hdir, D, hD, hlim⟩ := hX.exists_surjective_limit_colimit
  letI := hΛ
  letI := hdir
  letI := hD.1
  obtain ⟨c, ⟨hc⟩, ⟨e⟩⟩ := hD.2.2
  let A := D ⋙ full.bigAffineInclusion S ⋙
    (full.bigTopology S).sheafifiedRepresentableFunctor
  let cX : Cocone A := c.extend e.inv
  have hcX : IsColimit cX := hc.extendIso e.inv
  obtain ⟨U, R, π, σ, hπ, hσ⟩ :=
    hX.toIsAffineFormalAlgebraicSpace.toIsCoequalizerOfRepresentables.exists_presentation
  obtain ⟨I, stage, hepi⟩ := DirectedComparison.exists_small_jointly_epimorphic_stages
    A cX hcX U π hπ
  obtain ⟨K, hK, hdirK, hnK, q, hdom⟩ :=
    DirectedComparison.exists_small_directed_domination stage
  letI := hK
  letI := hdirK
  letI := hnK
  let D' := q ⋙ D
  let c' : Cocone (q ⋙ A) := cX.whisker q
  have hmonoA : ∀ {i j : Λ} (f : i ⟶ j), Mono (A.map f) := by
    intro i j f
    haveI hclosed : IsClosedImmersion ((D.map f).hom.left) :=
      (hD.2.1 f).toIsClosedImmersion
    haveI : SurjectiveOnStalks ((D.map f).hom.left) := hclosed.toSurjectiveOnStalks
    have hm : Mono ((D.map f).hom.left) :=
      SurjectiveOnStalks.mono_of_injective (f := (D.map f).hom.left)
        (IsClosedImmersion.isClosedEmbedding (D.map f).hom.left).injective
    haveI : Mono ((D.map f).hom) := (Over.forget S).mono_of_mono_map hm
    change Mono ((full.bigTopology S).sheafifiedRepresentableFunctor.map (D.map f).hom)
    infer_instance
  have hmono (k : K) : Mono (c'.ι.app k) :=
    DirectedComparison.mono_stage_of_isColimit (full.bigTopology S) A cX hcX hmonoA (q.obj k)
  have hepi' : ∀ (Z : Sheaf (full.bigTopology S) (Type (u + 1))) (a b : c'.pt ⟶ Z),
      (∀ k, c'.ι.app k ≫ a = c'.ι.app k ≫ b) → a = b := by
    intro Z a b hab
    apply hepi Z a b
    intro i
    obtain ⟨k, hik⟩ := hdom i
    let f : stage i ⟶ q.obj k := homOfLE hik
    calc
      cX.ι.app (stage i) ≫ a = A.map f ≫ (cX.ι.app (q.obj k) ≫ a) := by
        rw [← Category.assoc, cX.w f]
      _ = A.map f ≫ (cX.ι.app (q.obj k) ≫ b) :=
        congrArg (fun t ↦ A.map f ≫ t) (hab k)
      _ = cX.ι.app (stage i) ≫ b := by rw [← Category.assoc, cX.w f]
  have hc' : IsColimit c' := DirectedComparison.isColimitOfJointlyEpimorphicMono
    (full.bigTopology S) (q ⋙ A) c' hmono hepi'
  exact ⟨K, hK, hdirK, D',
    ⟨hnK, fun f ↦ hD.2.1 (q.map f), c', ⟨hc'⟩, ⟨Iso.refl X⟩⟩,
    (show Scheme.GlobalSections.IsSurjectiveLimit (D ⋙ full.bigAffineToScheme S) from hlim).whisker q⟩

namespace ChosenBigFppfSite.DirectedComparison

set_option backward.isDefEq.respectTransparency false in
private theorem mcq_local_colimit_iff_sheaf_colimit
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    {K : Type t} [Category K] (D : K ⥤ Sheaf J (Type w))
    [HasColimit (D ⋙ sheafToPresheaf J (Type w))] (X : Sheaf J (Type w)) :
    (∃ (c : Cocone (D ⋙ sheafToPresheaf J (Type w))) (η : c.pt ⟶ X.obj),
      Nonempty (IsColimit c) ∧ Presheaf.IsLocallySurjective J η ∧
        Presheaf.IsLocallyInjective J η) ↔
    ∃ (c : Cocone D), Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := by
  constructor
  · rintro ⟨c, η, ⟨hc⟩, hsurj, hinj⟩
    letI : Presheaf.IsLocallySurjective J η := hsurj
    letI : Presheaf.IsLocallyInjective J η := hinj
    let f : (Sheaf.sheafifyCocone c).pt ⟶ X := ⟨sheafifyLift J η X.property⟩
    have hfac : toSheafify J c.pt ≫ f.hom = η :=
      toSheafify_sheafifyLift J η X.property
    haveI : Sheaf.IsLocallyInjective f :=
      Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac
        J η hfac
    haveI : Sheaf.IsLocallySurjective f :=
      Presheaf.isLocallySurjective_of_isLocallySurjective_fac J hfac
    haveI : IsIso f := (Sheaf.isLocallyBijective_iff_isIso f).1
      ⟨inferInstance, inferInstance⟩
    exact ⟨Sheaf.sheafifyCocone c, ⟨Sheaf.isColimitSheafifyCocone c hc⟩,
      ⟨(asIso f).symm⟩⟩
  · rintro ⟨d, ⟨hd⟩, ⟨e⟩⟩
    let c := colimit.cocone (D ⋙ sheafToPresheaf J (Type w))
    let hc := colimit.isColimit (D ⋙ sheafToPresheaf J (Type w))
    let i := (Sheaf.isColimitSheafifyCocone c hc).coconePointUniqueUpToIso hd ≪≫ e.symm
    refine ⟨c, toSheafify J c.pt ≫ i.hom.hom, ⟨hc⟩, ?_, ?_⟩ <;> infer_instance

private theorem mcq_auxiliary_iff_small_sheaf_colimit
    {S : Scheme.{u}} {Λ : Type u} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    [(Scheme.fppfTopology.over S).WEqualsLocallyBijective (Type u)]
    [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)]
    (D : Λ ⥤ Over S) (X : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    FormalAlgebraicSpace.IsDirectedAffineThickeningColimit D X.obj ↔
      (∀ i, IsAffine (D.obj i).left) ∧
        (∀ {i j : Λ} (f : i ⟶ j), IsThickening (D.map f).left) ∧
          ∃ (c : Cocone (D ⋙ (Scheme.fppfTopology.over S).yoneda)),
            Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := by
  constructor
  · intro h
    exact ⟨h.isAffine_obj, h.isThickening_map,
      (mcq_local_colimit_iff_sheaf_colimit _
        (D ⋙ (Scheme.fppfTopology.over S).yoneda) X).1 h.exists_colimit⟩
  · rintro ⟨ha, ht, hc⟩
    exact ⟨ha, ht, X.property,
      (mcq_local_colimit_iff_sheaf_colimit _
        (D ⋙ (Scheme.fppfTopology.over S).yoneda) X).2 hc⟩

private theorem mcq_sheaf_colimit_map_iff
    {C : Type u} [Category.{v} C] {E : Type w} [Category E]
    {K : Type t} [Category K] (D : K ⥤ C) [HasColimit D]
    (L : C ⥤ E) [L.Full] [L.Faithful] [PreservesColimit D L] (X : C) :
    (∃ (c : Cocone (D ⋙ L)), Nonempty (IsColimit c) ∧ Nonempty (L.obj X ≅ c.pt)) ↔
      ∃ (c : Cocone D), Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := by
  constructor
  · rintro ⟨c, ⟨hc⟩, ⟨e⟩⟩
    let d := colimit.cocone D
    let hd := colimit.isColimit D
    exact ⟨d, ⟨hd⟩, ⟨L.preimageIso
      (e ≪≫ hc.coconePointUniqueUpToIso (isColimitOfPreserves L hd))⟩⟩
  · rintro ⟨c, ⟨hc⟩, ⟨e⟩⟩
    exact ⟨L.mapCocone c, ⟨isColimitOfPreserves L hc⟩, ⟨L.mapIso e⟩⟩

private theorem mcq_sheaf_colimit_natIso_iff
    {C : Type u} [Category.{v} C] {K : Type t} [Category K]
    {D E : K ⥤ C} (e : D ≅ E) (X : C) :
    (∃ (c : Cocone D), Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt)) ↔
      ∃ (c : Cocone E), Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := by
  constructor
  · rintro ⟨c, ⟨hc⟩, hi⟩
    exact ⟨(Cocone.precompose e.inv).obj c,
      ⟨(IsColimit.precomposeHomEquiv e.symm c).symm hc⟩, hi⟩
  · rintro ⟨c, ⟨hc⟩, hi⟩
    exact ⟨(Cocone.precompose e.hom).obj c,
      ⟨(IsColimit.precomposeHomEquiv e c).symm hc⟩, hi⟩

private theorem mcq_auxiliary_iff_full_chosen
    {S : Scheme.{u}} {Λ : Type u} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D : Λ ⥤ full.bigAffineSite S)
    (X : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    FormalAlgebraicSpace.IsDirectedAffineThickeningColimit
        (D ⋙ full.bigAffineInclusion S) X.obj ↔
      AlgebraicGeometry.IsDirectedAffineThickeningColimit D
        ((fullUliftSheafFunctor S).obj X) := by
  letI := fullFppf_WEqualsLocallyBijective S
  rw [mcq_auxiliary_iff_small_sheaf_colimit]
  let A := D ⋙ full.bigAffineInclusion S ⋙ fullSmallYonedaSheaf S
  have he := mcq_sheaf_colimit_natIso_iff
    (Functor.isoWhiskerLeft (D ⋙ full.bigAffineInclusion S)
      (fullUliftSheafFunctor_representableIso S)) ((fullUliftSheafFunctor S).obj X)
  have hm := mcq_sheaf_colimit_map_iff A (fullUliftSheafFunctor S) X
  constructor
  · rintro ⟨ha, ht, hc⟩
    exact ⟨inferInstance, ht, he.1 (hm.2 hc)⟩
  · rintro ⟨hn, ht, hc⟩
    exact ⟨fun i ↦ (D.obj i).property, ht, hm.1 (he.2 hc)⟩

private theorem mcq_auxiliary_iff_full_chosen_of_affine
    {S : Scheme.{u}} {Λ : Type u} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D : Λ ⥤ Over S) (hA : ∀ i, IsAffine (D.obj i).left)
    (X : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    FormalAlgebraicSpace.IsDirectedAffineThickeningColimit D X.obj ↔
      AlgebraicGeometry.IsDirectedAffineThickeningColimit
        (ObjectProperty.lift (full.bigAffineObjects S) D hA)
        ((fullUliftSheafFunctor S).obj X) := by
  exact mcq_auxiliary_iff_full_chosen
    (ObjectProperty.lift (full.bigAffineObjects S) D hA) X

private theorem mcq_empty_sieve_mem_fppf (S : Scheme.{u}) :
    (⊥ : Sieve (Over.mk (Scheme.emptyTo S))) ∈
      (Scheme.fppfTopology.over S) (Over.mk (Scheme.emptyTo S)) := by
  rw [GrothendieckTopology.mem_over_iff, map_bot]
  let Z : PEmpty.{u + 1} → Scheme.{u} := fun i ↦ PEmpty.elim i
  let f : ∀ i, Z i ⟶ (∅ : Scheme.{u}) := fun i ↦ PEmpty.elim i
  have hf : Presieve.ofArrows Z f ∈ Scheme.fppfPrecoverage (∅ : Scheme.{u}) := by
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun x ↦ isEmptyElim x, fun i ↦ PEmpty.elim i⟩
  change (⊥ : Sieve (∅ : Scheme.{u})) ∈ Scheme.fppfTopology (∅ : Scheme.{u})
  simpa only [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot] using
    (Precoverage.generate_mem_toGrothendieck hf)

private theorem mcq_empty_index_replacement
    {S : Scheme.{u}} {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [IsEmpty Λ]
    (D : Λ ⥤ Over S) {X : (Over S)ᵒᵖ ⥤ Type u}
    (h : FormalAlgebraicSpace.IsDirectedAffineThickeningColimit D X) :
    FormalAlgebraicSpace.IsDirectedAffineThickeningColimit
      ((Functor.const PUnit.{u + 1}).obj (Over.mk (Scheme.emptyTo S))) X := by
  obtain ⟨c, η, ⟨hc⟩, hs, hi⟩ := h.exists_colimit
  let z := ((isColimitEquivIsInitialOfIsEmpty _ c) hc).to
    ((Functor.const (Over S)ᵒᵖ).obj PEmpty.{u + 1})
  have hx (T : Over S) (x : X.obj (Opposite.op T)) :
      (⊥ : Sieve T) ∈ (Scheme.fppfTopology.over S) T := by
    have he : Presheaf.imageSieve η x = ⊥ := by
      ext V g
      constructor
      · rintro ⟨y, hy⟩
        exact PEmpty.elim (z.app (Opposite.op V) y)
      · exact False.elim
    rw [← he]
    exact hs.imageSieve_mem x
  let F : Sheaf (Scheme.fppfTopology.over S) (Type u) := ⟨X, h.isSheaf⟩
  let U := Over.mk (Scheme.emptyTo S)
  letI : IsAffine U.left := by
    change IsAffine (∅ : Scheme.{u})
    infer_instance
  let Y := (Scheme.fppfTopology.over S).yoneda.obj U
  let t := F.isTerminalOfBotCover U (mcq_empty_sieve_mem_fppf S)
  let f : Y ⟶ F := ⟨CategoryTheory.yonedaEquiv.symm
    (t.from PUnit.{u + 1} PUnit.unit)⟩
  haveI hfs : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) f.hom := by
    constructor
    intro T x
    exact (Scheme.fppfTopology.over S).superset_covering bot_le (hx T x)
  haveI hfi : Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) f.hom := by
    apply Presheaf.isLocallyInjective_of_injective
    intro T a b hab
    apply Over.OverMorphism.ext
    have hsub : Subsingleton (T.unop.left ⟶ U.left) :=
      (emptyIsInitial : IsInitial (∅ : Scheme.{u})).subsingleton_to
    exact @Subsingleton.elim _ hsub a.left b.left
  let γ : yoneda.obj U ⟶ X := f.hom
  haveI hγs : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) γ := hfs
  haveI hγi : Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) γ := hfi
  let hconst := FormalAlgebraicSpace.IsDirectedAffineThickeningColimit.instConst U
  obtain ⟨d, ηd, hd, hds, hdi⟩ := hconst.exists_colimit
  letI hηds : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) ηd := hds
  letI hηdi : Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) ηd := hdi
  refine ⟨hconst.isAffine_obj, hconst.isThickening_map, h.isSheaf,
    d, ηd ≫ γ, hd, ?_, ?_⟩
  · exact Presheaf.isLocallySurjective_comp _ ηd γ
  · exact Presheaf.isLocallyInjective_comp _ ηd γ

/-- Empty auxiliary presentations can be replaced by the constant empty-affine
presentation without losing the compatible-family surjectivity condition. -/
theorem exists_surjective_auxiliary_iff_nonempty
    {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) :
    (∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
      (D : Λ ⥤ Over S), FormalAlgebraicSpace.IsDirectedAffineThickeningColimit D F ∧
        Scheme.GlobalSections.IsSurjectiveLimit (D ⋙ Over.forget S)) ↔
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (_ : Nonempty Λ)
      (D : Λ ⥤ Over S), FormalAlgebraicSpace.IsDirectedAffineThickeningColimit D F ∧
        Scheme.GlobalSections.IsSurjectiveLimit (D ⋙ Over.forget S) := by
  constructor
  · rintro ⟨Λ, hΛ, hdir, D, hD, hlim⟩
    letI := hΛ
    letI := hdir
    cases isEmpty_or_nonempty Λ with
    | inl he =>
      letI := he
      refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, _,
        mcq_empty_index_replacement D hD, ?_⟩
      intro i x
      exact ⟨fun _ ↦ x, fun _ ↦ rfl, rfl⟩
    | inr hn => exact ⟨Λ, hΛ, hdir, hn, D, hD, hlim⟩
  · rintro ⟨Λ, hΛ, hdir, hn, D, hD, hlim⟩
    exact ⟨Λ, hΛ, hdir, D, hD, hlim⟩

/-- Faithful McQuillan comparison on the full fppf site. Fixed-site
presentations are transported by the canonical representable and pullback
comparisons; large indices are shrunk while retaining compatible sections.
This is a theorem between the two predicates, not an identification of owners. -/
theorem isMcQuillan_fullUlift_iff {S : Scheme.{u}}
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    AlgebraicGeometry.IsMcQuillan (𝒮 := full.{u}) (S := S)
        ((fullUliftSheafFunctor S).obj F) ↔
      FormalAlgebraicSpace.IsMcQuillanAffine F.obj := by
  constructor
  · intro h
    obtain ⟨K, hK, hdirK, D, hD, hlim⟩ :=
      h.exists_small_full_surjective ((fullUliftSheafFunctor S).obj F)
    letI := hK
    letI := hdirK
    letI := hD.1
    have ha := (mcq_auxiliary_iff_full_chosen D F).2 hD
    have hp := (fullSmallYonedaSheaf_exists_presentation_iff F).1
      ((fullUliftSheafFunctor_exists_presentation_iff F).1
        h.toIsAffineFormalAlgebraicSpace.toIsCoequalizerOfRepresentables.exists_presentation)
    letI : AffineFormalAlgebraicSpace.IsAffine F.obj :=
      ⟨⟨K, hK, hdirK, D ⋙ full.bigAffineInclusion S, ha⟩, hp⟩
    exact { toIsFormalAlgebraicSpace := inferInstance
            exists_surjective_limit_colimit :=
              ⟨K, hK, hdirK, D ⋙ full.bigAffineInclusion S, ha, hlim⟩ }
  · intro h
    have hp := (fullUliftSheafFunctor_exists_presentation_iff F).2
      ((fullSmallYonedaSheaf_exists_presentation_iff F).2
        h.toIsFormalAlgebraicSpace.exists_presentation)
    have hfixed : IsCoequalizerOfRepresentables (𝒮 := full.{u}) (S := S)
        ((fullUliftSheafFunctor S).obj F) :=
      { exists_presentation := hp }
    obtain ⟨Λ, hΛ, hdir, hn, D, hD, hlim⟩ :=
      (exists_surjective_auxiliary_iff_nonempty F.obj).1 h.exists_surjective_limit_colimit
    letI := hΛ
    letI := hdir
    letI := hn
    exact AlgebraicGeometry.IsMcQuillan.of_small_colimit
      (ObjectProperty.lift (full.bigAffineObjects S) D hD.isAffine_obj)
      ((fullUliftSheafFunctor S).obj F) hfixed
      ((mcq_auxiliary_iff_full_chosen_of_affine D hD.isAffine_obj F).1 hD) hlim

end ChosenBigFppfSite.DirectedComparison

namespace IsAffineFormalAlgebraicSpace

/-- Kernels of projections in a surjective directed affine thickening presentation are weak ideals of definition for the inverse-limit topology. -/
theorem isWeakIdealOfDefinition_ker_eval {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier} [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))} {Λ : Type (max u v)}
    [Preorder Λ] [IsDirected Λ (· ≤ ·)] (D : Λ ⥤ 𝒮.bigAffineSite S)
    (hD : IsDirectedAffineThickeningColimit D X)
    (hlim : IsSurjectiveLimitGlobalSections D) (i : Λ) :
    @TopologicalRing.Ideal.IsWeakIdealOfDefinition (limitGlobalSections D)
      (instCommRingLimitGlobalSections D) (limitGlobalSectionsTopology D)
      (RingHom.ker (limitGlobalSections.eval D i)) :=
  sorry

/-- The inverse limit of a surjective directed affine thickening presentation is weakly admissible with its limit topology. -/
theorem limitRing_isWeaklyAdmissible {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier} [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    [IsCoequalizerOfRepresentables X] {Λ : Type (max u v)} [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] (D : Λ ⥤ 𝒮.bigAffineSite S)
    (hD : IsDirectedAffineThickeningColimit D X)
    (hlim : IsSurjectiveLimitGlobalSections D) :
    @TopologicalRing.IsWeaklyAdmissibleRing (limitGlobalSections D)
      (instCommRingLimitGlobalSections D) (limitGlobalSectionsTopology D) :=
  sorry

/-- A directed affine thickening presentation of a sheaf with a fixed-site representable presentation has a universe-small ring of compatible sections. -/
theorem small_limitGlobalSections {S : Scheme.{u}}
    [HasWeakSheafify (full.bigTopology S) (Type (u + 1))]
    [HasPullbacks (Sheaf (full.bigTopology S) (Type (u + 1)))]
    {X : Sheaf (full.bigTopology S) (Type (u + 1))}
    [IsCoequalizerOfRepresentables X] {Λ : Type (u + 1)} [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] (D : Λ ⥤ full.bigAffineSite S)
    (hD : IsDirectedAffineThickeningColimit D X) :
    Small.{u} (limitGlobalSections D) :=
  sorry

/-- A surjective directed affine thickening presentation is realized by a small weakly admissible ring topologically isomorphic to its ring of compatible sections. -/
theorem limitRing_presents {S : Scheme.{u}}
    [HasWeakSheafify (full.bigTopology S) (Type (u + 1))]
    [HasPullbacks (Sheaf (full.bigTopology S) (Type (u + 1)))]
    {X : Sheaf (full.bigTopology S) (Type (u + 1))}
    [IsCoequalizerOfRepresentables X] {Λ : Type (u + 1)} [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] (D : Λ ⥤ full.bigAffineSite S)
    (hD : IsDirectedAffineThickeningColimit D X)
    (hlim : IsSurjectiveLimitGlobalSections D) :
    ∃ (B : Type u) (_ : CommRing B) (_ : TopologicalSpace B)
      (_ : TopologicalRing.IsWeaklyAdmissibleRing B)
      (structureHom : Spec (.of B) ⟶ S) (e : B ≃+* limitGlobalSections D),
      @Continuous B (limitGlobalSections D) _ (limitGlobalSectionsTopology D) e ∧
        @Continuous (limitGlobalSections D) B (limitGlobalSectionsTopology D) _ e.symm ∧
          Nonempty (X ≅ FppfFormalSpectrum.spf B structureHom) :=
  sorry

/-- A ring realizing a formal spectrum is canonically topologically identified with the inverse limit of every directed affine thickening presentation: evaluation agrees with every quotient-stage factorization. -/
theorem weakIdealSpectrum_limit_identification {S : Scheme.{u}}
    [HasWeakSheafify (full.bigTopology S) (Type (u + 1))]
    [HasPullbacks (Sheaf (full.bigTopology S) (Type (u + 1)))]
    {X : Sheaf (full.bigTopology S) (Type (u + 1))}
    [IsCoequalizerOfRepresentables X]
    (B : Type u) [CommRing B] [TopologicalSpace B]
    [TopologicalRing.IsWeaklyAdmissibleRing B]
    (structureHom : Spec (.of B) ⟶ S)
    (realization : X ≅ FppfFormalSpectrum.spf B structureHom)
    {Λ : Type (u + 1)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    (D : Λ ⥤ full.bigAffineSite S)
    (hD : IsDirectedAffineThickeningColimit D X)
    (c : Cocone (D ⋙ full.bigAffineInclusion S ⋙
      (full.bigTopology S).sheafifiedRepresentableFunctor))
    (hc : IsColimit c) (hX : X ≅ c.pt) :
    IsSurjectiveLimitGlobalSections D ∧
      ∃ e : B ≃+* limitGlobalSections D,
        @Continuous B (limitGlobalSections D) _ (limitGlobalSectionsTopology D) e ∧
          @Continuous (limitGlobalSections D) B (limitGlobalSectionsTopology D) _ e.symm ∧
            ∀ (i : Λ) (I : WeakIdealOfDefinition B)
              (g : (full.bigAffineInclusion S).obj (D.obj i) ⟶ stage B structureHom I),
              (full.bigTopology S).sheafifiedRepresentableFunctor.map g ≫
                  FppfFormalSpectrum.spfι B structureHom (ULift.up I) =
                c.ι.app i ≫ hX.inv ≫ realization.hom →
              (limitGlobalSections.eval D i).comp e.toRingHom =
                g.left.appTop.hom.comp
                  ((Scheme.ΓSpecIso (.of (B ⧸ I.ideal))).inv.hom.comp
                    (Ideal.Quotient.mk I.ideal)) :=
  sorry

end IsAffineFormalAlgebraicSpace
end AlgebraicGeometry
