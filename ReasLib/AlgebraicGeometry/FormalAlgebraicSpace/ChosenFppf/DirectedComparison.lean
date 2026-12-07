module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Affine
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.FullSiteTransport
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Directed-colimit comparison

The local-isomorphism criterion for a presheaf colimit agrees with the
sheaf-colimit criterion. This comparison does not change the diagram.
Nonemptiness and the fixed-site presentation condition remain separate
requirements of the chosen affine formal-space predicate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w t

namespace AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison

set_option backward.isDefEq.respectTransparency false in
/-- For a diagram of sheaves, a locally bijective map from a presheaf colimit
to `X` is equivalent to a sheaf colimit isomorphic to `X`. No directedness or
nonemptiness is needed for this purely categorical step. -/
theorem local_colimit_iff_sheaf_colimit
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
    let f : (Sheaf.sheafifyCocone c).pt ⟶ X := ⟨sheafifyLift J η X.property⟩
    have hfac : toSheafify J c.pt ≫ f.hom = η :=
      toSheafify_sheafifyLift J η X.property
    haveI : Sheaf.IsLocallyInjective f :=
      Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac
        J η hfac
    haveI : Sheaf.IsLocallySurjective f :=
      Presheaf.isLocallySurjective_of_isLocallySurjective_fac J hfac
    haveI : IsIso f := (Sheaf.isLocallyBijective_iff_isIso f).1 ⟨inferInstance, inferInstance⟩
    exact ⟨Sheaf.sheafifyCocone c, ⟨Sheaf.isColimitSheafifyCocone c hc⟩,
      ⟨(asIso f).symm⟩⟩
  · rintro ⟨d, ⟨hd⟩, ⟨e⟩⟩
    let c := colimit.cocone (D ⋙ sheafToPresheaf J (Type w))
    let hc := colimit.isColimit (D ⋙ sheafToPresheaf J (Type w))
    let i := (Sheaf.isColimitSheafifyCocone c hc).coconePointUniqueUpToIso hd ≪≫ e.symm
    refine ⟨c, toSheafify J c.pt ≫ i.hom.hom, ⟨hc⟩, ?_, ?_⟩ <;> infer_instance

/-- The auxiliary directed predicate can be read as a small sheaf-colimit
condition, retaining both the affine stages and all thickening transitions.
This theorem also applies to the empty diagram. The small-value
sheafification and local-bijection certificates are explicit premises;
transport to the full chosen site requires additional universe comparison. -/
theorem auxiliary_iff_small_sheaf_colimit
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
      (local_colimit_iff_sheaf_colimit _
        (D ⋙ (Scheme.fppfTopology.over S).yoneda) X).1 h.exists_colimit⟩
  · rintro ⟨ha, ht, hc⟩
    exact ⟨ha, ht, X.property,
      (local_colimit_iff_sheaf_colimit _
        (D ⋙ (Scheme.fppfTopology.over S).yoneda) X).2 hc⟩

end AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison

namespace AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison

/-- A fully faithful functor preserving a specified diagram's colimit
preserves and reflects the existence of a colimit presentation of `X`. -/
theorem sheaf_colimit_map_iff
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

/-- Naturally isomorphic diagrams have the same possible colimit objects. -/
theorem sheaf_colimit_natIso_iff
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

end AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison

namespace AlgebraicGeometry

open ChosenBigFppfSite

/-- On the same fixed site and diagram, the chosen predicate can be checked
using a locally bijective map from a presheaf colimit of the represented
sheaves. Nonemptiness and all thickening transitions are unchanged. This
criterion does not assert a comparison with small-valued auxiliary sheaves. -/
theorem isDirectedAffineThickeningColimit_iff_local_colimit
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    {Λ : Type (max u v)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    (D : Λ ⥤ 𝒮.bigAffineSite S)
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) :
    IsDirectedAffineThickeningColimit D X ↔
      Nonempty Λ ∧
        (∀ {i j : Λ} (f : i ⟶ j),
          IsThickening ((𝒮.bigAffineToScheme S).map (D.map f))) ∧
        ∃ (c : Cocone
            ((D ⋙ 𝒮.bigAffineInclusion S ⋙
              (𝒮.bigTopology S).sheafifiedRepresentableFunctor) ⋙
                sheafToPresheaf _ _)) (η : c.pt ⟶ X.obj),
          Nonempty (IsColimit c) ∧
            Presheaf.IsLocallySurjective (𝒮.bigTopology S) η ∧
              Presheaf.IsLocallyInjective (𝒮.bigTopology S) η := by
  unfold IsDirectedAffineThickeningColimit
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (DirectedComparison.local_colimit_iff_sheaf_colimit _ _ X).symm)


end AlgebraicGeometry

namespace AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison

set_option backward.isDefEq.respectTransparency false in
/-- For the same nonempty `Type u`-small diagram of affine schemes, the
auxiliary local-isomorphism condition agrees with the chosen full-site sheaf
colimit condition. The representing comparison is the canonical
sheafification unit supplied by `fullUliftSheafFunctor_representableIso`.
Affineness is carried by `D`; all thickening transitions are retained. -/
theorem auxiliary_iff_full_chosen
    {S : Scheme.{u}} {Λ : Type u} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D : Λ ⥤ full.bigAffineSite S)
    (X : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    FormalAlgebraicSpace.IsDirectedAffineThickeningColimit
        (D ⋙ full.bigAffineInclusion S) X.obj ↔
      AlgebraicGeometry.IsDirectedAffineThickeningColimit D
        ((fullUliftSheafFunctor S).obj X) := by
  letI := fullFppf_WEqualsLocallyBijective S
  rw [auxiliary_iff_small_sheaf_colimit]
  let A := D ⋙ full.bigAffineInclusion S ⋙ fullSmallYonedaSheaf S
  have he := sheaf_colimit_natIso_iff
    (Functor.isoWhiskerLeft (D ⋙ full.bigAffineInclusion S)
      (fullUliftSheafFunctor_representableIso S)) ((fullUliftSheafFunctor S).obj X)
  have hm := sheaf_colimit_map_iff A (fullUliftSheafFunctor S) X
  constructor
  · rintro ⟨ha, ht, hc⟩
    exact ⟨inferInstance, ht, he.1 (hm.2 hc)⟩
  · rintro ⟨hn, ht, hc⟩
    exact ⟨fun i ↦ (D.obj i).property, ht, hm.1 (he.2 hc)⟩

/-- For an arbitrary small directed index, the only additional condition in
the chosen predicate is nonemptiness. In particular the empty index is kept
out of the pointwise comparison, while existence can be normalized separately. -/
theorem full_chosen_iff_nonempty_auxiliary
    {S : Scheme.{u}} {Λ : Type u} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    (D : Λ ⥤ full.bigAffineSite S)
    (X : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    AlgebraicGeometry.IsDirectedAffineThickeningColimit D
        ((fullUliftSheafFunctor S).obj X) ↔
      Nonempty Λ ∧ FormalAlgebraicSpace.IsDirectedAffineThickeningColimit
        (D ⋙ full.bigAffineInclusion S) X.obj := by
  constructor
  · intro h
    letI := h.1
    exact ⟨h.1, (auxiliary_iff_full_chosen D X).2 h⟩
  · rintro ⟨hn, h⟩
    letI := hn
    exact (auxiliary_iff_full_chosen D X).1 h

/-- The comparison for a scheme diagram with its explicitly supplied affine
stage proofs. The chosen affine diagram has exactly the same objects and maps;
`ObjectProperty.lift` only records these proofs. -/
theorem auxiliary_iff_full_chosen_of_affine
    {S : Scheme.{u}} {Λ : Type u} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D : Λ ⥤ Over S) (hA : ∀ i, IsAffine (D.obj i).left)
    (X : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    FormalAlgebraicSpace.IsDirectedAffineThickeningColimit D X.obj ↔
      AlgebraicGeometry.IsDirectedAffineThickeningColimit
        (ObjectProperty.lift (full.bigAffineObjects S) D hA)
        ((fullUliftSheafFunctor S).obj X) := by
  exact auxiliary_iff_full_chosen (ObjectProperty.lift (full.bigAffineObjects S) D hA) X

/-- At the level of existence, auxiliary small presentations (including
empty ones) and chosen full-site small presentations describe the same target.
This theorem keeps `Type u` on the chosen side; it does not shrink the larger
index type allowed by `IsAffineFormalAlgebraicSpace.exists_colimit`. -/
theorem exists_auxiliary_iff_full_chosen_small
    {S : Scheme.{u}} (X : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    (∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
      (D : Λ ⥤ Over S), FormalAlgebraicSpace.IsDirectedAffineThickeningColimit D X.obj) ↔
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
      (D : Λ ⥤ full.bigAffineSite S),
      AlgebraicGeometry.IsDirectedAffineThickeningColimit D
        ((fullUliftSheafFunctor S).obj X) := by
  rw [FormalAlgebraicSpace.exists_directedAffineThickeningColimit_iff_nonempty]
  constructor
  · rintro ⟨Λ, hΛ, hdir, hn, D, hD⟩
    letI := hΛ
    letI := hdir
    letI := hn
    exact ⟨Λ, hΛ, hdir, ObjectProperty.lift (full.bigAffineObjects S) D hD.isAffine_obj,
      (auxiliary_iff_full_chosen_of_affine D hD.isAffine_obj X).1 hD⟩
  · rintro ⟨Λ, hΛ, hdir, D, hD⟩
    letI := hΛ
    letI := hdir
    letI := hD.1
    exact ⟨Λ, hΛ, hdir, hD.1, D ⋙ full.bigAffineInclusion S,
      (auxiliary_iff_full_chosen D X).2 hD⟩

end AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison

namespace AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison

/-- The fixed-site coequalizer condition and any small auxiliary affine
thickening presentation imply the canonical full-site affine formal-space
predicate. Empty auxiliary indices are replaced by the existing nonempty
presentation theorem, with the same target sheaf. The converse additionally
requires shrinking the owner's `Type (u + 1)`-indexed presentation. -/
theorem isAffineFormalAlgebraicSpace_of_exists_auxiliary
    {S : Scheme.{u}} (X : Sheaf (Scheme.fppfTopology.over S) (Type u))
    (hX : IsCoequalizerOfRepresentables (𝒮 := full.{u}) (S := S)
      ((fullUliftSheafFunctor S).obj X))
    (h : ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
      (D : Λ ⥤ Over S),
      FormalAlgebraicSpace.IsDirectedAffineThickeningColimit D X.obj) :
    AlgebraicGeometry.IsAffineFormalAlgebraicSpace.{u, u + 1} (𝒮 := full) (S := S)
      ((fullUliftSheafFunctor S).obj X) := by
  obtain ⟨Λ, hΛ, hdir, D, hD⟩ := (exists_auxiliary_iff_full_chosen_small X).1 h
  letI := hΛ
  letI := hdir
  exact AlgebraicGeometry.IsAffineFormalAlgebraicSpace.of_small_colimit
    (𝒮 := full.{u}) (S := S) D _ hX hD

/-- The complete existence comparison on the fixed full site. The large
indices allowed by the affine formal-space owner are first replaced by a
small nonempty directed subdiagram. The auxiliary side also allows empty
indices, using the same-target empty-affine replacement already proved in
`exists_auxiliary_iff_full_chosen_small`. -/
theorem isAffineFormalAlgebraicSpace_iff_exists_auxiliary
    {S : Scheme.{u}} (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    AlgebraicGeometry.IsAffineFormalAlgebraicSpace.{u, u + 1} (𝒮 := full) (S := S)
        ((fullUliftSheafFunctor S).obj F) ↔
      IsCoequalizerOfRepresentables (𝒮 := full.{u}) (S := S)
          ((fullUliftSheafFunctor S).obj F) ∧
        ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
          (D : Λ ⥤ Over S),
            FormalAlgebraicSpace.IsDirectedAffineThickeningColimit D F.obj := by
  constructor
  · intro h
    have hX := h.toIsCoequalizerOfRepresentables
    obtain ⟨Λ, hΛ, hdir, D, hD⟩ := h.exists_colimit
    letI := hΛ
    letI := hdir
    obtain ⟨K, hK, hdirK, D', hD'⟩ :=
      AlgebraicGeometry.IsDirectedAffineThickeningColimit.exists_small_full D _ hX hD
    exact ⟨hX, (exists_auxiliary_iff_full_chosen_small F).2 ⟨K, hK, hdirK, D', hD'⟩⟩
  · rintro ⟨hX, h⟩
    exact isAffineFormalAlgebraicSpace_of_exists_auxiliary F hX h

/-- An affine formal algebraic space presented by the owner predicate admits a
`Type u`-small directed presentation on the full chosen site.  The owner may
initially quantify over `Type (u + 1)`; `exists_small_full` performs the
universe reduction using its fixed-site coequalizer presentation. -/
theorem exists_small_full_chosen_of_isAffineFormal
    {S : Scheme.{u}} {F : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (hF : AlgebraicGeometry.IsAffineFormalAlgebraicSpace.{u, u + 1}
      (𝒮 := full) (S := S) ((fullUliftSheafFunctor S).obj F)) :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
      (D : Λ ⥤ full.bigAffineSite S),
      AlgebraicGeometry.IsDirectedAffineThickeningColimit D
        ((fullUliftSheafFunctor S).obj F) := by
  obtain ⟨Λ, hΛ, hdir, D, hD⟩ := hF.exists_colimit
  letI := hΛ
  letI := hdir
  obtain ⟨K, hK, hdirK, D', hD'⟩ :=
    AlgebraicGeometry.IsDirectedAffineThickeningColimit.exists_small_full D _
      hF.toIsCoequalizerOfRepresentables hD
  exact ⟨K, hK, hdirK, D', hD'⟩

/-- The full chosen-site owner is equivalent to its fixed-site coequalizer
condition together with a `Type u` auxiliary affine thickening presentation.
The lifted sheaf remains the target on the chosen side throughout. -/
theorem isAffineFormal_fullUlift_iff
    {S : Scheme.{u}} (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    AlgebraicGeometry.IsAffineFormalAlgebraicSpace.{u, u + 1}
        (𝒮 := full) (S := S) ((fullUliftSheafFunctor S).obj F) ↔
      IsCoequalizerOfRepresentables (𝒮 := full.{u}) (S := S)
          ((fullUliftSheafFunctor S).obj F) ∧
        ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
          (D : Λ ⥤ Over S),
            FormalAlgebraicSpace.IsDirectedAffineThickeningColimit D F.obj := by
  exact isAffineFormalAlgebraicSpace_iff_exists_auxiliary F

end AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison
