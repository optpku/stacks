module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf.OrdinaryComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Basic
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.PresentationComparison
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.DirectedComparison
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.RelativeComparison
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Full.Size
public import ReasLib.CategoryTheory.Sites.QuasiCompact.Sheaf.Coproduct

/-!
# Chosen fppf algebraic spaces and functors of points

The full chosen presentation `ChosenBigFppfSite.full` has all schemes as
carrier, so its slice over `S` is `Over S` and its slice topology is the
ordinary big fppf topology (`ChosenBigFppfSite.full_bigTopology`). Its sheaves
take values in `Type (u + 1)`, so an fppf sheaf of `Type u`-valued functors of
points is compared with it by `ULift`.

`ChosenFppf.DirectedComparison` proves the comparison of nonempty small
directed diagrams and the affine existence comparison with a separate
fixed-site presentation condition. On the fixed full site,
`AlgebraicGeometry.IsFormalAlgebraicSpace.exists_small_full_atlas` also
shrinks the atlas index to `Type u`, retaining the original charts, relative
representability, étaleness and joint local surjectivity. This theorem does
not lower the value universe of its charts.

The small-valued chart realizations below use colimit universal properties.
`exists_small_realized_full_atlas` combines these realizations with the small
atlas subfamily, preserving the geometry of the lifted maps and their actual
jointly surjective copairing.
The ordinary recognition comparison is proved independently in
`ChosenFppf.OrdinaryComparison`; relative representability and étale chart
tests are supplied independently by `ChosenFppf.RelativeComparison`.
`PresentationComparison` transports fixed-site `U/R` presentations, relative
scheme properties and the actual sheaf coproduct copairing. The sigma copairing
below has the same local surjectivity after universe lift. The formal
recognition theorem below is stated as its own API component. Both directions transport the original atlas and its relative geometry.
In the reverse direction the chart diagonal and the target presentation supply
the chart presentation condition. These comparisons concern the full chosen
site, its identical slice topology, and `Type u`-valued auxiliary sheaves;
they assert no comparison for an arbitrary unrelated chosen site. The joint theorem
is assembled from the ordinary and formal components.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigFppfSite

set_option backward.isDefEq.respectTransparency false in
/-- For small-valued sheaves, the actual sheaf copairing is locally surjective
exactly when the pointwise sigma copairing is. No nonemptiness is needed. -/
theorem smallCofan_isLocallySurjective_iff_sigmaDesc
    {S : Scheme.{u}} {ι : Type u}
    (X_ : ι → Sheaf (Scheme.fppfTopology.over S) (Type u))
    {X : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (π : ∀ i, X_ i ⟶ X) (c : Cofan X_) (hc : IsColimit c) :
    Sheaf.IsLocallySurjective (Cofan.IsColimit.desc hc π) ↔
      Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
        (FormalAlgebraicSpace.sigmaDesc (fun i ↦ (π i).hom)) := by
  letI := fullFppf_WEqualsLocallyBijective S
  let J := Scheme.fppfTopology.over S
  let V := sheafToPresheaf J (Type u)
  let a := Discrete.compNatIsoDiscrete X_ V
  let c₀ : Cocone (Discrete.functor X_ ⋙ V) :=
    (Cocone.precompose a.hom).obj
      (FormalAlgebraicSpace.sigmaCofan (fun i ↦ (X_ i).obj))
  let hc₀ : IsColimit c₀ := (IsColimit.precomposeHomEquiv a _).symm
    (FormalAlgebraicSpace.sigmaCofanIsColimit (fun i ↦ (X_ i).obj))
  let d := Sheaf.sheafifyCocone c₀
  let hd := Sheaf.isColimitSheafifyCocone c₀ hc₀
  let e := hd.coconePointUniqueUpToIso hc
  let f := FormalAlgebraicSpace.sigmaDesc (fun i ↦ (π i).hom)
  let g : (presheafToSheaf J (Type u)).obj c₀.pt ⟶ X :=
    ⟨sheafifyLift J f X.property⟩
  have fac : toSheafify J c₀.pt ≫ g.hom = f :=
    toSheafify_sheafifyLift J f X.property
  have he : e.hom ≫ Cofan.IsColimit.desc hc π = g := by
    apply hd.hom_ext
    rintro ⟨i⟩
    have hi : d.ι.app ⟨i⟩ ≫ g = π i := by
      apply Sheaf.hom_ext
      change (d.ι.app ⟨i⟩).hom ≫ g.hom = (π i).hom
      rw [Sheaf.sheafifyCocone_ι_app_val]
      change ((FormalAlgebraicSpace.sigmaCofan (fun i ↦ (X_ i).obj)).inj i ≫
        toSheafify J c₀.pt) ≫ g.hom = _
      rw [Category.assoc, fac]
      rfl
    rw [← Category.assoc, IsColimit.comp_coconePointUniqueUpToIso_hom]
    exact (Cofan.IsColimit.fac hc π i).trans hi.symm
  change Presheaf.IsLocallySurjective J (Cofan.IsColimit.desc hc π).hom ↔ _
  calc
    _ ↔ Presheaf.IsLocallySurjective J g.hom := by
      rw [← he]
      exact (Presheaf.comp_isLocallySurjective_iff J e.hom.hom _).symm
    _ ↔ Presheaf.IsLocallySurjective J (toSheafify J c₀.pt ≫ g.hom) :=
      (Presheaf.comp_isLocallySurjective_iff J (toSheafify J c₀.pt) g.hom).symm
    _ ↔ Presheaf.IsLocallySurjective J f := by rw [fac]

/-- The actual sigma copairing retains local surjectivity after lifting its
values. This includes the empty family and uses the same slice topology. -/
theorem fullUlift_sigmaDesc_isLocallySurjective_iff
    {S : Scheme.{u}} {ι : Type u} {F : ι → ((Over S)ᵒᵖ ⥤ Type u)}
    {X : (Over S)ᵒᵖ ⥤ Type u} (π : ∀ i, F i ⟶ X) :
    Presheaf.IsLocallySurjective (full.bigTopology S)
        (Functor.whiskerRight (FormalAlgebraicSpace.sigmaDesc π) uliftFunctor.{u + 1}) ↔
      Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
        (FormalAlgebraicSpace.sigmaDesc π) := by
  rw [full_bigTopology]
  exact fullPresheaf_isLocallySurjective_ulift_iff _

/-- The small-valued represented diagram with the supplied affine stages and maps. -/
def smallAffineChartDiagram
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S) :
    K ⥤ Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  D ⋙ full.bigAffineInclusion S ⋙ fullSmallYonedaSheaf S

/-- The `Type u`-valued sheaf colimit realizing a specified small affine diagram.
The diagram is data supplied to the construction, not selected from formalness. -/
def smallAffineChart
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S) :
    Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  colimit (smallAffineChartDiagram D)

/-- The comparison of represented diagrams is the canonical sheafification unit,
natural in every original affine stage and transition. -/
def smallAffineChartDiagramIso
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S) :
    smallAffineChartDiagram D ⋙ fullUliftSheafFunctor S ≅
      D ⋙ full.bigAffineInclusion S ⋙
        (full.bigTopology S).sheafifiedRepresentableFunctor :=
  Functor.isoWhiskerLeft (D ⋙ full.bigAffineInclusion S)
    (fullUliftSheafFunctor_representableIso S)

/-- The colimit cocone of the small realization, lifted and compared stage by
stage with the represented diagram on the fixed full site. -/
def smallAffineChartCocone
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S) :
    Cocone (D ⋙ full.bigAffineInclusion S ⋙
      (full.bigTopology S).sheafifiedRepresentableFunctor) :=
  (Cocone.precompose (smallAffineChartDiagramIso D).inv).obj
    ((fullUliftSheafFunctor S).mapCocone (colimit.cocone (smallAffineChartDiagram D)))

/-- The cocone leg uses the represented comparison and the actual small-colimit leg. -/
@[simp]
theorem smallAffineChartCocone_ι_app
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S) (i : K) :
    (smallAffineChartCocone D).ι.app i =
      (smallAffineChartDiagramIso D).inv.app i ≫
        (fullUliftSheafFunctor S).map (colimit.ι (smallAffineChartDiagram D) i) := rfl

/-- The lifted small realization is a colimit of the original full-site diagram.
Both the small-colimit preservation and the represented comparison are proved
constructions; no invertibility assumption is used to select a morphism. -/
def smallAffineChartIsColimit
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S) : IsColimit (smallAffineChartCocone D) :=
  (IsColimit.precomposeHomEquiv (smallAffineChartDiagramIso D).symm _).symm
    (fullUliftSheafFunctor_isColimit (colimit.isColimit (smallAffineChartDiagram D)))

/-- The comparison with a specified full-site colimit is given by the two
colimit universal properties, including its inverse. -/
def smallAffineChartComparisonIso
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S)
    (c : Cocone (D ⋙ full.bigAffineInclusion S ⋙
      (full.bigTopology S).sheafifiedRepresentableFunctor)) (hc : IsColimit c) :
    (fullUliftSheafFunctor S).obj (smallAffineChart D) ≅ c.pt :=
  (smallAffineChartIsColimit D).coconePointUniqueUpToIso hc

/-- On each represented stage the comparison is the specified colimit leg. -/
@[reassoc (attr := simp)]
theorem smallAffineChartComparisonIso_hom_ι
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S)
    (c : Cocone (D ⋙ full.bigAffineInclusion S ⋙
      (full.bigTopology S).sheafifiedRepresentableFunctor)) (hc : IsColimit c) (i : K) :
    (smallAffineChartCocone D).ι.app i ≫
      (smallAffineChartComparisonIso D c hc).hom = c.ι.app i :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (smallAffineChartIsColimit D) hc i

/-- The inverse comparison has the corresponding computation on every stage. -/
@[reassoc (attr := simp)]
theorem smallAffineChartComparisonIso_inv_ι
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S)
    (c : Cocone (D ⋙ full.bigAffineInclusion S ⋙
      (full.bigTopology S).sheafifiedRepresentableFunctor)) (hc : IsColimit c) (i : K) :
    c.ι.app i ≫ (smallAffineChartComparisonIso D c hc).inv =
      (smallAffineChartCocone D).ι.app i :=
  IsColimit.comp_coconePointUniqueUpToIso_inv (smallAffineChartIsColimit D) hc i

/-- Descend a specified full-site chart map through its canonical colimit
comparison. Its components explicitly lower the lifted sections; no chart,
morphism or comparison isomorphism is selected. -/
def smallAffineChartAtlasMap
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S)
    (c : Cocone (D ⋙ full.bigAffineInclusion S ⋙
      (full.bigTopology S).sheafifiedRepresentableFunctor)) (hc : IsColimit c)
    {F : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (π : c.pt ⟶ (fullUliftSheafFunctor S).obj F) : smallAffineChart D ⟶ F :=
  { hom :=
      { app := fun U ↦ TypeCat.ofHom fun x ↦
          (((smallAffineChartComparisonIso D c hc).hom ≫ π).hom.app U (ULift.up.{u + 1, u} x)).down
        naturality := by
          intro U V f
          ext x
          have h := NatTrans.naturality_apply
            ((smallAffineChartComparisonIso D c hc).hom ≫ π).hom f (ULift.up.{u + 1, u} x)
          exact congrArg ULift.down h } }

/-- The descended atlas map lifts to the original map after the specified
canonical comparison, so its source and its map are both fixed. -/
@[simp]
theorem smallAffineChartAtlasMap_map
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S)
    (c : Cocone (D ⋙ full.bigAffineInclusion S ⋙
      (full.bigTopology S).sheafifiedRepresentableFunctor)) (hc : IsColimit c)
    {F : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (π : c.pt ⟶ (fullUliftSheafFunctor S).obj F) :
    (fullUliftSheafFunctor S).map (smallAffineChartAtlasMap D c hc π) =
      (smallAffineChartComparisonIso D c hc).hom ≫ π :=
  by
    apply Sheaf.hom_ext
    ext U x
    cases x
    rfl

/-- Relative scheme properties hold for the actual descended chart map
exactly when they hold for the original full-site map. -/
theorem smallAffineChartAtlasMap_relative_iff
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S)
    (c : Cocone (D ⋙ full.bigAffineInclusion S ⋙
      (full.bigTopology S).sheafifiedRepresentableFunctor)) (hc : IsColimit c)
    {F : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (π : c.pt ⟶ (fullUliftSheafFunctor S).obj F) (P : MorphismProperty (Over S)) :
    P.relative (fullSmallYonedaSheaf S) (smallAffineChartAtlasMap D c hc π) ↔
      P.relative (full.bigTopology S).sheafifiedRepresentableFunctor π := by
  rw [← fullUliftSheafFunctor_relative_iff, smallAffineChartAtlasMap_map]
  exact MorphismProperty.cancel_left_of_respectsIso _ _ _

/-- The actual lifted descended chart map retains both representability by
algebraic spaces and étaleness of the original atlas map. The source comparison
is the canonical colimit comparison, not an independently supplied isomorphism. -/
theorem smallAffineChartAtlasMap_etale
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S)
    (c : Cocone (D ⋙ full.bigAffineInclusion S ⋙
      (full.bigTopology S).sheafifiedRepresentableFunctor)) (hc : IsColimit c)
    {F : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (π : c.pt ⟶ (fullUliftSheafFunctor S).obj F) (hπ : etale (𝒮 := full.{u}) (S := S) π) :
    etale (𝒮 := full.{u}) (S := S) ((fullUliftSheafFunctor S).map (smallAffineChartAtlasMap D c hc π)) := by
  rw [smallAffineChartAtlasMap_map]
  exact etale_precomp_iso (smallAffineChartComparisonIso D c hc) π hπ

/-- In particular the lifted descended chart map is representable by
algebraic spaces. -/
theorem smallAffineChartAtlasMap_representable
    {S : Scheme.{u}} {K : Type u} [Category.{v} K]
    (D : K ⥤ full.bigAffineSite S)
    (c : Cocone (D ⋙ full.bigAffineInclusion S ⋙
      (full.bigTopology S).sheafifiedRepresentableFunctor)) (hc : IsColimit c)
    {F : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (π : c.pt ⟶ (fullUliftSheafFunctor S).obj F) (hπ : etale (𝒮 := full.{u}) (S := S) π) :
    representableByAlgebraicSpaces (𝒮 := full.{u}) (S := S)
      ((fullUliftSheafFunctor S).map (smallAffineChartAtlasMap D c hc π)) :=
  (smallAffineChartAtlasMap_etale D c hc π hπ).1

/-- Every large-valued full-site affine formal chart has a small-valued sheaf
colimit realization. The fixed-site size premise is used to shrink the original
directed diagram; nonemptiness and every thickening transition are retained.
The witness is an existence theorem, never a choice-based data definition. -/
theorem exists_small_affine_chart_realization
    {S : Scheme.{u}} (X : Sheaf (full.bigTopology S) (Type (u + 1)))
    (hsize : IsCoequalizerOfRepresentables (𝒮 := full.{u}) (S := S) X)
    (hpres : ∃ (Λ : Type (u + 1)) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
      (D : Λ ⥤ full.bigAffineSite S),
        AlgebraicGeometry.IsDirectedAffineThickeningColimit D X) :
    ∃ (K : Type u) (_ : Preorder K) (_ : IsDirected K (· ≤ ·))
      (D : K ⥤ full.bigAffineSite S),
        AlgebraicGeometry.IsDirectedAffineThickeningColimit D X ∧
          Nonempty ((fullUliftSheafFunctor S).obj (smallAffineChart D) ≅ X) := by
  obtain ⟨Λ, hΛ, hdir, D, hD⟩ := hpres
  letI := hΛ
  letI := hdir
  obtain ⟨K, hK, hdirK, D', hD'⟩ :=
    AlgebraicGeometry.IsDirectedAffineThickeningColimit.exists_small_full D X hsize hD
  letI := hK
  letI := hdirK
  obtain ⟨c, ⟨hc⟩, ⟨e⟩⟩ := hD'.2.2
  exact ⟨K, hK, hdirK, D', hD',
    ⟨smallAffineChartComparisonIso D' (c.extend e.inv) (hc.extendIso e.inv)⟩⟩

/-- The canonical affine formal-space owner supplies the presentation and its
fixed-site size condition separately to the small-realization construction. -/
theorem exists_small_affine_chart_realization_of_isAffineFormal
    {S : Scheme.{u}} (X : Sheaf (full.bigTopology S) (Type (u + 1)))
    [AlgebraicGeometry.IsAffineFormalAlgebraicSpace (𝒮 := full.{u}) (S := S) X] :
    ∃ (K : Type u) (_ : Preorder K) (_ : IsDirected K (· ≤ ·))
      (D : K ⥤ full.bigAffineSite S),
        AlgebraicGeometry.IsDirectedAffineThickeningColimit D X ∧
          Nonempty ((fullUliftSheafFunctor S).obj (smallAffineChart D) ≅ X) :=
  exists_small_affine_chart_realization X
    (AlgebraicGeometry.IsAffineFormalAlgebraicSpace.toIsCoequalizerOfRepresentables (X := X))
    (AlgebraicGeometry.IsAffineFormalAlgebraicSpace.exists_colimit (X := X))

/-- A specified affine formal atlas map descends to a small-valued chart.
The comparison used in this existence proof is the colimit comparison and the
descended map is `smallAffineChartAtlasMap`. No chart data is defined by choice. -/
theorem exists_small_affine_chart_atlasMap
    {S : Scheme.{u}} {X : Sheaf (full.bigTopology S) (Type (u + 1))}
    [AlgebraicGeometry.IsAffineFormalAlgebraicSpace (𝒮 := full.{u}) (S := S) X]
    {F : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (π : X ⟶ (fullUliftSheafFunctor S).obj F)
    (hπ : etale (𝒮 := full.{u}) (S := S) π) :
    ∃ (Y : Sheaf (Scheme.fppfTopology.over S) (Type u)) (f : Y ⟶ F),
      (∃ (K : Type u) (_ : Preorder K) (_ : IsDirected K (· ≤ ·))
        (D : K ⥤ Over S),
        FormalAlgebraicSpace.IsDirectedAffineThickeningColimit D Y.obj) ∧
      etale (𝒮 := full.{u}) (S := S) ((fullUliftSheafFunctor S).map f) ∧
      ∃ e : (fullUliftSheafFunctor S).obj Y ≅ X,
        (fullUliftSheafFunctor S).map f = e.hom ≫ π := by
  obtain ⟨K, hK, hdir, D, hD, _⟩ :=
    exists_small_affine_chart_realization_of_isAffineFormal X
  letI := hK
  letI := hdir
  obtain ⟨c, ⟨hc⟩, ⟨e⟩⟩ := hD.2.2
  let c' := c.extend e.inv
  let hc' := hc.extendIso e.inv
  have hY : AlgebraicGeometry.IsDirectedAffineThickeningColimit
      (𝒮 := full.{u}) (S := S) D
      ((fullUliftSheafFunctor S).obj (smallAffineChart D)) :=
    ⟨hD.1, hD.2.1, smallAffineChartCocone D, ⟨smallAffineChartIsColimit D⟩,
      ⟨Iso.refl _⟩⟩
  refine ⟨smallAffineChart D, smallAffineChartAtlasMap D c' hc' π,
    (DirectedComparison.exists_auxiliary_iff_full_chosen_small _).2
      ⟨K, hK, hdir, D, hY⟩,
    smallAffineChartAtlasMap_etale D c' hc' π hπ,
    smallAffineChartComparisonIso D c' hc', smallAffineChartAtlasMap_map D c' hc' π⟩

set_option backward.isDefEq.respectTransparency false in
/-- A full-site formal atlas can be realized by small-valued directed affine
charts, with the actual lifted copairing still locally surjective. This
transports the whole family, including the empty case. The geometry here is
on the lifted maps; identification with the auxiliary relative geometry is
separate from this construction. -/
theorem exists_small_realized_full_atlas
    (S : Scheme.{u}) (F : Sheaf (Scheme.fppfTopology.over S) (Type u))
    (hF : AlgebraicGeometry.IsFormalAlgebraicSpace (𝒮 := full.{u}) (S := S)
      ((fullUliftSheafFunctor S).obj F)) :
    ∃ (I : Type u) (Y : I → Sheaf (Scheme.fppfTopology.over S) (Type u))
      (f : ∀ i, Y i ⟶ F) (c : Cofan Y) (hc : IsColimit c),
      (∀ i, ∃ (K : Type u) (_ : Preorder K) (_ : IsDirected K (· ≤ ·))
        (D : K ⥤ Over S),
        FormalAlgebraicSpace.IsDirectedAffineThickeningColimit D (Y i).obj) ∧
      (∀ i, etale (𝒮 := full.{u}) (S := S) ((fullUliftSheafFunctor S).map (f i))) ∧
      Sheaf.IsLocallySurjective
        (Cofan.IsColimit.desc (fullUliftCofanIsColimit c hc)
          (fun i ↦ (fullUliftSheafFunctor S).map (f i))) := by
  classical
  letI := hF
  obtain ⟨I, X_, π, c, hc, haff, hrep, het, hsurj⟩ :=
    AlgebraicGeometry.IsFormalAlgebraicSpace.exists_small_full_atlas
      ((fullUliftSheafFunctor S).obj F)
  have hcharts (i : I) := @exists_small_affine_chart_atlasMap S (X_ i) (haff i)
    F (π i) ⟨hrep i, het i⟩
  choose Y f hY hf e hw using hcharts
  let cY : Cofan Y := Cofan.mk (∐ Y) (Sigma.ι Y)
  let hcY : IsColimit cY := coproductIsCoproduct Y
  have hsurj' : Sheaf.IsLocallySurjective
      (Cofan.IsColimit.desc (fullUliftCofanIsColimit cY hcY)
        (fun i ↦ (fullUliftSheafFunctor S).map (f i))) := by
    have h := (cofan_isLocallySurjective_iff_of_iso
      (fullUliftCofan cY) (fullUliftCofanIsColimit cY hcY) c hc e π).2 hsurj
    have heq : Cofan.IsColimit.desc (fullUliftCofanIsColimit cY hcY)
        (fun i ↦ (e i).hom ≫ π i) =
        Cofan.IsColimit.desc (fullUliftCofanIsColimit cY hcY)
          (fun i ↦ (fullUliftSheafFunctor S).map (f i)) := by
      apply (fullUliftCofanIsColimit cY hcY).hom_ext
      rintro ⟨i⟩
      exact (Cofan.IsColimit.fac (fullUliftCofanIsColimit cY hcY)
        (fun i ↦ (e i).hom ≫ π i) i).trans
        ((hw i).symm.trans (Cofan.IsColimit.fac (fullUliftCofanIsColimit cY hcY)
          (fun i ↦ (fullUliftSheafFunctor S).map (f i)) i).symm)
    rwa [heq] at h
  exact ⟨I, Y, f, cY, hcY, hY, hf, hsurj'⟩

/-- An fppf sheaf on `Over S` is an algebraic space over `S` in the canonical
functor-of-points sense if and only if its universe lift is an algebraic space
on the slice over `S` of the full chosen fppf presentation. -/
theorem isAlgebraicSpace_fullUliftSheafFunctor_obj_iff (S : Scheme.{u})
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    IsAlgebraicSpace ((fullUliftSheafFunctor S).obj F) ↔
      AlgebraicSpace.IsAlgebraicSpace F.obj := by
  exact ordinary_isAlgebraicSpace_fullUlift_iff S F

set_option backward.isDefEq.respectTransparency false in
/-- A full-site chart with representable diagonal inherits the fixed-site
presentation condition from a target it maps to representably by spaces. -/
theorem full_chart_presentation_of_representableDiagonal
    {S : Scheme.{u}} {X F : Sheaf (full.bigTopology S) (Type (u + 1))}
    (f : X ⟶ F) (hf : representableByAlgebraicSpaces (𝒮 := full.{u}) (S := S) f)
    (hF : IsCoequalizerOfRepresentables (𝒮 := full.{u}) (S := S) F)
    (hd : (full.bigTopology S).sheafifiedRepresentableFunctor.relativelyRepresentable
      (diag X)) : IsCoequalizerOfRepresentables (𝒮 := full.{u}) (S := S) X := by
  obtain ⟨U, R, p, r, hp, hr⟩ := hF.exists_presentation
  obtain ⟨V, q, hq, hs⟩ := (hf p).atlas
  letI := hp
  letI := hs
  letI := Sheaf.LocalSurjectivity.pullback_snd p f hp
  let a := q ≫ pullback.snd p f
  have ha : Sheaf.IsLocallySurjective a := by
    change Sheaf.IsLocallySurjective (q ≫ pullback.snd p f)
    infer_instance
  letI : HasBinaryProducts (full.bigSite S) :=
    inferInstanceAs (HasBinaryProducts (Over S))
  letI : (full.bigTopology S).sheafifiedRepresentableFunctor.Full :=
    Functor.Full.of_iso (fullUliftSheafFunctor_representableIso S)
  have hrep := Functor.relativelyRepresentable.of_diag hd a
  obtain ⟨W, b, t, ht⟩ := hrep a
  refine { exists_presentation := ?_ }
  exact ⟨V, W, a, ht.isoPullback.hom, ha, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- The reverse formal comparison uses the original auxiliary atlas, including
empty families, and transports each directed presentation on the full site. -/
theorem formal_auxiliary_to_fullUlift
    (S : Scheme.{u}) (F : Sheaf (Scheme.fppfTopology.over S) (Type u))
    (h : AlgebraicGeometry.FormalAlgebraicSpace.IsFormalAlgebraicSpace F.obj) :
    AlgebraicGeometry.IsFormalAlgebraicSpace (𝒮 := full.{u}) (S := S)
      ((fullUliftSheafFunctor S).obj F) := by
  classical
  obtain ⟨U, R, p, r, hp, hr⟩ := h.exists_presentation
  have hsize : IsCoequalizerOfRepresentables (𝒮 := full.{u}) (S := S)
      ((fullUliftSheafFunctor S).obj F) := by
    refine { exists_presentation := ?_ }
    exact ⟨U, R, (fullUliftSheafFunctor_presheaf_presentation_iff S F U R).2
      ⟨p, r, hp, hr⟩⟩
  obtain ⟨I, Y, f, hY, hrep, het, hs⟩ := h.exists_atlas
  have hsheaf (i : I) : Presheaf.IsSheaf (Scheme.fppfTopology.over S) (Y i) := by
    obtain ⟨K, hK, hdir, D, hD⟩ := hY i
    exact hD.isSheaf
  let Z : I → Sheaf (Scheme.fppfTopology.over S) (Type u) :=
    fun i ↦ ⟨Y i, hsheaf i⟩
  let g : ∀ i, Z i ⟶ F := fun i ↦ ⟨f i⟩
  have hgeom (i : I) : etale (𝒮 := full.{u}) (S := S) ((fullUliftSheafFunctor S).map (g i)) := by
    apply (formal_fullUlift_etale_iff (g i)).2
    refine ⟨hrep i, ?_⟩
    intro V ξ W φ hφ
    exact (het i (hrep i) ξ).of_etale φ hφ
  have haff (i : I) : AlgebraicGeometry.IsAffineFormalAlgebraicSpace (𝒮 := full.{u}) (S := S)
      ((fullUliftSheafFunctor S).obj (Z i)) := by
    obtain ⟨K, hK, hdir, D, hD⟩ :=
      (DirectedComparison.exists_auxiliary_iff_full_chosen_small (Z i)).1 (hY i)
    letI := hK
    letI := hdir
    letI : IsDirected (ULift.{u + 1} K) (· ≤ ·) := ⟨fun i j ↦ by
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i.down j.down
      exact ⟨⟨k⟩, hik, hjk⟩⟩
    have hd := AlgebraicGeometry.IsDirectedAffineThickeningColimit.isClosedImmersion_diag
      isSizeClosed_full (ULift.orderIso.equivalence.functor ⋙ D)
      (hD.reindex ULift.orderIso)
    have hchart := full_chart_presentation_of_representableDiagonal
      ((fullUliftSheafFunctor S).map (g i)) (hgeom i).1 hsize hd.1
    exact AlgebraicGeometry.IsAffineFormalAlgebraicSpace.of_small_colimit
      D _ hchart hD
  let c : Cofan Z := Cofan.mk (∐ Z) (Sigma.ι Z)
  let hc : IsColimit c := coproductIsCoproduct Z
  have hsurj : Sheaf.IsLocallySurjective (Cofan.IsColimit.desc hc g) :=
    (smallCofan_isLocallySurjective_iff_sigmaDesc Z g c hc).2 hs
  have hsurj' := (fullUliftCofan_isLocallySurjective_iff c hc g).2 hsurj
  let c' : Cofan (fun i : ULift.{u + 1} I ↦
      (fullUliftSheafFunctor S).obj (Z i.down)) :=
    Cofan.mk _ (fun i ↦ (fullUliftCofan c).inj i.down)
  let hc' : IsColimit c' :=
    (Cofan.isColimitEquivOfEquiv Equiv.ulift (fullUliftCofan c))
      (fullUliftCofanIsColimit c hc)
  exact { toIsCoequalizerOfRepresentables := hsize
          exists_atlas := ⟨ULift.{u + 1} I,
            fun i ↦ (fullUliftSheafFunctor S).obj (Z i.down),
            fun i ↦ (fullUliftSheafFunctor S).map (g i.down),
            c', hc', fun i ↦ haff i.down, fun i ↦ hgeom i.down, by
              have heq : Cofan.IsColimit.desc hc'
                  (fun i ↦ (fullUliftSheafFunctor S).map (g i.down)) =
                  Cofan.IsColimit.desc (fullUliftCofanIsColimit c hc)
                    (fun i ↦ (fullUliftSheafFunctor S).map (g i)) := by
                apply (fullUliftCofanIsColimit c hc).hom_ext
                rintro ⟨i⟩
                exact (Cofan.IsColimit.fac hc'
                  (fun i ↦ (fullUliftSheafFunctor S).map (g i.down))
                  (ULift.up i)).trans
                  (Cofan.IsColimit.fac (fullUliftCofanIsColimit c hc)
                    (fun i ↦ (fullUliftSheafFunctor S).map (g i)) i).symm
              rw [heq]
              exact hsurj'⟩ }

/-- Formal algebraic-space formalness is preserved and reflected by the full
chosen-site universe lift. -/
theorem isFormalAlgebraicSpace_fullUliftSheafFunctor_obj_iff (S : Scheme.{u})
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    AlgebraicGeometry.IsFormalAlgebraicSpace ((fullUliftSheafFunctor S).obj F) ↔
      AlgebraicGeometry.FormalAlgebraicSpace.IsFormalAlgebraicSpace F.obj := by
  constructor
  · intro h
    letI := h
    obtain ⟨I, Y, f, c, hc, hY, hEt, hsurj⟩ :=
      exists_small_realized_full_atlas S F h
    refine ⟨F.property, ?_, ?_⟩
    · refine ⟨I, fun i ↦ (Y i).obj, (fun i ↦ (f i).hom), ?_, ?_, ?_, ?_⟩
      · intro i
        obtain ⟨K, hK, hdir, D, hD⟩ := hY i
        letI := hK
        letI := hdir
        exact ⟨K, hK, hdir, D, hD⟩
      · intro i
        exact ((formal_fullUlift_etale_iff (f i)).1 (hEt i)).1
      · intro i ha U ξ
        apply AlgebraicGeometry.AlgebraicSpace.Etale.of
        intro V φ hφ
        exact ((formal_fullUlift_etale_iff (f i)).1 (hEt i)).2 ξ φ hφ
      · exact (smallCofan_isLocallySurjective_iff_sigmaDesc
          (fun i ↦ Y i) (fun i ↦ f i) c hc).1
          ((fullUliftCofan_isLocallySurjective_iff c hc f).1 hsurj)
    · obtain ⟨U, R, π, σ, hπ, hσ⟩ :=
        IsCoequalizerOfRepresentables.exists_presentation
          (X := (fullUliftSheafFunctor S).obj F)
      obtain ⟨π', σ', hπ', hσ'⟩ :=
        (fullUliftSheafFunctor_presheaf_presentation_iff S F U R).1
          ⟨π, σ, hπ, hσ⟩
      exact ⟨U, R, π', σ', hπ', hσ'⟩
  · intro h
    exact formal_auxiliary_to_fullUlift S F h

/-- The joint recognition API is the conjunction of the independently stated
ordinary and formal components. -/
theorem isAlgebraicSpace_and_isFormalAlgebraicSpace_fullUliftSheafFunctor_obj_iff
    (S : Scheme.{u}) (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    (IsAlgebraicSpace ((fullUliftSheafFunctor S).obj F) ↔
        AlgebraicSpace.IsAlgebraicSpace F.obj) ∧
      (AlgebraicGeometry.IsFormalAlgebraicSpace ((fullUliftSheafFunctor S).obj F) ↔
        AlgebraicGeometry.FormalAlgebraicSpace.IsFormalAlgebraicSpace F.obj) := by
  exact ⟨isAlgebraicSpace_fullUliftSheafFunctor_obj_iff S F,
    isFormalAlgebraicSpace_fullUliftSheafFunctor_obj_iff S F⟩

end AlgebraicGeometry.ChosenBigFppfSite

